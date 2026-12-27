import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s32731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 1153035863883120662) (lf 57349)) (node (lf 8117414155484147122316) (lf 878297596123529256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101716973658265) (lf 819738703521300504) (lf 101716973658265) (lf 101716973658265)) (node (lf 14430052505) (lf 8265096220299510841420) (lf 14430052505) (lf 14430052505))) (node (node (lf 40134925950981) (lf 3277113) (lf 135255500439656) (lf 40134925950981)) (node (lf 97318121824421) (lf 900819985864613942) (lf 97318121824421) (lf 97318121824421)) (node (lf 175926223011896) (lf 7896107269240841109532) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 891813891691561016) (lf 1990885) (lf 1990885))) (node (node (lf 1140973579) (lf 3260777) (lf 8560181064089500958776) (lf 1140973579)) (node (lf 11142328850567594852390) (lf 7084234350616960499728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027399365) (lf 6715425585324827770924) (lf 14027399365) (lf 14027399365)) (node (lf 16040943819) (lf 8707754990291166740488) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 734172511369134104) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 7822338300747308433424) (lf 103916265447589) (lf 103916265447589)) (node (lf 794705) (lf 7527091336166825705524) (lf 794705) (lf 794705)) (node (lf 69826975260759) (lf 7674521155976508391444) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1597579) (lf 3408153) (lf 114360350015526) (lf 1597579)) (node (lf 29140078370853) (lf 878297596391964716) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548467) (lf 8265105198911463276568) (lf 1548467) (lf 1548467)) (node (lf 1558312547454173258) (lf 1044920334828765192) (lf 1558312547454173258) (lf 1558312547454173258))) (node (node (lf 6198790635083801870468) (lf 3293509) (lf 1044931881579905060) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 963875879145463872) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 7527046293573482151976) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 8559955857719852957704) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 3252619) (lf 1153049061109858372) (lf 1187857)) (node (lf 8781505959783715618958) (lf 8264843985735028801552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053954476615417994) (lf 7822284272944942678060) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735087) (lf 90169349013516) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691175955) (lf 878307490654584856) (lf 3691175955) (lf 3691175955)) (node (lf 65424767508503) (lf 7379400274593406222360) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 7896125296833490157620) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896633) (lf 1153011674492731412) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 108863999754296) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 94568939765804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094009373) (lf 7895981168451274506268) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1071934784895041550) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3490127) (lf 1153022670817132582) (lf 1155085)) (node (lf 24741897609229) (lf 109962102554696) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 810740300359565352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 127552476479496) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559501) (lf 684626312694005776) (lf 1153051262549065832) (lf 114910844559501)) (node (lf 864788446912512144) (lf 8264916043329066860560) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912724082829) (lf 6715425586424339398702) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522370640) (lf 792714907807285262) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1253401) (lf 878294296783290396) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 756688308737998872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879316) (lf 8265042165009354391606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153056760913526968) (lf 8707908119275567382548) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4764917767) (lf 3522861) (lf 114362497499206) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 864790088998453300) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228309039) (lf 7896017197248293535772) (lf 4228309039) (lf 4228309039)) (node (lf 193520556802128) (lf 15838699628) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 86321394720901) (lf 3490139) (lf 1044949474571255888) (lf 86321394720901)) (node (lf 103915728511141) (lf 116559172321364) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 918826691416653864) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1153012773199069192) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 864770297789153296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 8264952072126085890064) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436399631) (lf 7822284274044454305838) (lf 5436399631) (lf 5436399631)) (node (lf 1675403390463148084) (lf 792723703900438542) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 828746454143238280) (lf 900805692213452828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953443865) (lf 7895990173451506008088) (lf 35737953443865) (lf 35737953443865)) (node (lf 1540295949585891398) (lf 900825487046672448) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 17248821441) (lf 936845489583292438) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 11812503588) (lf 77978150488493595035746308)) (node (lf 19193643022) (lf 819747502097350696) (lf 19193643022) (lf 19193643022)) (node (lf 12953526441) (lf 7896071238244798824472) (lf 12953526441) (lf 12953526441)) (node (lf 1745097) (lf 1008918475173527628) (lf 1745097) (lf 1745097))) (node (node (lf 40134926082057) (lf 3506491) (lf 17181802604) (lf 40134926082057)) (node (lf 101716705222823) (lf 1008913531129298998) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197728433) (lf 7896125283639350624284) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 1044943975603830854) (lf 1990887) (lf 1990887))) (node (node (lf 3154255887) (lf 3375473) (lf 1153049060304551992) (lf 3154255887)) (node (lf 97318524510351) (lf 7895891089861657165840) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399305) (lf 7822230229749414133804) (lf 14027399305) (lf 14027399305)) (node (lf 7315497005) (lf 9076734907762302648328) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822122132367603810436) (lf 774702703288090648) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 7896161305839299887120) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 819754096684089396) (lf 5436448841) (lf 5436448841)) (node (lf 13798700558169410289718) (lf 11812372500) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 872488965) (lf 3375389) (lf 17181229094) (lf 872488965)) (node (lf 99517413531813) (lf 819749701120606252) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564843) (lf 6641584557038233780252) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 9396248588) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793767399558) (lf 3342663) (lf 1153022670682914852) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 1008913531800387648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 774711503340535848) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 7231799291609604079624) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3187075) (lf 1153035867104346182) (lf 44531361882121)) (node (lf 97318524526737) (lf 7822176171160722800656) (lf 97318524526737) (lf 97318524526737)) (node (lf 42336231399437) (lf 8265042159511796252716) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040935654) (lf 108861046964236) (lf 16040935654) (lf 16040935654))) (node (node (lf 84023517546404981246148614) (lf 918823944382414872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 8264843990133075312664) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 8265096207105371308084) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023657) (lf 7674674278363839266836) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 130854232637496) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 864786796906020910) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581245) (lf 6715398554930970476572) (lf 1581245) (lf 1581245)) (node (lf 15101304989) (lf 11007123492) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143965709) (lf 3424597) (lf 1153049059096592422) (lf 42333143965709)) (node (lf 59926403915789) (lf 954875276826345539) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 8264961092519480180776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 135249057988616) (lf 7986815079) (lf 7986815079))) (node (node (lf 936845489248256140) (lf 756694357259911184) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3557187603) (lf 7084333429808762830864) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323589) (lf 7822230230848925761582) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679219) (lf 90169483231246) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 878297595318222876) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 7084324427007554584600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 8265060179407863906358) (lf 14295916741) (lf 14295916741)) (node (lf 140753864851676) (lf 101165136543766) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 134153707094086) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 918833285130903604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 7527091322972686172188) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 16510050422) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479126669) (lf 3408225) (lf 1062977067220303976) (lf 112710479126669)) (node (lf 130304007577741) (lf 1008923977362178134) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 8265105207707556298792) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 7231952413996934955016) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 900827137522073616) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 7527091316375616405520) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504262754050588742) (lf 8265042160611307880494) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 2007283) (lf 1071953477867782158) (lf 2007283) (lf 2007283))) (node (node (lf 1286173) (lf 954852741669879836) (lf 1286173) (lf 1286173)) (node (lf 101717107974313) (lf 7084360455804573614104) (lf 101717107974313) (lf 101717107974313)) (node (lf 14430134423) (lf 918839885556187200) (lf 14430134423) (lf 14430134423)) (node (lf 3219847) (lf 7674674279463350894614) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 127554355527716) (lf 1335429)) (node (lf 319523) (lf 900827139132686376) (lf 319523) (lf 319523)) (node (lf 499763) (lf 900803496814116888) (lf 499763) (lf 499763)) (node (lf 1843353) (lf 1008923972731666518) (lf 1843353) (lf 1843353))) (node (node (lf 84122371432583) (lf 3408193) (lf 135256305746036) (lf 84122371432583)) (node (lf 128104447402121) (lf 900825483422752832) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151800) (lf 8265096193911231774748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 76974940848136) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 3539313) (lf 8707755023276515573828) (lf 96216999387275)) (node (lf 105015240155279) (lf 6346382602065745772560) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 7084369473998944649260) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1153049057083326472) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957885309060) (lf 810737553325326360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 963849493550907408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448785) (lf 7896071253637961613364) (lf 5436448785) (lf 5436448785)) (node (lf 16577781975) (lf 114359142055956) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 13960085584) (lf 1409392645)) (node (lf 99517413499013) (lf 918828892922937388) (lf 99517413499013) (lf 99517413499013)) (node (lf 1400987) (lf 7822176177757792567324) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 10403037198) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 3375437) (lf 1153056755543883812) (lf 2885787659)) (node (lf 3154485291) (lf 107215269642304) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 7895990182247599030312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1153003977105915912) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250834952) (lf 3383707) (lf 1153052359779008582) (lf 1225023080250834952)) (node (lf 106114751766697) (lf 6420241635954756255760) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928551661581) (lf 8265060173910305767468) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040902830) (lf 135249326424076) (lf 16040902830) (lf 16040902830))) (node (node (lf 118209782145171) (lf 954870333587488792) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 6641584554839210524696) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 1008905281033994292) (lf 16309215443) (lf 16309215443)) (node (lf 17248985273) (lf 7674728321559367811092) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1105927) (lf 3260711) (lf 108864805060676) (lf 1105927)) (node (lf 100617059377319) (lf 1008901984982138926) (lf 100617059377319) (lf 100617059377319)) (node (lf 12684992669) (lf 7895990175650529263644) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 12349300792) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 1044936280431722552) (lf 80999653353768227677749252)) (node (lf 11068532865973856059404) (lf 112161125810252) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035937878814244998) (lf 7822284270745919422504) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 6789140484234552836104) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 783715955024183312) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 7895990169053459496976) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 7084369475098456277038) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 108861181181966) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683667218440) (lf 819744752848519196) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 31339772813353) (lf 8264916047727113371672) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443416725) (lf 954863185017077814) (lf 16443416725) (lf 16443416725)) (node (lf 134156258083004) (lf 127553416003606) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 129756331606096) (lf 13355835527)) (node (lf 57727112241189) (lf 954870335466537012) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292335) (lf 819740902544556060) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 747687708499165220) (lf 942181) (lf 942181))) (node (node (lf 112711552966797) (lf 3514795) (lf 140753327489132) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 123153758814275) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 6715398563727063498796) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 8707691939896383438856) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321931657363) (lf 954842291477438480) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 7379562399781945344016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 8265060175009817395246) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 8781532962685419290638) (lf 2007253) (lf 2007253))) (node (node (lf 1279072875734867980) (lf 1008892084880957468) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 106115288719513) (lf 8264952076524132401176) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 8265105220901695832128) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 11812519974) (lf 1335431)) (node (lf 1368227) (lf 1008913530189774888) (lf 1368227) (lf 1368227)) (node (lf 1007679) (lf 918817895323631640) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 747682759421771784) (lf 761931) (lf 761931))) (node (node (lf 92919001391241) (lf 3522881) (lf 6789149506826970382372) (lf 92919001391241)) (node (lf 101716168319113) (lf 918841539252813888) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 1008892086894460956) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 6789068426640514777096) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783705509597364358) (lf 3277173) (lf 9076734940747651481668) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 7084252365015470014480) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 876619) (lf 8264961094718503436332) (lf 876619) (lf 876619)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999))) (node (node (lf 1677910023) (lf 819744752580083736) (lf 1677910023) (lf 1677910023)) (node (lf 1499191) (lf 6420169582758764707864) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 7822320306140008218676) (lf 123709085556937) (lf 123709085556937)) (node (lf 1112522164304265398) (lf 135249863294996) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 16376004724) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 954870334929666092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575917) (lf 6420241642551826022428) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 891797947900542990) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624254603) (lf 3490125) (lf 140749300875302) (lf 13624254603)) (node (lf 11745452171) (lf 963880282359513160) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 7527082322370501181480) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 101164197019656) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059465) (lf 3506559) (lf 1153049061915164752) (lf 114908697059465)) (node (lf 7084346957107568115856) (lf 7379472327789397770256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 100344827939109294114947084) (lf 954857687458938924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 1153022669072302092) (lf 7449944145) (lf 7449944145))) (node (node (lf 963870386017198226) (lf 89620399243288) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 100617327796375) (lf 7527028270378879615000) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734814781461) (lf 7896071254737473241142) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105577) (lf 8560226080294565445652) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4764803079) (lf 3391789) (lf 130855037943876) (lf 4764803079)) (node (lf 127005875314855) (lf 107214061682734) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592311) (lf 7084360458003596869660) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 13288562758) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743115) (lf 3359067) (lf 1107986675215024184) (lf 95117487743115)) (node (lf 130304007577771) (lf 963886874261880899) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453701) (lf 8265042157312772997160) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 792724803009429512) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 878300893047848976) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 7379508356586416799760) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 8264961095818015064110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64329148440629) (lf 130851414065166) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10268893321) (lf 864780749122306076) (lf 10268893321) (lf 10268893321)) (node (lf 31339772715033) (lf 7084333434206809341976) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426781003847) (lf 7527172407557188288576) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093884496544902529086) (lf 135249997512726) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1122313) (lf 3473719) (lf 17181573200) (lf 1122313)) (node (lf 31338833158153) (lf 98966986276916) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 7896071240443822080028) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942115) (lf 1071946881670430756) (lf 942115) (lf 942115))) (node (node (lf 7527046286980976582794) (lf 3309923) (lf 7305793459875714990136) (lf 7527046286980976582794)) (node (lf 1433647) (lf 6346364587667236257808) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 7822203208151649861676) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 1008913528579162128) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 8265006115321614434320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 8265105211006091182126) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 1153049057485979662) (lf 16443547861) (lf 16443547861))) (node (node (lf 846763051944411276) (lf 107212853723164) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639129) (lf 7527091320773662916632) (lf 12416639129) (lf 12416639129)) (node (lf 14430150809) (lf 954873080621727816) (lf 14430150809) (lf 14430150809)) (node (lf 3482023) (lf 7674737329858134196246) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286727) (lf 3227913) (lf 8707908120375079010326) (lf 286727)) (node (lf 157234323701774) (lf 810740302842593320) (lf 157234323701774) (lf 157234323701774)) (node (lf 12416622761) (lf 7379562404179991855128) (lf 12416622761) (lf 12416622761)) (node (lf 1761433) (lf 954875279644983372) (lf 1761433) (lf 1761433))) (node (node (lf 22541666230281) (lf 3359035) (lf 17181769832) (lf 22541666230281)) (node (lf 101716168335525) (lf 918834390481076278) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691389105) (lf 8265042150715703230492) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 936849887965347896) (lf 1876163) (lf 1876163))) (node (node (lf 1140973575) (lf 3309929) (lf 8560226100085774745656) (lf 1140973575)) (node (lf 11142328850567594852366) (lf 7379382255796850196496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638012101) (lf 7084360466799689891884) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1153030365385375752) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 702645109250031640) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 7896125277042280857616) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223377) (lf 7822239241346715402292) (lf 6510223377) (lf 6510223377)) (node (lf 69826975162455) (lf 1153003977911222292) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1335443) (lf 3424537) (lf 127554489745446) (lf 1335443)) (node (lf 55528894341157) (lf 810742501865848876) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548459) (lf 963853891597418520) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1071941932593037320) (lf 1827037) (lf 1827037))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 140749300858916) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 963877535526600768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 7822194198753371848744) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149))) (node (node (lf 9346855575561) (lf 3277175) (lf 1153051260133146692) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 702640715162943504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 7896071249239915102252) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 91268860657676) (lf 909359) (lf 909359))) (node (node (lf 5838659603) (lf 900809545872900120) (lf 5838659603) (lf 5838659603)) (node (lf 30239992635415) (lf 7526974227183351070744) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912656949392) (lf 8265060178308352278580) (lf 114912656949392) (lf 114912656949392)) (node (lf 17249001705) (lf 792724803814735892) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 114361557975096) (lf 13221568645)) (node (lf 1368103) (lf 107213927465004) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 8264916049926136627228) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 10403086356) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3539279) (lf 8707800042780114944038) (lf 24740957888523)) (node (lf 59926403964965) (lf 109959619084355) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839069255) (lf 7527091329569755938856) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 129751499767816) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559497) (lf 878285499884830736) (lf 1153052362060709992) (lf 114910844559497)) (node (lf 864788446778294416) (lf 774698309201002512) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130305886871749) (lf 7084360467899201519662) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522337872) (lf 82472901722126) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 13745439023113) (lf 774708756574732316) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 6420241640352802766872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308434414017740820) (lf 900819989488533558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 1153051256911921172) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 127556637229126) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 900818892459933748) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 516151) (lf 8264952078723155656732) (lf 516151) (lf 516151)) (node (lf 23623114832) (lf 15973179502) (lf 23623114832) (lf 23623114832))) (node (node (lf 95117487743109) (lf 3539291) (lf 1062963873080770640) (lf 95117487743109)) (node (lf 97318390243469) (lf 116556688949315) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 7896161319033439420456) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 828759097586679816) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1220629) (lf 1220629)) (node (lf 64325255864371) (lf 810727106220032016) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747471) (lf 7896071250339426730030) (lf 7449747471) (lf 7449747471)) (node (lf 13724904574675183108148) (lf 8781388847497343172622) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286299) (lf 900827138327379996) (lf 1286299) (lf 1286299)) (node (lf 11511025036863824265240) (lf 8264925054926368129048) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1540278906820018198) (lf 7822338327135587500096) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3162371) (lf 1107982275423682582) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 101166076067876) (lf 1106053)) (node (lf 157234323701774) (lf 878301994170105896) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953526425) (lf 8265006119719660945432) (lf 12953526425) (lf 12953526425)) (node (lf 1745049) (lf 8265105231896812109908) (lf 1745049) (lf 1745049))) (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 134156391448686) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 100066497904694) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 8265060165114212745244) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892547) (lf 1071965573368102982) (lf 1892547) (lf 1892547))) (node (node (lf 3154239499) (lf 3457393) (lf 1153051259327840312) (lf 3154239499)) (node (lf 105015240155303) (lf 8264825971336519286800) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 7896017206044386557996) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 1153035862943596552) (lf 15906726093) (lf 15906726093))) (node (node (lf 7822230220957885309074) (lf 878296495538143256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 8265096187314162008080) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 7379562419573154644020) (lf 44535388905489) (lf 44535388905489)) (node (lf 13798732086115580952630) (lf 101165002326036) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 12349472824) (lf 1409359877)) (node (lf 95119098552453) (lf 864785697394393132) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564827) (lf 6715371533333206204444) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 738675560435449868) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793767399556) (lf 3375433) (lf 8707908128071660404772) (lf 7379454317793767399556)) (node (lf 8560118009301034123400) (lf 105561572507683) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734412161093) (lf 6641611585233067819048) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 7305586267904576503816) (lf 7852564549) (lf 7852564549))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 8707908146763358076998) (lf 1224988445433233416)) (node (lf 106114751783081) (lf 7895963147455695224848) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928820162629) (lf 900814491930394668) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 114358605185036) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834835) (lf 918817891968114712) (lf 100615582834835) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 702645113209454616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 954862085505450036) (lf 5839167571) (lf 5839167571)) (node (lf 2023609) (lf 8781478922788425629716) (lf 2023609) (lf 2023609)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 134152767569976) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 878307492130979886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058221) (lf 7084333436405832597532) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 11006861348) (lf 1810645) (lf 1810645))) (node (node (lf 42334217707533) (lf 3539285) (lf 1153052357631524902) (lf 42334217707533)) (node (lf 11068316684945203691532) (lf 954875284275494988) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023044231) (lf 819747499614322728) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 17180983304) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256136) (lf 878294295977984016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7717953587) (lf 7379481334988652527632) (lf 7717953587) (lf 7717953587)) (node (lf 114912724033677) (lf 7896017207143898185774) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986896979) (lf 91268994875406) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330428896601853558792) (lf 810737553593761820) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 7527046284777389129752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 918834387998048310) (lf 14832804037) (lf 14832804037)) (node (lf 140753864851644) (lf 107762206408726) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 135253218738246) (lf 13355786375)) (node (lf 1384489) (lf 918841538447507508) (lf 1384489) (lf 1384489)) (node (lf 1040447) (lf 7822239228152575868956) (lf 1040447) (lf 1040447)) (node (lf 17248821469) (lf 16509788278) (lf 17248821469) (lf 17248821469))) (node (node (lf 112711552868493) (lf 3440993) (lf 1071984266475061352) (lf 112711552868493)) (node (lf 130303739076749) (lf 117656200593475) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 963862687690440744) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 7305739390291907379208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 918823943845543952) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 7896026197850478526480) (lf 64325255864357) (lf 64325255864357)) (node (lf 1504246260973486094) (lf 900815591442022446) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16443662517) (lf 1107982274886811662) (lf 16443662517) (lf 16443662517))) (node (node (lf 1279055281468375052) (lf 954848888547205148) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 101717107974297) (lf 7379508360984463310872) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038151) (lf 7896161332227578953792) (lf 14967038151) (lf 14967038151)) (node (lf 3260675) (lf 8781478923887937257494) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 130852890460196) (lf 1597573)) (node (lf 352291) (lf 918826693899681832) (lf 352291) (lf 352291)) (node (lf 499755) (lf 7822338305145354944536) (lf 499755) (lf 499755)) (node (lf 1646745) (lf 698136016694919176) (lf 1646745) (lf 1646745))) (node (node (lf 92918464454791) (lf 3440961) (lf 17181868148) (lf 92918464454791)) (node (lf 101716705222821) (lf 900827140743299136) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231151792) (lf 954848891365916700) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 78074452492296) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387271) (lf 3178869) (lf 1153030369411907652) (lf 96216999387271)) (node (lf 131404458762415) (lf 6420169578360718196752) (lf 131404458762415) (lf 131404458762415)) (node (lf 630859) (lf 7527091331768779194412) (lf 630859) (lf 630859)) (node (lf 130307497500845) (lf 1153051256106614792) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 810731500307120152) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1008885489824694288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223433) (lf 8265006135112823734324) (lf 6510223433) (lf 6510223433)) (node (lf 16577781943) (lf 127553281785876) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 15570698344) (lf 2483134469)) (node (lf 125906229502117) (lf 918841537910636588) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295240175770) (lf 7895963154052764991516) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 999920077649821850) (lf 9530466318) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5033287691) (lf 3391821) (lf 828759099599945766) (lf 5033287691)) (node (lf 11745468587) (lf 918844288233209928) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 8264925063722461151272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 90169080578056) (lf 16443580645) (lf 16443580645))) (node (node (lf 97316511015053) (lf 3408255) (lf 8707908152260916215888) (lf 97316511015053)) (node (lf 97318390276241) (lf 6641602564839673528336) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827939109294114947140) (lf 918828890439909420) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 17181016076) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 963859940656201752) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091751) (lf 6715371531134182948888) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 7379562420672666271798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007273) (lf 8560172037099036901396) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 114362363281476) (lf 1006706695)) (node (lf 96218610196615) (lf 1008901980485607470) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548461) (lf 8264925057125391384604) (lf 1548461) (lf 1548461)) (node (lf 1810589) (lf 13154607172) (lf 1810589) (lf 1810589))) (node (node (lf 81000833945388945089052676) (lf 3473751) (lf 1062950678941237304) (lf 81000833945388945089052676)) (node (lf 11068532865973856010252) (lf 112158642372675) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8486466154191170060422) (lf 7896071247040891846696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 8560027915313891016712) (lf 7986798631) (lf 7986798631))) (node (node (lf 3422724115) (lf 878297594512916496) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 8264925050528321617936) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 7527091332868290822190) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 114358739402766) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683667202056) (lf 819740898585133084) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 31339772813337) (lf 774702707247513624) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470204565) (lf 8265105215404137693238) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884832141422) (lf 129752439291926) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 11208417415) (lf 3522869) (lf 130855843250256) (lf 11208417415)) (node (lf 31338833174537) (lf 1008905283517022260) (lf 31338833174537) (lf 31338833174537)) (node (lf 105565935550638) (lf 7379562406379015110684) (lf 105565935550638) (lf 105565935550638)) (node (lf 942183) (lf 828752501791981604) (lf 942183) (lf 942183))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 140753461706862) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 123158389571680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 7084333445201925619756) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257833) (lf 8781478916191355863048) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516071190675) (lf 954870333050617872) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 7527136352371890192400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 918829989951537198) (lf 5436448841) (lf 5436448841)) (node (lf 2007221) (lf 8781587005880947834894) (lf 2007221) (lf 2007221))) (node (node (lf 10478164998020038557708) (lf 1008913529384468508) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953526455) (lf 810731504266543128) (lf 12953526455) (lf 12953526455)) (node (lf 15101255893) (lf 963875881829974080) (lf 15101255893) (lf 15101255893)) (node (lf 3326211) (lf 8560172038198548529174) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3391763) (lf 101166210285606) (lf 1597575)) (node (lf 1400995) (lf 92369916510248) (lf 1400995) (lf 1400995)) (node (lf 417835) (lf 7896161310237346398232) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 828747552714588168) (lf 1007709) (lf 1007709))) (node (node (lf 110511187435657) (lf 3547567) (lf 8560036937906308562980) (lf 110511187435657)) (node (lf 128104447385737) (lf 954868679756505152) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 6420241649148895789096) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069))) (node (node (lf 95667176464522) (lf 3309941) (lf 1153035866970128452) (lf 95667176464522)) (node (lf 8781505959783715651750) (lf 7526974222785304559632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 614411) (lf 819749698637578284) (lf 614411) (lf 614411)) (node (lf 8523735147) (lf 6051198665889813790732) (lf 8523735147) (lf 8523735147))) (node (node (lf 3691192343) (lf 819738699561877528) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796951) (lf 6641530511643681980440) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912724066449) (lf 8265042163909842763828) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249001717) (lf 17181081620) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 16510222454) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 1008900885470511148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575901) (lf 6641602571436743295004) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 936833944174329870) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476787339) (lf 3539277) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 15772016811) (lf 963880277192015939) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 7822230227550390878248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 107761266884616) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559503) (lf 3539327) (lf 1153051260938453072) (lf 114910844559503)) (node (lf 864788446912544936) (lf 7527046280379342618640) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100344827939109294114897932) (lf 8265105209906579554348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315726417) (lf 1153035863212032012) (lf 7315726417) (lf 7315726417))) (node (node (lf 7896026202252887867526) (lf 83571339976728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 7822176175558769311768) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 8265006136212335362102) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248886969) (lf 8707800032884510294036) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1543626759) (lf 3440941) (lf 134153572876356) (lf 1543626759)) (node (lf 127004935774343) (lf 819754091852234787) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592303) (lf 7379508363183486566428) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802128) (lf 13959913552) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 112709673787531) (lf 3391835) (lf 140749837828152) (lf 112709673787531)) (node (lf 95119232770189) (lf 1008922875703066708) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 900812292907139112) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 6789149491433807593480) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 819744752043212816) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 7527082309176361648144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 819750798149206062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 64328208916533) (lf 134149948997646) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 101715094446217) (lf 864776894858919964) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542185) (lf 7379481339386699038744) (lf 35737953542185) (lf 35737953542185)) (node (lf 47834326425623) (lf 7822320312737077985344) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105569) (lf 17181098006) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13745036271623) (lf 3506487) (lf 129757942218856) (lf 13745036271623)) (node (lf 57728185999397) (lf 107214464335924) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 8265006121918684200988) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1071946879522947108) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 3342691) (lf 7674728341350577111096) (lf 7527046286980775231620)) (node (lf 25841409253391) (lf 6420151563962208682000) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012103) (lf 7895990184446622285868) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 9076680864566774104072) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 89619862372368) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 864770301748576272) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 963865986225324078) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 1153052356020912142) (lf 16443547829) (lf 16443547829))) (node (node (lf 990878240020267148) (lf 774711505823563816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288703145) (lf 7822239225953552613400) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843415) (lf 963880279876485192) (lf 1843415) (lf 1843415)) (node (lf 3514795) (lf 1153030366324899862) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3293449) (lf 9003083047152732979222) (lf 548871)) (node (lf 19193315342) (lf 878300894658461736) (lf 19193315342) (lf 19193315342)) (node (lf 12416622745) (lf 7527136356769936703512) (lf 12416622745) (lf 12416622745)) (node (lf 1843413) (lf 8265105227498765598796) (lf 1843413) (lf 1843413))) (node (node (lf 40133852274697) (lf 3391803) (lf 130857722298476) (lf 40133852274697)) (node (lf 92919941079177) (lf 954863187500105782) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 900805695837372444) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876131) (lf 1044936279022436408) (lf 1876131) (lf 1876131))) (node (node (lf 3154255887) (lf 3342697) (lf 1153035866164822072) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 7526956208386795044880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13490495625) (lf 7379508371979579588652) (lf 13490495625) (lf 13490495625)) (node (lf 7315742797) (lf 8560226073697495678984) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136283269) (lf 878287699444989976) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 8265060158517142978576) (lf 134702591025317) (lf 134702591025317)) (node (lf 663569) (lf 7896026217641687826484) (lf 663569) (lf 663569)) (node (lf 69826975031351) (lf 90169885884436) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597587) (lf 3490073) (lf 130853024677926) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 878300894926897196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548443) (lf 1008889887871205400) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 666609718919331852) (lf 1810635) (lf 1810635))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 8560118002699601379364) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 1008911880586788928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 7895981175048344272936) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1153002877594271752) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898509) (lf 3309943) (lf 8560226107782356140102) (lf 44531361898509)) (node (lf 97318524526761) (lf 6346436645261274316816) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928820162635) (lf 8265006130714777223212) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523735143) (lf 11812306956) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838659591) (lf 900803493190197272) (lf 5838659591) (lf 5838659591)) (node (lf 65424633258023) (lf 7822122132363240767512) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159329734800) (lf 918833288486420532) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105591) (lf 1071953478270435348) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 127555697705016) (lf 10000375941)) (node (lf 30239724216359) (lf 810743601377476654) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559213) (lf 774704906270769180) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 891797948303196180) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143932939) (lf 3375445) (lf 8781587019075087368230) (lf 42333143932939)) (node (lf 33538124849165) (lf 109964250038344) (lf 33538124849165) (lf 33538124849165)) (node (lf 6912925767) (lf 7822239234749645635624) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 130851011411976) (lf 1892455) (lf 1892455))) (node (node (lf 792713258540826760) (lf 734172510832263184) (lf 1153055660864077932) (lf 792713258540826760)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 7379508373079091216430) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317388120144) (lf 792716007318929422) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 31337759301653) (lf 878296495806578716) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 6641602569237720039448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 7822338321638029361206) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248985325) (lf 91269531746326) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 129755660517446) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 900818886352986164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341879) (lf 810733703289798684) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 15972917358) (lf 15101321425) (lf 15101321425))) (node (node (lf 112709673787525) (lf 3318163) (lf 1071971072335528016) (lf 112709673787525)) (node (lf 130304007577765) (lf 116561319805012) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 8265096200508301541416) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1044931879700856840) (lf 16577781959) (lf 16577781959))) (node (node (lf 46730922074131) (lf 900809545336029200) (lf 46730922074131) (lf 46730922074131)) (node (lf 29140480991253) (lf 7084369458605781860368) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449698319) (lf 8265006131814288850990) (lf 7449698319) (lf 7449698319)) (node (lf 13724904574675183108148) (lf 792724803412082702) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269907) (lf 918823944650850332) (lf 1269907) (lf 1269907)) (node (lf 11511056563710617518104) (lf 783709906502271000) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1540295949585891350) (lf 7896125303430559924288) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3187075) (lf 140749300744214) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 108862657576996) (lf 1138821)) (node (lf 1335331) (lf 864783498371137576) (lf 1335331) (lf 1335331)) (node (lf 12416524441) (lf 864774699795087384) (lf 12416524441) (lf 12416524441)) (node (lf 1843401) (lf 963886876946251860) (lf 1843401) (lf 1843401))) (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 135255903092846) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 100064014393398) (lf 128104984289447) (lf 128104984289447)) (node (lf 869299194305118384) (lf 918820094346887196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1044949473161969744) (lf 1892515) (lf 1892515))) (node (node (lf 122891) (lf 3482023) (lf 9076870042139403075640) (lf 122891)) (node (lf 97318524477583) (lf 684626316653428752) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012041) (lf 8264952087519248678956) (lf 15638012041) (lf 15638012041)) (node (lf 15906726061) (lf 8707908112678497615880) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230218758660702340) (lf 783709901133471768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 954842294296150032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 7527136372163099492404) (lf 6510223437) (lf 6510223437)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 13154779204) (lf 2483101701)) (node (lf 99517145063557) (lf 878307491996762156) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466539) (lf 7084306414808068325404) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 96766419492876) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3424585) (lf 1153049058962374692) (lf 1138699)) (node (lf 8560118009301034107016) (lf 105564056043584) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 55531042086981) (lf 7527055300772736909352) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 7674521149379438624776) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023080250851340) (lf 3416479) (lf 1153049061244076102) (lf 1225023080250851340)) (node (lf 97318524493969) (lf 8264898028930557345808) (lf 97318524493969) (lf 97318524493969)) (node (lf 44535388872717) (lf 7822338316140471222316) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 130851279847436) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834823) (lf 954852741401444376) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 6346436649659320827928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 17248985321) (lf 1153022669609173012) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 135252279214136) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 918829992434565166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058205) (lf 7527055294175667142684) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 11141341222) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740957888517) (lf 3359063) (lf 882806693846089784) (lf 24740957888517)) (node (lf 11068532865973856059428) (lf 963882476215304259) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035945575462789314) (lf 7379562412976084877352) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 6125057697579801018376) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248239752) (lf 774708755769425936) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7717937171) (lf 7527055287578597376016) (lf 7717937171) (lf 7717937171)) (node (lf 130306155323533) (lf 8264952088618760306734) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 11812323342) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261021641035644936) (lf 878300893853155356) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1515577) (lf 7822194189957278826520) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 7896161326730020814902) (lf 16443416773) (lf 16443416773)) (node (lf 140753864720572) (lf 108861718052886) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 10134610055) (lf 3277107) (lf 17181491270) (lf 10134610055)) (node (lf 31338833174565) (lf 954862087988478004) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575607) (lf 7896026204447548293148) (lf 12953575607) (lf 12953575607)) (node (lf 17248821457) (lf 2097307) (lf 17248821457) (lf 17248821457))) (node (node (lf 95118293049477) (lf 3473761) (lf 140753059053672) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 117660831432790) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101424440460528091144) (lf 1008898683964227624) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 7674674271766769500168) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509573) (lf 918813493921603600) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864341) (lf 8264961079325340647440) (lf 64325255864341) (lf 64325255864341)) (node (lf 1504262754050588686) (lf 7822338317239982850094) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443662517) (lf 140749300678670) (lf 16443662517) (lf 16443662517))) (node (node (lf 1279072873654419468) (lf 954870333855924252) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12416639157) (lf 7527082313574408159256) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 8265096213702441074752) (lf 16577650887) (lf 16577650887)) (node (lf 3285391) (lf 9076626829067826954262) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 135250937036836) (lf 1138823)) (node (lf 417827) (lf 1008898686447255592) (lf 417827) (lf 417827)) (node (lf 1007677) (lf 7896125281440327368728) (lf 1007677) (lf 1007677)) (node (lf 1008923978503880856) (lf 10402988040) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 92919001325703) (lf 3473729) (lf 17181884534) (lf 92919001325703)) (node (lf 97318121808009) (lf 918839888039215168) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620231119024) (lf 8265105201110486532124) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 81372987424776) (lf 1990851) (lf 1990851))) (node (node (lf 783705509597364358) (lf 3195253) (lf 8560226106682844512324) (lf 783705509597364358)) (node (lf 131403519221903) (lf 6641530507245635469328) (lf 131403519221903) (lf 131403519221903)) (node (lf 7181279307) (lf 7822239236948668891180) (lf 7181279307) (lf 7181279307)) (node (lf 15906480301) (lf 1153052355618258952) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910035) (lf 878300893584719896) (lf 1677910035) (lf 1677910035)) (node (lf 9002857884217955877012) (lf 6198808653873847435288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436416017) (lf 864790092957876276) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 129752305074196) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 15839133804) (lf 4630618117)) (node (lf 125905692565637) (lf 954857689941966892) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548349) (lf 8264898035527627112476) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 738675560569667598) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3440973) (lf 1044931881714122790) (lf 9597722763)) (node (lf 11611234443) (lf 954873083104755784) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 783718702595293224) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059469) (lf 3441023) (lf 8781695128555888640080) (lf 114908697059469)) (node (lf 106114751766673) (lf 6715389541134645952528) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344237589254090412032012) (lf 7896161321232462676012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976937) (lf 1153011673955860492) (lf 7449976937) (lf 7449976937))) (node (node (lf 819738705199775878) (lf 1008889885857701912) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 7084306412609045069848) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 7527136373262611120182) (lf 1744981) (lf 1744981)) (node (lf 16443580601) (lf 7674737328758622568468) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 127556503011396) (lf 1543577607)) (node (lf 127005338443943) (lf 1008913530592428078) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548445) (lf 783712105525526556) (lf 1548445) (lf 1548445)) (node (lf 15101321431) (lf 13154345028) (lf 15101321431) (lf 15101321431))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 1071957878195994680) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 112163273293900) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 8265006128515753967656) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 8707601867903835865096) (lf 6912794663) (lf 6912794663))) (node (node (lf 10109185075051545919507) (lf 810737552788455440) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 16308936883) (lf 783705508455759888) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 7822239238048180518958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019665060905138) (lf 127552879132686) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 84122774184073) (lf 878301993364799516) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 6641611576436974796824) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 963870384271835190) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884832141374) (lf 130851950936086) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 134154378182736) (lf 13355901063)) (node (lf 57728185999399) (lf 1008905279020490804) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581121) (lf 7527136358968959959068) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 140753864360052) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 5756068777307456864272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399367) (lf 7379481350381815316524) (lf 14027399367) (lf 14027399367)) (node (lf 15638012073) (lf 1153022668803866632) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516339626131) (lf 1008895936393117712) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 7822284257551779889168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 8265096203806836424750) (lf 6510223437) (lf 6510223437)) (node (lf 16443547829) (lf 8707908115977032499214) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386137229) (lf 89620667678748) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107875993) (lf 7084369463003828371480) (lf 101717107875993) (lf 101717107875993)) (node (lf 14430150857) (lf 1008911878103760960) (lf 14430150857) (lf 14430150857)) (node (lf 3350935) (lf 8781532967083465801750) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 107763280150566) (lf 1204363)) (node (lf 1466531) (lf 107213659029544) (lf 1466531) (lf 1466531)) (node (lf 11585104751533025017898) (lf 8265096191712208519192) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 680011) (lf 891797947497889800) (lf 680011) (lf 680011))) (node (node (lf 110512261177481) (lf 3195205) (lf 8707610890496253411364) (lf 110512261177481)) (node (lf 101716705222793) (lf 954870336271843392) (lf 101716705222793) (lf 101716705222793)) (node (lf 614467) (lf 6641602578033813061672) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 7305577260705321746440) (lf 7315726437) (lf 7315726437))) (node (node (lf 95667176464518) (lf 3342709) (lf 8707908145663846449220) (lf 95667176464518)) (node (lf 8781442908838841073806) (lf 7822122127965194256400) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 7379562415175108132908) (lf 15772262603) (lf 15772262603)) (node (lf 8523735143) (lf 792714907673067532) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838675991) (lf 864780748853870616) (lf 5838675991) (lf 5838675991)) (node (lf 31339772698647) (lf 6715317487938654404632) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556881) (lf 900818889976905780) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896681) (lf 792723704303091732) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 2097328) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 1008900880973979692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 6715389547731715719196) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1044920335231418382) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624270987) (lf 3359055) (lf 8707691956389057855526) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 963880284506996808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 7896017203845363302440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 108860778528776) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316510998665) (lf 98966985793588) (lf 1153052360450097232) (lf 97316510998665)) (node (lf 797232803100295312) (lf 7822194185559232315408) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912724082885) (lf 963864886713696300) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522370664) (lf 8707908114877520871436) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 963870386017198214) (lf 107212585287704) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 7895963151853741735960) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509879364) (lf 864791192469504054) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105529) (lf 8781587009179482718228) (lf 2105529) (lf 2105529)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 135253084520516) (lf 2617368583)) (node (lf 100617059360903) (lf 819754099167117364) (lf 100617059360903) (lf 100617059360903)) (node (lf 532543) (lf 7527082315773431414812) (lf 532543) (lf 532543)) (node (lf 193520556802128) (lf 15570526312) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 95118293049483) (lf 3440987) (lf 140750643134532) (lf 95118293049483)) (node (lf 130303739125925) (lf 1008922871206674499) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 7822338313941447966760) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 8560036922513145774088) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 878301992559493136) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 7822230214356251344912) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 7379562416274619760686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1675403390463279188) (lf 135249460641806) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10268876937) (lf 878307490923020316) (lf 10268876937) (lf 10268876937)) (node (lf 35737953542169) (lf 7527055291976643887128) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426781003799) (lf 7896107289032050409536) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105537) (lf 792724803948953622) (lf 2105537) (lf 2105537)))) (node (node (node (lf 22541129293831) (lf 3178809) (lf 130857453863016) (lf 22541129293831)) (node (lf 57727112224777) (lf 864791194952532022) (lf 57727112224777) (lf 57727112224777)) (node (lf 175926223028284) (lf 864776898818342940) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 828753601303609382) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582788) (lf 3178857) (lf 8560172056890246201400) (lf 7527046286980976582788)) (node (lf 61026049810471) (lf 6641512492847125954576) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512009) (lf 8264925065921484406828) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1153029265873731592) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 79173293465616) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 7527172381168909221904) (lf 99517816152213) (lf 99517816152213)) (node (lf 663625) (lf 1008901982499110958) (lf 663625) (lf 663625)) (node (lf 16443416757) (lf 82473304375316) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651873428) (lf 878296496611885096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288703129) (lf 7896026202248525037592) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101255833) (lf 1008916276150272072) (lf 15101255833) (lf 15101255833)) (node (lf 3547567) (lf 8560226081394077073430) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548875) (lf 3326217) (lf 91270471270436) (lf 548875)) (node (lf 19193643030) (lf 819747494782369827) (lf 19193643030) (lf 19193643030)) (node (lf 106115288604825) (lf 7822284261949826400280) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101239449) (lf 963882478899740748) (lf 15101239449) (lf 15101239449))) (node (node (lf 40134926016521) (lf 3473723) (lf 135255768875116) (lf 40134926016521)) (node (lf 128104447402149) (lf 1008906378532118582) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115557171377) (lf 7822338307344378200092) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925351) (lf 1071957876786708536) (lf 1925351) (lf 1925351))) (node (node (lf 139279) (lf 3285391) (lf 8707908139066776682552) (lf 139279)) (node (lf 97318524510375) (lf 7822104113566684741648) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638077641) (lf 7527082324569524437036) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 8707800026287440527368) (lf 7315693645) (lf 7315693645))) (node (node (lf 6641530511650192507012) (lf 774708756306296856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 918813497277120528) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 8264961099116549947444) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798732086116386258998) (lf 91269397528596) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 135251071254566) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 819749693805658147) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564851) (lf 6346436651858344083484) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 10403020812) (lf 1810587) (lf 1810587))) (node (node (lf 7379454317793297612932) (lf 3211591) (lf 8781478931584518651940) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 1008911876090257472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 8264916056523206393896) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 82472499068936) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 3449251) (lf 8707800060372300988486) (lf 44531361898505)) (node (lf 106114751783085) (lf 7379454313390888255504) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551710789) (lf 864785694911365164) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523735087) (lf 101164465455116) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838921751) (lf 900827138058944536) (lf 5838921751) (lf 5838921751)) (node (lf 65424633258007) (lf 7895909108658213191704) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159329702032) (lf 7896161325630509187124) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001657) (lf 140749300727828) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 129754720993336) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 819750800632234030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559197) (lf 6641611578635998052380) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 10403102742) (lf 1843421) (lf 1843421))) (node (node (lf 24740957921293) (lf 3391829) (lf 8707908129171172032550) (lf 24740957921293)) (node (lf 59927477723173) (lf 954875282128011340) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839052807) (lf 7896026211044618059816) (lf 5839052807) (lf 5839052807)) (node (lf 7449944167) (lf 134149546344456) (lf 7449944167) (lf 7449944167))) (node (node (lf 936828446616682632) (lf 878287698908119056) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3691421747) (lf 6715398548333900709904) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 7527082325669036064814) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986913395) (lf 7674521152677973508110) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301641) (lf 783715955829489692) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 6715389545532692463640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509764628) (lf 7896125297933001785398) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443613373) (lf 11812388886) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 130855172161606) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 918833290969448500) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 516143) (lf 7084369465202851627036) (lf 516143) (lf 516143)) (node (lf 17248821471) (lf 16375832692) (lf 17248821471) (lf 17248821471))) (node (node (lf 95118293082253) (lf 3375457) (lf 140751448440912) (lf 95118293082253)) (node (lf 103915728511117) (lf 1008923970718318659) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 954855488435683368) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 140749300629512) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 900799095143686160) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 7379517363785671557136) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449665551) (lf 864786794422992942) (lf 7449665551) (lf 7449665551)) (node (lf 1675403389523623988) (lf 828759097989333006) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1269899) (lf 918841536836894748) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 6715425574329711493144) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134471) (lf 8265060184905422045248) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 7305739397988488773654) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 114360215797796) (lf 1204357)) (node (lf 303139) (lf 900812289283219496) (lf 303139) (lf 303139)) (node (lf 516157) (lf 7822320290746845429784) (lf 516157) (lf 516157)) (node (lf 15101141145) (lf 1008922873220038740) (lf 15101141145) (lf 15101141145))) (node (node (lf 79791760605869319544422404) (lf 3375425) (lf 17181818990) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 107214598553654) (lf 101716168335497) (lf 101716168335497)) (node (lf 9445602264933595545776) (lf 7896161312436369653788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891))) (node (node (lf 385039) (lf 3506545) (lf 7674737355146901635140) (lf 385039)) (node (lf 131403519221927) (lf 6198808649475800924176) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 810742499382820908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 9076842994153359736840) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230220957683957892) (lf 783715955561054232) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 8265105194513416765456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 7822284277342989189172) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880247) (lf 108861583835156) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 13288996934) (lf 4630585349)) (node (lf 125906229469349) (lf 900827139401121836) (lf 125906229469349) (lf 125906229469349)) (node (lf 1466523) (lf 7527028272577902870556) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 882790748511567884) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3457353) (lf 1153052357497307172) (lf 1006739467)) (node (lf 1400875) (lf 105561572532288) (lf 1400875) (lf 1400875)) (node (lf 46734412128261) (lf 7822203205952626606120) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 8559964864919107715080) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023080250851336) (lf 3359103) (lf 1153051260267364422) (lf 1225023080250851336)) (node (lf 106114751783057) (lf 756683910691487760) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928820162573) (lf 7896125292435443646508) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040935598) (lf 134149814779916) (lf 16040935598) (lf 16040935598))) (node (node (lf 118209782161559) (lf 954846689523949592) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 6420223625954293252120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 963869284760207412) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 7305793440084505690132) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 17181376568) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 954858789453594670) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548469) (lf 7822203199355556839452) (lf 1548469) (lf 1548469)) (node (lf 1810637) (lf 1441947) (lf 1810637) (lf 1810637))) (node (node (lf 42334217805837) (lf 3408215) (lf 936849889374634040) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 1008918473160097859) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 963880284776317062) (lf 7527136365566029725736) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 792723703497785352) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 878296495001272336) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 7822203192758487072784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 810743598894448686) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 101164599672846) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261038683667218452) (lf 819740897712562204) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35737953558581) (lf 7895981166252251250712) (lf 35737953558581) (lf 35737953558581)) (node (lf 14295802005) (lf 8265096208204882935862) (lf 14295802005) (lf 14295802005)) (node (lf 140753327849660) (lf 114359276273686) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 127557308317776) (lf 11208351879)) (node (lf 22542605918217) (lf 954862082686738484) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575599) (lf 8264961085922410414108) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 2097275) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093893) (lf 3490145) (lf 1071986465498316908) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 123156242088032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 6641611587432091074604) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 8560117987306438590472) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801187861) (lf 918841536031588368) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 819734305474789392) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262754050555918) (lf 7896125293534955274286) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 2007269) (lf 1153022669206519822) (lf 2007269) (lf 2007269))) (node (node (lf 1279072875734867988) (lf 1008895937198424092) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 106115288719529) (lf 7896017195049270280216) (lf 106115288719529) (lf 106115288719529)) (node (lf 14430036119) (lf 954868682575216704) (lf 14430036119) (lf 14430036119)) (node (lf 3293443) (lf 1153022669743390742) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 17181212708) (lf 1204359)) (node (lf 1351843) (lf 1008898681950724136) (lf 1351843) (lf 1351843)) (node (lf 516139) (lf 8265060162915189489688) (lf 516139) (lf 516139)) (node (lf 761939) (lf 738675560167014408) (lf 761939) (lf 761939))) (node (node (lf 92919001325701) (lf 3506497) (lf 792724804888477732) (lf 92919001325701)) (node (lf 128104984289445) (lf 918839882200670272) (lf 128104984289445) (lf 128104984289445)) (node (lf 1153027620096901296) (lf 963856090620674076) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990819) (lf 6051198663690790535176) (lf 1990819) (lf 1990819))) (node (node (lf 79174434898054) (lf 3228021) (lf 8707800059272789360708) (lf 79174434898054)) (node (lf 131403384938639) (lf 6715317483540607893520) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996939) (lf 7896026213243641315372) (lf 5167996939) (lf 5167996939)) (node (lf 1067481769849749676) (lf 78074720927756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830433718291) (lf 819738698689306648) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857885867424645268) (lf 6346382606463792283672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223377) (lf 7527172400960118521908) (lf 6510223377) (lf 6510223377)) (node (lf 135805189939383) (lf 130851816718356) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 15973351534) (lf 2483200005)) (node (lf 125906229436549) (lf 954857684640227372) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575925) (lf 756690507761254428) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 828747553117241358) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3457357) (lf 1107982276497424422) (lf 11476770955)) (node (lf 15772000427) (lf 954873085252239432) (lf 15772000427) (lf 15772000427)) (node (lf 125907840344261) (lf 7379508369780556333096) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 11812274184) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015049) (lf 3473791) (lf 9076843033735778336848) (lf 97316511015049)) (node (lf 106114751733905) (lf 7084324422609508073488) (lf 106114751733905) (lf 106114751733905)) (node (lf 100344827885064449117683724) (lf 8265096202707324796972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976913) (lf 828759097855115276) (lf 7449976913) (lf 7449976913))) (node (node (lf 963853893275631750) (lf 1008913529116033048) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669479) (lf 7379454317788934766616) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 7822284278442500816950) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007225) (lf 8560181044298291658772) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2617319431) (lf 3375405) (lf 129755526299716) (lf 2617319431)) (node (lf 100616656707719) (lf 95668451393582) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 6715425576528734748700) (lf 1564735) (lf 1564735)) (node (lf 15034212566) (lf 13288824902) (lf 15034212566) (lf 15034212566))) (node (node (lf 86321394720907) (lf 3539287) (lf 1098979475960266808) (lf 86321394720907)) (node (lf 97318390292621) (lf 963886879429279828) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 864783495888109608) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1153011673687425032) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 810727102260609040) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 7084360451406527102992) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 7896026214343152943150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 864776894657355804) (lf 10268893333) (lf 10268893333)) (node (lf 35737953558553) (lf 6715398552731947221016) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 1008906380545622070) (lf 1761367) (lf 1761367)) (node (lf 1720444884832075838) (lf 134150485868566) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 135253889826896) (lf 13356032135)) (node (lf 57727112241161) (lf 1008913530995081268) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702584) (lf 7822284264148849655836) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 1044925283906158628) (lf 942147) (lf 942147))) (node (node (lf 7527046280383705464964) (lf 3260771) (lf 140753998577782) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 6198790635077291409424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 7527055302971760164908) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 7674728314962298044424) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283283) (lf 1008885487811190800) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 7896071233846752313360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 663629) (lf 954858786970566702) (lf 663629) (lf 663629)) (node (lf 16443416757) (lf 8781695092272004923406) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572181645) (lf 85770363232284) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416639145) (lf 7379517368183718068248) (lf 12416639145) (lf 12416639145)) (node (lf 1761493) (lf 918844283602698312) (lf 1761493) (lf 1761493)) (node (lf 3449251) (lf 1153029266813255702) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3277079) (lf 108862791794726) (lf 1335435)) (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 954846692342661144) (lf 1564861) (lf 1564861)) (node (lf 1007691) (lf 936833943771676680) (lf 1007691) (lf 1007691))) (node (node (lf 110512261243017) (lf 3227973) (lf 1153012775078117412) (lf 110512261243017)) (node (lf 128104984289417) (lf 963875879145439267) (lf 128104984289417) (lf 128104984289417)) (node (lf 680003) (lf 6715389554328785485864) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349))) (node (node (lf 95667109314694) (lf 3162487) (lf 9076843027138708570180) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 7895909104260166680592) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 7527136367765052981292) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 8781316788803793485836) (lf 1040495) (lf 1040495))) (node (node (lf 47832447000599) (lf 864774695835664408) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 7084252369413516525592) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085524113) (lf 7822338320538517733428) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023669) (lf 8781388850795878055956) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 107764488110136) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 1008913530458210348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074909) (lf 7822194192156302082076) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1071941932995690510) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 8781478932684030279718) (lf 7453250302387237781643)) (node (lf 1417261) (lf 1008916280780783688) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 8264952085320225423400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 114358336749576) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697043081) (lf 734170311808974864) (lf 8781713156148537688168) (lf 114908697043081)) (node (lf 864788446912544912) (lf 7895981161854204739600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323595) (lf 1008900882987483180) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260479568) (lf 81373390077966) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 963870385950048390) (lf 756694358065217564) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 8264898033328603856920) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200348022960848916) (lf 7896107283534492270646) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1908921) (lf 1153035863748902932) (lf 1908921) (lf 1908921)))) (node (node (node (lf 2617434119) (lf 3506477) (lf 17181474884) (lf 2617434119)) (node (lf 127005875364007) (lf 864790095440904244) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 7822230220953321111580) (lf 8523358271) (lf 8523358271)) (node (lf 23623114844) (lf 15838961772) (lf 23623114844) (lf 23623114844))) (node (node (lf 112710479093899) (lf 3473755) (lf 140750777352262) (lf 112710479093899)) (node (lf 130303739125901) (lf 1008922877850550356) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 8265060171711282511912) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 8707610875103090622472) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 7896017190651223769104) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747527) (lf 7527136368864564609070) (lf 7449747527) (lf 7449747527)) (node (lf 1675403390463279156) (lf 17181032462) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12416393353) (lf 900809546141335580) (lf 12416393353) (lf 12416393353)) (node (lf 31339638497305) (lf 7822203197156533583896) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426780905495) (lf 8265042170506912530496) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 828759098526203926) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40133315338247) (lf 3211577) (lf 134155988795496) (lf 40133315338247)) (node (lf 57728185999369) (lf 878307492667850806) (lf 57728185999369) (lf 57728185999369)) (node (lf 175926223028280) (lf 7822320292945868685340) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 1044926383417786406) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3211625) (lf 7674737348549831868472) (lf 1171471)) (node (lf 61026049777679) (lf 6715299469142098378768) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 783720901618548780) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 7674737322161552801800) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136316053) (lf 107212048416784) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 8265042144118633463824) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 7379517383576880857140) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 783718705078321192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526453) (lf 8264961083723387158552) (lf 12953526453) (lf 12953526453)) (node (lf 1761481) (lf 7896161338824648720460) (lf 1761481) (lf 1761481)) (node (lf 3178761) (lf 8707800033984021921814) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p32731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6a935c217008e08e2934c45d2411499e00e80df23112176486885c90c3226c43052658d961bc2931c2b1060549863618240a4bf1bec395525d816a03ca92dc471078149660ab81b6a4af161408487231ee545d618187c322e949360658c8a90b3493442c4225841e00cc1648224a4ab055c0c65253816a0452928d0e321ca493e39a90e0a49b24b4499453b88de14ea925c33124931024055488b9276107444d888aa48f24d443bc92710ed07fe0f181fea48b02d407a524383ce078c07a491592562452920c0b5022d48fe10d82b5004d48f61cf824ca47711bc246523986261caa91bc49b00c6132248cc907123148d61a88432a46701340c4523184321b8c34c45e982be17a42d9522f811a210e421922d92562002915d18311f9232649388c8a45312842829227808612fa912c009108224a43f1522388b611e2910c8e90cbd487e24c84b0914b24a4452521da01240cc1389018a437083c11252199612069c57f521789321a8427284b0a42b202c4225213856610ca908c74f0c65483e1b486a3006e089a43ec21100be0e74125884d87c62134494887ca41b1df43e6520b82ae062207ec5130c7214d207cc0f9001a03f2904d1b70cbd481e231819b040d4816233810f0411480e33091b788fa3f1647788f1112d14ee1598327063d14de29b86190a753d0e31b865a892f192c3b887d0892b1fdc41c41918c9e1f3a0c5c18b001e0642055c497083e1252054c0ab001602a2480c04d0975220600e8017022d1fa600487e90fcd208e38085208fdb02e42a080f68faf19843eb83e5a2c6239a08ec327236d01fe475807d924e208a001c6b50971000602b805900a604840008f51205e407c0288002800b1a8c11240018242015402b805300a200047a18fc51f8e000e186811c800304a4090805700a60144000920520623d4c08e80031e960c548124003861e0c347ac4001800a04a403e807b00fe048402b805300a2000c000920520623d4c810830d04321ba414691e104ca41bc1da82810d8e410c80786a30de223fc48087e90fda210c440822507ca0afc23a833e851b086436e828d04c947fe1ac8432a03b0d441e1487fa3ea21fa134c43922bd001602a805700a601441cc800524063d0c7e28fc7061a4782002c399025201f403f805700b2014c0288003000241847a8902f203e0c3410c826904c219f434386c50dc61b74140906720c6403435180050de2407447f87e91086089415f82c923fe4192902c051099d480e901805700a204a481084cf8946133a901c3990252014c02891e1240640c41868f52a4071ba402884f523d548062508217009e009a8ffc5490e2d47f62a485a2a3f747ec37847f18fe2246a71fce3f0c6547ee8fa88fea3f31b0c02784bca3ef239445051f59256210a267c5ef09ea133a482c6db23d5212e0ac8432800b1b1c35080030002001437880cb120a08943fac7f5109502fe0f380bea3e70c2c1838432a3e3128c26751eb894613428f2c4a323d51ff641f86610ffa23ca41ad1e5106947be38c831ea3db15ac8bbc7f9107522fe8bb88bea3d71ba4268501da0a2478480e51e9843209a28f3c2b3064a0c7a45ec661117a479649888e683fb19340fe44d5894613528f1c4a30dd213528e8c1e323a1478610c86e904d1248622384929017248440540058d8e00128efc6a10d4e1d128e7c1e3239d477649888bca3b719142aa48738ffa21ca8ecc92b1139475e3748266919b24c446651d5902e23a23fcc7f9117d474e47488d5925a2162468c8f111a91fde3fb88d090f72354478887aa383078c8e051d18ca2473e22381fea39b22844728848a397193c2ad51c9888a46aa8acc65122b1471e43889271059470632991c0800b001400086a109624716378889d125623fa8e1c1e7022d470622a81fea36b0cac8da492f925e1d0236fc6df0e5146fe159831aa37b0884805468f8d121a3c39451bb8cfa19fc394492f925e24c4484490b8ff2242a8dcc7c30e3e1f4a8dbc445091946d6203848ca3670ff48b051b1879646be2168322a35b086c10e8432a34f1f0c22f871f234e11ea8d5c2b305e546a607f8322a2bf1f0c8af51a7a2b61f5a8afc71f22bd469628f8632a347114c38a87d0a34309c480a519f8ff22054096482b9122205e496882a8ff71fec40b519d8452112c176519b912221be496886ea33312942538632a32f0d1c1ba51958b5617028c9c5ab0bc946461a8918f8566112c219518d889a05e4240518b88960bd41798229068146260ff81fb089a06328c3c6bf097d46164209183925221328c0c10f23011cc68ad847e8e5f1cbc3438730a3031c8c7ac517f820a3d328bec10722d1046e08d8015023945ee49d917988f222663fe889890d71ff443548f58f861f5a3f2c7e511ea19ea8bad1750fad45de4868936a2eb24dc433c90d10cd218e4988862a2e7055c01351698f8645a28b8c45d08fa45be104916d911e45ae4988834a2d31c7c23587d722cf08248b2c939107b23c441e5163926224ba8b0c4430919457e22f87d722bb11f48adc92f1262223a8acc1e301e211440ff515788b610ec23e80c7112e07c48aac7fb1061454e06381f1025a4546415892d1021453e2c0866083fb078c0bd81fc8903078c0fe447f8902103c23f514d8c7610ec0f7514b88ba081a8a4c7230e85451e1eb845908fd) (ReplayFast.packedGroup 6 0xecc130532785c20e0411c53258dd20992991c2d508654c8603480a6a63f017c1ce92a6a63b232446c531b8d8208fa988c03b09b64c4411352ffa5fe23fa973d2e701494c661a8847107894c5e22591aaa62b03ac2ab5313835648fa988d1f511fe4992987c8a30fea089a986c8a104ca08fc8c8823ca6171b0c11f530991161f62983c6c304794c16171823ca607010411c5301a41e1a8c8fd52ffa3ea089a268c06b09a14bf629185a2a5f717440c652f982f24bde22692f58ca21202979c6a30de1157636682770495155e2ab86250ab9485e47f91d90af2485a978c7690d314b8e1f8848c85bf0b7c37f92e2a5df197c976c86d11d14bae1a8838ca5d30aec34c52e78c260282972c5d309814b8e05b82bca5c314ac90b52df85f20afc19e52dd89160d0a96dc6470f914b6640b914c8da7017c36952d7910e20a296ac46f09214b4e35086f0a5a323fc378416182ee0582967c69f0de124b601a892ca59b1aac25952cb833a066c6df52c98b9e12fa963c6290cdd4b161a8838ea58715dc90b52c1888e120295fc28b00d2241a8c3c5d3230d4aee03591f0a4fb01ac47c40bf8a3e02fa93dce750c6546c623891b0879710b41e551898d621bda8a9c067036d24c67a481251e4124b62969216925311c41e1492781ae009a491c649089a07fa48fc06703b2028a486c5610abe3d8a483c30f0dc6099247dc6e909a523e636d84d291ef18ec32f42678512099a478c4e324f523be0f1918891cb11048a944b1893212c22a7c6cd0a9d238e25092ba85ef01bc17b48e180ca247a44dc49b24f90016107800481fb15d407e4227841e089a25ac4990969093e108824e848f084412344c989361322125c2110495092610882488fb31f0c3ec47d58f861f523e9c7c30fa520fe44d883e9067226c41948279136209a40cc89b103122164788884918323c447748b991e22302446c8f11171209647888248fe722343f947ef91ca1fba45bc90d116d22be48688ae902b243440a48ad924e22b2438c92710e121b6496886c8fd724b43f54155925a0552459c92d1165221e498888690eb24c443a434f920e0d3a46fc90712451f8e49487e28cf723ec33d48dd91f219ea46dc8f70cf51886471862091b32374310488991be1882443c8d90c412216470862090db236c310441d9112107240dc88708391fae442841c869f21b41a7415590360552004c7eb00111f8e3f180088fdf1fbc00447f38fe6002295ec6e109990a860ef82a0a517018c945439789460e5a930c21724c1089635482248bd3129c2f44823894a208a907c27b241d24062508900823b11bc08e44cf80ea133a001c4a1000505860f28160857b086c15e426584320992131c21904c51486252852083f3078c0fc41fb83c607ea100c1e30401090610b8240847f085c11f423b842e08ea11ec2170479098610c82608977128425d44c189421302269c4a309a50d6e10e835a8b67129c2d94239842e08e225ec4a1097912e625084b88be31b942f840bb843602ea8f0c07723c147e625091f8a347193c8d152bb8a9612f2495c42d08520f0a17bc28b026e0292126c6cd042248ac12642f185e2108c17b491f853a04dc05047e7826e4a2233cc8ff11fa24ac49487e7123e002433c8788a573061c00e80f2a56f01ac95ac6e123d50c2635d8308a32311c48c8483190621074478888890ab223442a46d384ea1b4a959c51f0ab14ac61d88432896300d406584b0a55f010c28283c8a4e709d4939454f84ea153c915d22b0de14ab6050800d0231099e10c826704ca0ec48f952678ca2499a1dbc219076d06f637281bca55723a4463c92d118d0ed614483b4a55320ac23b51e380ee478a259c49909654a9e108824c8da7084436686d281771bfc05d51d7824602321dac219076a475a952c07109a9220e474865a876f1b9c1db41db83b6220a2f8c4a300ea17c426952a38dae1bda950c6ab0b761d8a94fc39f109a153a94ec1dd110700fc05345038d6a173c28148079262220c20e48058936201c402888d11ca22a442984c9033e4a2a94dc6b1251d4a660ee803f01454a5e37a80a289a3128c36d84ff09a14a5610c91d6a5271e541e344bf894212fa948c42306312076494881c8da70e74126430989420124184454f84221b4a1dfc15103510c262a884bc85b3153c2a2863281770c2416c80bb05790eee1dd83bf0865228610c82668fe31fc4450523d9252247a369c6d324794a3e37d8716876f0edc13345038942140a916c817106d227615d84328f1748b444e47878f1619cc3c3528d84221b4c1d4824c8a070134281528b84221b5412645038a0612fa944c1df053a02a218ac31502354a1e48186f0a4e70e741b6884d24e50b9e2e7818885af0b9c16b8432a50b0ba42a880f6a507229447e528188060ce2913c4a309e6489a8f2c07723c949fe35f85cd2451461e2509186a4fb1b442ef84c8a4f7499402c8903011e49e647288048793076403380a6878f0f1c21383c8a41f083c9075273842249ca93bc00f001606d293ac00b036d49ce366805f0499133625184cc903f241c40f42a185421434054439780e213420c2c22d030a0e4e1cb8421072549c68b28206a3af01dc8eb41bd8bda13320dcc1bd002e06e2937d26f24e2404413c9044a4e309f413f900aa4df3b0475c827b1d6549b6849901706de)) (q (ReplayFast.packedGroup 6 0x529e02594a6a9ab49e448192d2a9a714042a485cd0971534602c84c8a99f07940f1804b03110e2e1c5818ea99b1bec91854c38d76530aa65c6870e2d53260f285ef036d531e36486f0a98b08c417654c38a9212f2a60c36b073e2972a5fc4f52569022e02a81c3011552f672b84db1cb91e2e90f878b011952ee2eb8399077f01540e183bea97307940f3823d042e1a0c01354b788ba11eaa5ac7ad0fa152ce0ce8204a41b192c227920ca61b1ba403b930c870b0e1411d54b1819e07c29c1c5750c72033c0f893830ef552be10d8219063152b631d93a4a9574704022946ca9531f0c31d886ca94f0e2ca3d54a585720c7a2a9c4a1094a154a3bdc63928391db63b6877b0d31528e0418130a9430ac48bac10922e9527e2b587f911a545d62349174a93b475432f549b8b06526631d9497a22a52568ea8660a92720d43315491903223caa47c6bf230e12fca46c0ef0401522e10482d3906a197a167c2d308260b3a88ac441018e07c2782d1151e0a137489254898c9a1f6c3b89484a90f03fc0a4548588aa1f32a41c5fb1bb9508e3299422a8db194ca365481881a0cb4129547f835a095c3d283c6a8fb05e41c9509d8872509a76aced5215609dc84e547b8d8209021bbc6532319094e12982a28643106c1bb431d864210a418e5451889a5142a3cc251078d51de495831aa8eb1adc12054738aee5052a38c8990c4151be07491c0a8db1154240546b88aa47042a68190a2b7456ca0054478c8e511a8bac72122e951a6237833ca8cf102ca32c7dd092146d623791b4a8c711243ef936aa8c3102c3f08490a8bf102ca18545d88921f3aa22c46b0f0a5112a2dc44307fa1242a2cc2b1048a0c02a2bc2b1021e0c0aa2ac72121af11ac47a50d3a1a61f1486b545388de0cbc246545182f207e2a27c58d125d513635e823ca897119c15887230a26043c435c30310d615b28d9c46f236551260878f68a88f1f7c3e7535585624d523a9c7530b6551160d387d922ca082a8f7c0ff23dd510e3b9838ea88350dc181543f80e60982a1ec43d28794e1e2049386a87b0d1c1e8822106e2216c169543b8d7a08eaa1cc723060550de41e8868a86b110c9b5543388ca4f72a18c447092150be36086bd0fa150b607491d0a8570cac249542988921f749c951b3865e46caa13c2b105a1509603c82a8a84711543e7542188aa07f242dc87110b5507e0b185bea83b144c29c541b8caa19baa0cc7db2735505e35c928ea82b117c9f754138e061f42a08c2430efe0f1aa07c25d24b5503622f87d4a8170f6c91152e388da4b8a468c59d26f9179646885e4a8130fbc2465407888a4f649e054058fba02aaa01d1632801036607180d8a80311ac9ee53ff87b611e29fec88f27f7458c9ee40d981b2009a9fcc33304520a8a2acc6290ab14fde2aa93f58d7612fa9f9c87311954fc63bf8193078d4fbe38f892ea7db114c3ed93eb8c8e1f329f4c785075e491c3ea53e78a2614ca9f2c87710714f8e3718262a7b711449ed53e1a2c623d29efc26f216920ce41988caa7bb1c7c47a53db8c924dea9ecd1c10ca60ba43e753d78b1a196a9eac17907214f4e11493cf27a31f1417753cf84520e3a9c8c445064e4e429e6c0e723810eb612283aca797144c2b653c982c60e4a9e3c17f07214f160378026a7871c8449753c1881602aa9dfc065023d4e06460865a85330a649c053bd81d60bca497c92f11e94eee8bb856ca77311b49dbc3f309194ed61a382451036219c18053098f861e141a39308a76711b41f98490a76311249c953af88d6459c3ea46e58dca13329d6c8bf0ad14eae28993a2a753059c7cb53a78e4e23d28f6c1a7098647b410553a582ce07ba9d1c8f5117e15b29d0c42d05dd4e7e0c18480a73b0ffc055539b8ee61f329ccc88512714e5e46485bca72b1dc43e65393865e4e462378492a71f1924960538d8f0a1f529c5c367100d07ce21e863d019e05bc0f95389880e4e1e19b80aaa4930cdc3f09248a54746ec95153858dba098a435c86b11854e0e45b882ea703010405348d191a224e29bfc6c104754df62908632a6f7039c0ff4821902e20828b0c46d07ce45829bcc04b04714dde0c9877f07894dd61288318a6e71adc11d53718c92473a9b7c64903fd4db603a91f0a6d711b41f88490a6d3205441d536788e24ac4191527d89fe49f21f1d33106d60f8a97dc15703ae011497d517380da45ca9b2c6d504954d86351802d10021ffc8fa9183000a089c2ae843d05621b3402b855d254e0d1c2309360a6c710f41a3846105624d863f5935f90ca0c0a9aec07125694b362dd92cc91131fe4444535ba4f2240c9acc6cd0de14d5e0878afaa6ab201c42b82d0a6a7011c11e5351911e11f299ec6c326791d4693c808c86b71d441ad530d8d86013c986534f80961b041c5823ea69b233c2f0534b809212ea964c4f125914d26361804f09814d1e23691b2a68b00bc04753438c66056c2d951d78052014c8eb53418bde13c447d533f85260e1411f533d809e12fa99dc5eb0bce18ca943d279250d4ce62e78900a30f01348c348e38092238a99bc5ab0a7222dc4445335870608fa998c36b26614cce357921e89ef1b6c27b53318d5a089a997c351078921fe11383e390fe0f8a996c6cf049513de27b8396a65704ec08c5329a64e099c33e823f047a0dec16a91f30866) (ReplayFast.packedGroup 6 0x4c463579310a4cf003493354678eee534a9ecc6bf291d388e3568e22a7ab1124a33477b8aea1dea045c02b01154f3e22693d4a74b114c9ec539f887e4e929c6c44b279d4a160249284869f08541a75273838a49ca9bdc44129614d96232938c9d0f113c74343858d820e12999c03b2665018e0319364a59b01d4a64403980724b329a0c45126f54c9e326939ea59301349644e3985264c9a44dc075268106f625181bc80c3018444d41fd888e07f21bfc6bd1c710d6e1bf835a9c6b1afc71a5307809e4c1aa23c449288d5216329948491f701dc47d5261809e4982a74d40107ca453a9ebc63927ad52c632094b0a9c3190423d882b29614fbe2c093eea9af07fca5580f6a9a70d440c194d6a98f113c0bf877d0721530e128925aa97310e423b549f91fe531aa47c4b90ca2523aa28c63f222951368b59163040e0e843ea4e718c8239c2741c3531d054f160739450a743239c32f53758b02198a972c3d508fd4a861049369025d49ee0ce8206a39b1f0c33087d711ce1c648b5853b01fe0822747c65f07ca1f52746c47126e93a1e3b987ca9d0b10b4210822905dd3a0e18d831f016a4f12740c44b080608a49d093ce9cff16440964e7d825a203c8b582089cef19440ff4e758e2a0642738c0c903e138f6034828b014938ee0208295267d38e602382eb048138de2d5949f0bc50d6e0ac835a8abb015c2ae4e35809a4b92259c03b0d5e12ca715ce27024638c2711c36f044d0ede72f8e4f05ca1af4212842f076e0e4411d438585260e12710c6bb29a5387e15f80049c3b0e741264e1b80da047a70cc40705452436357890c9697043c5a5490d8076243270bc03b0d5e486a709c1e503ce27fc5008026921b487c8e6921a8fe31fc457e816916291fc60b7816b15e918ae420881d03511436350921e8a0f13bca614287850e393a27dc3ed080a06e21dbc04b267d0a1e1438e5e8343228c0d087f2850f14341358425085e141c27d86bd267e0b94025823b07221ecc1db94ef050d0edea838e211c3209d470d4287876e13ec135933f0016141c2868907050e388c3f8862b1d0609fc74647f19d0e09fc747462b8ac638f413f8e36850f0b9414344fb8a0e0edc286826b0fe253bc3158e1f1c26386ca828e2129c213ec2b08e1c8c570edc135850d0a0e1fc4a77862b1d0a38dc74194e109f61584740462b876e09ac28685070fe253bc318862b0c4e18bc13c8e7f201e538427d927b1d1224323f8ce711c2e38641368e1a8a0f0edc28685071c561efc3f84e2b84d6109431386bd05ca0e1496e87cc8fe309ac73b94ef0fe2241c7118e3b1c6a158c71547f19cee01dc3f88e1f1c3a158470947f19c6a39d42b08e2a8a0f09ac283800b267e0edc28687bf1cee01dc0378e8929d21fc2715d00f04fa3a323f8ce391c3d141e13584250c4e141c3f882e51c551fc63df87f09ce7047c0a342e7809a0b9a3f8c50d0fe1388e70f8e130ac6388a283c3b70a1a09ac33e867f0d761ac435e94eb1ce6141c73bce772a123882739c6310c4e03942aa47f1aa063852283c265065251321dbc3b70a0e542c3f8850d1cfe53e47424e4d8f6e53da3f8ce7d076e166c27a85072a1604ec13584250c4e1af4172928f0fe238ae1c294f68fe353f413f9500876f5434a858e7d028209ac73986bd267e0b9402583b70f7e1ecca5c43b784d608ec1ae81e703ca48047158e531cba390c13b827f09d2393472883b7070a39a47338747259a1fc49504e73aa16540ca85826b1ce55436a85826b00164cfca8695031ce71efc739550daa1639f4135800b267e04ec28384f51cee39d47448e3b0ace38d671e827d1c693a26371830f24bd39d6744827d1ce9542e2868e149cfb143470a826b1cfa1af499f82e5009608ec1a183ff084a10bc1c887b31ca209fc72e5507aa0e542a73ec26b2a061efc2838e73a9c239c6739827904e639c2739ce7d04de39caa81ce4904fa3972a74d4e904fa5402742ce8504fa39ca73fc27f2a0539dea868e7f04de39daa86c27704fa39c2a85ce8504ee39f2a84ce1904e2385aa83c27f04e639faa82c27b04fe385aa81ce2104f239daa80ce3d1d12159c74754e98c6218ac313862f29d249eaa7ece371d02159c743450daa0209aca7e86dd0a1a4622a7ece4d29f23944135826d29f95406a7c826b1ca2397413d94fd9c9253f472754ff8e520c8aa7ec041267d51363de944ca9f71dcc1ca54f98f6e109431394f78f7a1f32a75c1e503ce53aaa26c4250c4e1c5c35c87cca67f0b94a2645d38d824cfa1c5c5d30715200e40588029087210c90754f5808a03ca917c6af007648bc90d54ef861a53baa79c26f011919d610891830496091c33a81a10fc5183e30785fd099953c6005811ea9df079c992c06f023d38fe8b6847a9c7338fc71c4e8b80ee4c9273cc85d112938fe2b185611d1538ee73c827d1d1d38e6318862b0c4e18bc71d8e3f0abe38e2173c1e503c60b9aa76c529110d53ae3418685004d53a673c85671c69539e28480a8a97b52f472954e58fba124aa71c6830d221c5aa70c6dd231138be0d78795078938ae0f281e71c56480471754df8ed21f32a6ec7690ea9536e23d94d99f8a453a717c029005e38ba90ad21501a952e6212842f26e652e40258390850f109421786dd050e4dcca5c88a10ee6012ca6bc3ed072138ae01680291c55))) (q (q (ReplayFast.packedGroup 6 0x40647a682ff206d3a0601e80a08dcf56ec03381b48db31b64225848d1aca2aa40908cd52056393c3a6835108663a041e286e704ca01bc8bf4e81a0561d341a8807304ca1b74819827b04fe402475b8231262657123a6c24304c654a436e827f20651b66225848d1aca2a94554958704520a8c1528e811b760d441e183c1271a0e3436c95bb00ce1d34359803f004e1a640f3958c9d03112c2468d651d02561aaf4c03d01453a0611482a502421bd46ef859520564064818839f0b5240ec3ce8e812ac615348ce558788961234554812119aa55148158e4f203236ec139835107823adc03395c50356561aae4d5c91dc14ab604183d91d713dbe7b792ad1de9579eae98c24abcb11ac9b281a724e1578e23395d2abc304147a755dfabbe09e41399006abbf3ad41368eb286fb0df421952ad80ca4ab2aeec1210681571622580672b8a0282aedd0c11dc209e484f55d986aa0e3aae2c2312b89575e03381ba860b0414a9e8721060a20eaac3c44b0866561c0be923eaba30acc18c91bf01fe1c64ae88208abab01a445055d38e4254f4ae8d16521ad573e3818744ab9b26dc1f08a18ab9703b417655218c9a54829d3c47d111e458c9d355c99dae09c478855c78876457aae2c03f07195706ae083e107ae3322ae0cbff07aa2efaac7d58f08fd56ee1a981570719567623f847d087652965d483d718dd504e1a9838ea487041c7af43b786ee490c1db9231a2be462e21d843918850ede20287732afe468c227812123160acc1db8229271a0c9421383551d0a0bb4388870d01ea491401094a524620c621dbd18b0ee6101422792432b3a0d448c8838f0c4e504c1db559d88be457c21d8c6f186a4ff4972518b880a1dcc8d1924308be5674114956322be10ec645859123161c0ca0a518ba346322c2c88c530242462c06095bb101e5624096559da48604841a0959d0876314cad7c7210e5e40daacec7732346117c23e888f112245ac40b953d2ae555d695481eaaaa731bc21d9574a79f1ddc0bf8392a487490c1bb8d3f0872113c3b984051932031c9e788912aa6375c1a88391071e56bc10f882f10ba0b2c20b847caaa710143b98d3f19324f3c44884392b8153e6aa9882ea79f031c21c844f102e2354ace95af29f1490e2278773080a490c0bc865328fa080417587d0a4874f3c3b991a31c121014abf812119320324ae28dd72322490c71355c58ee6468c704843b1ce2205c44895c188b211f28e1d1c31c614f3e20295c106a21dcc22794c7279e0e440b18c991afa383c21d845b0c7e55b40f755c186ee55043b9844f193235f4ae08d3f0562031c21d847d22ae224431a88d50fa2570e38182d0ab83326421d8773234656dc70455bd8b0a56f2adfc5911c0956f6a88909d820e467a73ec5911cf939e673c909cab7745aca9e55b9850e389c61a80c919bd56deab68e70ab6b48b473855b3a45a5442ad8c22d071956be0b1817f03de07ac31f80c71a6d56b62d28585208556ae2c895a98b4a410aad3cd1928a2373aacec64f0c965672ad2c44f19fa031ca2881eb1aea058c3be94f98fa20e4c38194f8ab47161409655a182fa0e32acfc477297210ec621559d887654ec73894511a61566e21d8e70ab330ae42194e83884e10b47415597a4e246e29bbd16b22c646e49bb8206ab2b087c1c95593843a55528f7d0d723de0822ac8c5852061563e4479317a2d6552a311c0c10e064c5a2acc6230ab1563615b84328467112c1198775071d45e6a269178ab170194052430590ce0c12aa8c0f12aa156260828c52ab0f112c219838d046248faac2c2330eea0e4a8cfd19f10751fee3fd885eab07046c7a65581a2da081aabfc23102fa0e4aabecfcd1f9e157c7ea548d83025232abdc2a500d20ab2abcc10508ce0822abbc85d105d55d66378e711b9155ce6298e711ae155c60ba8181004d55be216831aaadb20ac23e556b911e55a68b59204a99f0e441c794cf0865559e216842308624ba2ab2c1a71841558e2168423071d374e5ff819d1ba51d561aa875491e300ac0e4827f11e155861c78391009608f251dca3b147e1a62412c1cf104a225aaafcd1907ae2f42aaec44b0306193410082eb0725556e23e9559911e555e8b59510aaab0d4c013518f8896463c8d683550d31510690284672881554e45b951aaaa3194410055498636552418f554fa0de403c1389020a5d346b49748432aa9b481c5d4554188b65502aa5c45d2a21552603788a0aa8f20ac23f5545848a4062aa1cf25206204947a6554188b23562a9fc355086554f60828208aa7732447388e00aa07540c1ca55398236041c7a655379c7e481aa9ac44b06f64c8aa99c049098154c632890790a9a07faa97c5a520f154b62a685a4aa5719440ff854d206154a675b90192a4f01a4130552588360c02a91c37b086554860c18200aa3f1ef481e551d8196546e2bc941caa33117410455178e461d02a8ac10722e1544e22880f105e554460838208aa1f226423e550d818253e2982c04726094c9e2269326aa17069c103550987c211faa83c69929ee097c1e1550586a24e32a81c42d05e9540622e847ca9fb0bc417a82b3068153e610f82cea9ef1e3c3c98698a9df032c16854d380f204c2a64c539111b223442f548f889a1202994c0cb294547b623191ec85070a0c99447d78f861f5a9c1c4412705) (ReplayFast.packedGroup 6 0xe9c103555f808a011c1c95369885a0ae407980452b614a067608eb504e23aca40dc1212abe06149b49281103549369268c43019234c2aafc3ff103539e673c954ca49b031c926548d8ca21134a464fa3848a3e8aa20d55f1a49206e0c2812110365102aa6c43908f9206e3ee881aaa7720e4a9cc07d039d547e0658e7ca6a71b049a9838ca98f12147a6537788d64ddaa20c33f26d30484a9c46c1871a1b041c84819903204c220ec41d2a79206e40d918f8ee652128abc2b123cd45560b1946c9db70e3c219821f055e0b3220ec83d083938b61c786bd2ac1072e41c807d039504ae9b4812a9037206c62981852a3e310a40dc44f0ee60614090918f2a760cfcaa68441018e0ac4a638edb068a38b43e8870305a2217c42e9155222a186ca20845b103538b615880c70882048431a864f22ae03e47169440aa9b463c0c2953b1a4a116cae98d3eaa77463c0c281211aca33f421d80c7067e3c9407c864f2a9a35f44489516a31f1f740c2953b089e1dcc90687cb0f9a1c0c327918f1a6234fc06484692af7041473e553b8fba54eaaa6c18519fa110440b88d52b4954ee0c28cfd018e113c3b9920d0f961f346ba87030c6a193ca2894f91ae1463e22080c70562463cabb82d0aa3f528464c551788be11f2a73c06d0369531e220882910ae07aca6382ca9db711041c78391043e058c76d81eaa98f058caca5441868a0d4440384611b754f7e005925ca48b11842348dd6a3cf1c8ca20518f88825144a9d4edd820e568a76dd57705953b3664c80c71a7d3a0e76d8ecd04f63b7216dc82f10ba0b3a0dfc1e10c0606fa0c2c2db0806112c8f382db045206140f191910ca61dcc3e8870d0e2257eca3e938d1d062aa45449245136d3a0e1a98427043a0acc19295cb089608a417681e3298e3a0c36b918ea3cf0b6c201844b030a1dcc16d82292bf651f49c683510ca61f4438191a323ce550438193df08fe223c44a91631216539ca2a8e090b22545aa73d3dd1af9531e06e82e92af6009a9efd4c707ae37249ef8dd6a98f305c61293df8b225052922d4cf07ae40aa8f3cd651bce36ec6fa859108c24f0a1c3d3a52079061616d8403030a1dcc8d18c8b0b220e1cafd8c7b02420b6c9c68351294a56a20c2d4e70e221dcc8d182db0242531c9ef840308960acc114832505da4e340c2842706aa491407a960323cd4f7ea6382db064a112c159822905da1dcc1c3840304524e341c9835327bd531e16d84032a3e10ec3b991a3070e0b6c9c683512a8211f4447889122d6205ca639552aa3f539c3818773234657ec16d82291bce190406494f92be6058c2018392a9cf1dcc1c382db08961f4432584030452112c9c683932ac60d4c17a93df808a06228a8c5a920f1428623493c2870f57ec1db8c7b05b61004114877323464e341c98de702c6190406495f3105e22dc1c38e858e06546a1c3d5fb06a236ec16d8e85064a3594230958285b757ec09082db079a42841c391510e061c5417483412b72464420293df08fe223c448916b102e554caa694c7887639c49038c16a7bf048466a8c0b18f6379c041859101923a44a738f2a870f112ca368387299d454616d83cd2bf6112c202877307da125c8d187d10c6a573466a8c0b18f637b46f3808302d2164406495f322a204c2410c82103a54ab631f94c6a143547c16d4ecf9d9e42849ef8ee49d9f3b3c13b827d212d0b6eafd82db2b1a56ac95681210ee6468cad655cd892e1f4431a847f111e22448b588172aa6553421d953b03de39c40b48c16a99f194c8e082e90fa14ab6a6795c1255a3352a67c7730566112c1a88471071e533c1728496a55b302c95695f0ab575634afd83b719aa4ab46dd95cd2bf60edc0908773234656ac6f352ad99aa112c8c88627255a0a1aae6d5fb06ee0edc63d87732346379c2c880c92b9a57ec1db8463289a37d2ae6c80f0262021cae2c6131bbd563616d95fb2bb9551631f843b298f05a40f7474d84e2406a16dc2db0e9a53167279190a55b1c0c3b987d08e9b048416d874d2a8a5314afd94c719aa302c9568dbaa98b0acca62806500d20c62aa2d5fb076e1dcc8d18de702421644a07c5a520611d3616d842708e21d34a0794c7ab8240aaa07d5fb0242335460595c51b751d3616d847108ae109cafd844b076e0ddca638dbb1bda31ec31f877323460e446f38163019207b4414916b040e069c36cc6031be10b760d6940e85b757ec22595450db240ac72783b72b9a1d348d683510ee610ccac68233071e0e4416e94f704620b6c24b83c52382482a16ec44b08660b741c75545abf6115c81595452b06579c1f08cb32ba633b2af3d5e717c5560e6b295d31be95516afd8121076e359408295828e9b1d341db95c08e9b33546b28dbb0e9a5512b01c31900425332afdc3ff2bf53b3e76782711db158060b49194abff13049a4804905d9572e22582312b9557f634586910e5157ee3ee95f9a80a112c248842708961dcc74382e5071d57de175838eabeb11ac1a883c32b76565e3bf81932b2d57ce06481ecab8b020c0cd83d91f92571475c5587ab0e20e2af8c3d91b7516c62d8878d0ed61d52af7d17d1be957b607f9168a4e311ac93890d6abd740a41cf904ea98b112c74094c49dff136c77f55d188d65742a62d4c5014156ee1a883c0ab0f01f40e8552981423a0401f81f8a627)) (q (ReplayFast.packedGroup 6 0x239606384412bba105c083858511ca04b431a881128ba2354ae155ef8e065172a15c46f089250aa9afc46f285521d643a8d3f2bc633f2978c70f0ede1f220c8c64f03221f34385870f25e121d643a80ad26be353415891751b61577606395bca6bf4d7c0638d7d2bb311acade535f820e119c391935eab9b1c8c2b655cb88420f12addc81711aa07ac1b482caa6bf0ac41b2935ea573059c95c4365818e205c1b2861b222956e68b19454ab5b116c2348df4a963509cabb94b0ab5710242474831868e20c4a585245a48a35642328d7c86cb110440b88d50fd607ac1b282caab431174ade559fa2da471aaccc6f5055551de238825106560fbcacc883d127246e486b877f0e3251daaccc3ef065611acb01820701fe064cac4d5991d1921d6629958922ad080e231887522d60eac101824301fe0c62accc42d298554e6a9c882cab1b182c6f652b99e4e3e2c02292b8aabf0d5ca615553a2be3262984c4610e424c22a85c04128f553e61218300a94b106c1af82caa7d311949f4544188d6544298dc6bd26354f261dc8318a7370d5c2195369860e24aa9a9d16b2c054c6e020823ea61745ac8b19377085a47ba96ec43f0c7e05bc0f7524d88b211ea8f7c46b23dd471e231950aa36b205c0f7519b809e4c2a40dc46f091d1e5e23b919b06e51d8643888388e9b1d346c383db1b751d361e883d51b251b9e8e38374852f003c00b80a08343578c6d8418585e60bbc023931a81eb007c00880f4815b02b41f68185089e068440d80ad08e20d440f1889d235a1b9c128829707861dcc1c7822f0f1e1e4ca7b8a3b155209a457946e7830a068432980ad06a219e63b99610845b1d3482241a1815a0fb440d80ad08e20d44116825107861e9422781a10c9e4e6a1dbc44f27350a5e1959160845b04840c2881b089e02b41a88471052e08b41a18f25249a1dcc3279610845b08b409081851036113c056835108e20a5c8b084910342193cb08877d0f8a0edc0f286310ab64c1c919838c876f0d4432796110efa113c23891ad113a47cc1e195bb2b4a003c005960f0f2e06da0d0c44f103602b42388121030a0d4414b81a0845b04840c2881b089e02b41a88471052e1b9c8da94c3045a0edc0d681ab15522a9433c80271c4e5662373c121030a206c22780ad06a211c414b8767030a04841a183b70cf23c9214bc29701e656840f39352852f011c022838c83430614090924d0b4a161479540ad8ee602b48e09621089e061409081a10c9e1f3414b86e708064b747928ecd0cf211acaac959e8dcf0614b1080ad23821d84227881b02423c9cadc902b1d9a11ac33c959f111e45ac8b1820921ae03fc09187191d720a541459563071e109c19146799a4a031c63d4297889e193c3e88703030a588405691c10ec20f34a20829723161174a52959d2c4a031c44882cf102e087c9e481ea852f0614b108761288202b48e08c7b041f57746dd41a1830a588405691c10ec204849268f250686100c79394410342117492e9553102e572a0d0c185015a4704926962118f6379c320870929f24dea056d5ab0cf2117422782970ca61dcc3e880ad0aa2153429181852c42588c201876124ba11fc821903f111e45ac8158761089e165410484990202040c0938eb9052a1b9c8058fc9041e00ec0d093328cf35884af740ad830a588414b8773089e194c3e887032c46100ca55932704d603043b0812101ee02b4189867924ba56b233cc45d1a322a1c5ff8dcf1bae3724aa685912a3e223c4488895125e040c8b5916311aa22cc485871d24f6081c8dc82cf0a6e1d140ca84ad007612ac33c86f0a4bb1174a2083d72a9a573461251679816066c6dd4313ab1a36ea14bc121030a03e432796092c460304b108761089e206c3b984030fa2557c9b4870f0e1615342a880f324ba005400e801f03ce06d4aec82972a7e1a6412a83230e3256348b342978e06109c22b8313071e087c14b9625059e510482190490e724112b12c85711aa45ac448959d1816481c6dd55d9880609ac0909039205640c48168f4d1f8e1aac093805b1d6e028c26b86f52066387480c8255050a576434c5623ac421d840c281212c4a1dccb119484ac4b04840c280f90c9e1d84b10844f0ee61f34b11c7bd2b71588640d961f88de1d9ab0ec1691d291d9e22783ff28c91d86b0e83b71b7606141db8d2506ee577463d46718ece19c43b0561d9036586e23793d4a6a756649a9561988be4f72b0bc4390599585621c82d0ac27002c0c45611889e38b43e855a5a4165692b07c44f00261db4a7ac39100960e3a9a9d4f526a5583600a800b01ed582e71687caac13008400980f2ab434da407981e7086508b611695a0874f0e9c414560788d6081ab02c44f0efa192c3e8544d88d651329efd3df2481580e2358208abf71c7c57955f18e06568aaf3d55908ed5776063958cab9b513444755cb91225672ae0d16d240d56e6ad88343205556c6ae08dbb18160f6466a55aba2fa375a770c2751dc108de38c80ff063906060c08237072556a68bd88f4a7cb4f941d551679bae041c86b846b22cd56961c686c104791dd63c287d88ed70d443ba876b2a0d568e38f8585125d56360838585233e560a1d3d163074e1c6486b43a78f86118c8b5916304120e9c07f958d100d56568b190d6ab1b0abc18f558388c654421d3c4652372) (q (ReplayFast.packedGroup 6 0x1dbc3b487970e1a1a64a7b8259060a0f1a3cbc455290a1dbc5778af308ea02b40908797067e594c0c895908f2f34fca1194850ede2bbc579825108e245d438b8e090df60aec065832301fe117473e431b813e4a6c0568db1086e2bbc579820f02421154a4294230eae1dbc3b492fb2a3a35f418d8e7505661c3470486990b221bcc12a92411022375c23b8797112a087c40a82ed054e0304a69431b88aa508ca428757015a36c421b8aef15e653bc3b4876f0636594c0c8551da5f6508ca4287690ede1d5c0568db1086e2bbc5798475024256b423b889111aa21bca8e8e750e1a382434c85912482547c6eb52418de60fdc12c82ab2482433aa8ed4230e0652143b7875708aa194c5778af31b6234fca1380c101960804704816303220dd4b2983471bad4beea428757015a36c421b92fb29df2044aee8dd6a5f7048405695f1064a34fca1187031b6210dc5778af32caa105ca8e92fb1176382443094eeacab048405695f11b6210dc23b8891116654761928d3f08aa4d4c70794230e062bbc57992fb1c1218f4a8e55f188ea596aa8fc3472a3d4a6e04f820f08be57c4a11431b88e209441fb96532a16559c94d831aabbb0d1c23b889110de547e8aa8374a4a7223c922d1632c31490628485a88b17162c09851a982d646528b3c46308d6375a189c2b1087a1faa04fc20f248a2a945548df52846521435c80ad0ed2459c206809f06261c3419286990de60954152837f23810c4e6fa846b22ce508ca4286b90ed2027c8d48d252482379c0658312a48310345528aa9284602b48e0946d29560dfc0b89660a3531034a428aa51552508c35c812104a211c48ba91a90e1a0acc19294f71d1a51e40369241238146a66f38d250e2e547c37d82bb235145d6aee830583ae51b204fc40d08d62a945548d65020a45d4a9e8305056220ec1218d25102a1c3404f86990de659528b3c45526a602b4a369659002e055c0ac92532cc6459c7ed566387ee530a929d1c10242359492981051e9a596e9d2833ea48b491410747fb8ff60b42922c45526be596c8e080c1248a56f2b30c45501be0644013965f8de6025412d82a8acbb003400e818cacb711549d95659a8da52ac0c656578bfe16a2b2ac2ab05ca0aa297dd4852bba470497d946caca70fdc379825905560a940208240ac4703fcb11559788e2094423594c32b2e0f0ab28c46d07de1242b27c8d50fd60d9c166564d8876545273ac4531ce9564609085a52b2156d6ada9510a9bf114ca6f564b879e38fab24d16d2499591e96e958cac8b114c21946e7887e1b9c96e5641820a38c2ab9c01f00320452a8bc01d002e046204fc079013e545c0975519a45a4e7a1d7c3d3075d083e107957322fa33b4b228df5015a36c464c9641105245aca8c8dd710220f3cb2355199bea0c941598e8d01fe5462b20c453015a36c421f92dd1ce2383cb208e08ac8f02b46d8843f255159168be9573041e33b4192844508de21d2b21d16b288106162298715030a468aaacc46b2ab1590638a8496ac7f058c1b8563d88d654dab1dc359078558e6192825108e257421b9c34706e556a622f95a8ac6f169c83c5297a52e0a8ab1ac68d0d261ca2b18d16b22c647baab9d57319da578c6595573aae658c46be8df5193202b46d8843f2c67119caad5631ac5a083aa04c46d281155ce10780ad2ae6318c62984672a7a45ac447962d18f656ce21b847caae7083c05695731a9a119ca9e916b111e56cc6c9962f887611f2ad9c4672a7a20dc40b80ad08a61f7473a8da31ce2104c8ba5573841e58bc23595b3087e114cab992dd0e2a125c6ba562f887e119cb1693a7087e54f441b88171ce24b746f396251bd958b6198962b88125012adbc43b2b6d58963b891a28f2f0d1c1e78796ab8310dc8af55ab82d63242ad3c18b1f1551461ee92a9273d50ae10b821905494f7e1219292a72b0fcc24753538c964e5292ec5130af215b243ac7dd2b551b9e0b786e686cb0d5c1e2420f841e0d9443a48e5a6a6223a43acd3f015a34946868c43087e457a1b2c7dd041e21d4a158ca6841f239410780ad18c610f4aa98c7a841f23941078cd50882457c676420f91ca0d94107844108ba11f4448881728a2223c8b5925d27be471c30586031c154f7e30595a6a57316142b4481188b2117c6eb436590ea2394408847104a2031c22083f727be4ae422e847d111e224440b836528a20abcae095bb8c16383a9efc0ad2c4a36c295cd2b92c4a589a95cc121015a589495c481191ca031c22080ad1b2658ac1fa93df020e56f42c28417025a56ec40853df82423c9c08393df1e9d58ae0568d931816059c0f5882f102a3b72b10c19d039d57068b591632c06435c07f9620ab3b0fdc1e155178b2a377a92ed517018e11040568dd71b6237d4612845924ba58b2a8bc0c7088202b4b15845f2a2e361c5f895c12b39545e06384412a2e223c448916b102e51440f5816717fe30748e385f7184158ae6c98dbb1816481c0b3962b106d58b60b394b9105607aab15c81703d54bc632792f0ac5305bc78c550b854a542c15556279bea0f74612562588be45c423e80ff111e45ac8b182072372435cb11c1930efe1c648d856218e320c8ab07c60b031d57761fb95dd29854ae695c8c24abbb51e42108793032123963ee88e4ab8745f46d848e590ea1124472935f1869) (ReplayFast.packedGroup 6 0x53cab64c2e3260d5b1e09b8314a46f1b5491b55d587325752b62d00b203609bc75c556daada4532b49d69328190f9633083e523715b0e2219691091d5b060b78f9c96fb164c2cb8b7cac27005cb09545bad22516ab5fd49503d91f2e22487caad7b066c23182d2ad771f6ca4256b78fbe1f32b5ad39f245a49ea472c8e508fd4f1e1a883eb278d5a563ee945ca2bb1dccb4a4e2f8b021c7c8a78b1b8e82242c4764b0f8c765adc58c8b2308be2c3c38193ee961f5aec1e6863b163618dc58e877123462c44b5b8b1908722c8c22f9605092e2c54210841f07b60f3c1ee8b0f162e2bd47178b1f22ba5ad2b5dc63b163618dc58e877123462c44b5b8b190872469c59156b9abe2225ab5bc63b0c6e0c1458e56b5a8aa4d94a068b13162e1dfc128959c860b1f7418256b38db61332b58c3e50cc51de638787790fa14eee08793ba91171f0c158888b28a9479e08791e6ad5f10fc0f7420b88d6082ab56c4691d1d228611c823b001619f445056ab913211faa67c453299d57ce32095f2a4cf078c933530988a64c22ad6c4632b594bee1fa92faa8cf1134a334e23806e388aa56c43f29595aa6016900ea6c309dc9b051cd88d647329dac461276919d602d8674a7a7112c9e956a388765a8a9f0d3e10cbd5a762f7969cad4f11040f853cf880a4f3ab52c015001603eab51d2a903e15a8631d8639185d589e0829626ad3f117493d569d80ea134ab4dc015001603ca78bcf170cc1426e2a8909a99bb18e431b8cdc9dc73b8c25d56998cfa134ab4bc44103dd5a5622787d0ad274e0449c53e1a7c2239ab48c427083e0e3ab47c45f24055a363318fc508fd5a2e00e800f01ed5a260ad8188acf3085cb3c56878ca61f42a90c45f0fad48ee221923a8b5f1134a9041618b5e058258dc63b0c722c6ab42c08503a15a0e75b903304ee4062a70c44129c15a0699e82e30aad59fe175947cacfb55c4240567b887607c2b3cc21b05dd59de31c86371bc559d631c86371ad959ce31c8637170159c632991c1016a535ab37c6b5097d59b68b6954cacd731f46f480c916f559a631d86390c6e321a771c04f1dc52b2e31c863715951db6227876d0fa1564e226959307220e3c10b9570aa67064c1695523842e086415450bb842e42eaa81c7fd04090396072802682c30d4c0b050d1968e471c5a8422d845a402a85dc2190545429635d84b8a1371aeca994f2b9e9e410c0928f269d273a4c84d90a51e5542d60d382d2a14b048c75f509b824a049c748509980d601040524f17906a081a749cf531e2e04a474942d385a6081a772c45d22dd3b4e1c095229da334445b2949b18cd3a0e7698ee51da209c413e8e829dcb3b4c13f82751d053b46768827721313b4e7698ee504da09e47414ee5a17609bc7774ed3a14a426c1398ed29dc7112c024804d2a053b6677190b3216a09fc76c4ee3a1a23b9413a8ee2a1a309dc13990d0accf1a242d9566584da4022aaac44d03c646b4aaa8432acc303a473b565588ba594e33088350411589e233948aac1f1174a4555f19182198a8f7d16322d60acc194847123dd57be96e922d238d577600b800b031d56b60d3820aaa4b4dec415954c90b3509c42c945485b7033c38482db26f550468b5916310c6081c3ec830103265042a58c0cf0e1252c2a0bd485282e508a3cbc465087a1f0c3cb53e5a40e20ec4338721048a54949f254598e4251627cec2211f391d8631395ef050d072e1a381670ec24f9413781ca8ec30d1c21f8167240e1d841b853e588d6066c9f29206aaf71c841a384650f860c4c1588933106e21943ec820707520c02ab2c7231ed1557e1a38312aaa310dca8a526b835a09741e341f9a4d64de40fc485b90b60dc2a96c17b0401374ea968dd292570fdc128892b1d1901b603681b6aa7b545ca73552d8336559265fc7b305511d363a68cc9197e0f3c66a53e9801a002c08b53b7803e045a984c7110ede1f2a923d37f28761f223bacf25044249ac80443ad88ca1e143ba924707593dbe2358591020e3dba97dc1ab2abd45ee8bd93649edf1c7c9d54ecd85624c2273fd60f03c1080e0d393e8813f02b404f917d1b6233b41018df5086e11741ed95e6901f041494d8e7e841f1144aa84203a2fa027c10784471d9a39d47048203272247049b58d7d0182459cabd42039cea38242c894850ca6111c0f18ced015a36c4612808307be3dbc159832708de10ccac88345018204c44078203276e375a101c19b04053dbe0568db119da30941ef8083024235f4233810525f60fcc7b752fb815a36c41ef8dd72a7a0d1c0cd824527c9083e8be80ad1b62326421f820f1cea38242c88e71019220bc40a81070259083e8be80ad1b62083c69f4ecd9d9a02b48be8db1013e33b469f82210242111c2c29423272a4704a96900e9d9b45f404f8ced1a7e02b46d882211d9a4beaad5c19b1fb55646100934f05d9547e2328774aa3b041495054ef88d254f2373c7570dcd534e0b395aaa61711c498554698442405a9dcd4690921083e04f820f015a08842249017272b4dfca1d87caa5f73ccc9359016a53703048e041cb88ca066c0e58206a4830884804517588da4e5273ec44927711e5e39082b127690c6e1a386e6860b11249a9409f84d6027a12cc43706e9027e04f8475041e02b494d8db115e62bbc18d83cd2c4e0f3c6eb94852846))))) (q (q (q (ReplayFast.packedGroup 6 0x25e625284a112f15d8e22e954caec31a44341975f8c9e1c5a2e8d4850ba251b258dcb1b0cc5449620b840f05a116562ca9124aebb11ac9f0575ba23644a426d9138aeb31a443418455279a1c5c3e887af0f9d52c622094b0aeaf1294250865101e215529c1c70927055d563ee93b2ac13129425096090c9e15524bcc65112f15d4e223848c92df16344b75649879e10dcb2491c6aea35a7c8b694b6ae9f0fdca3c574d8b0257eaba5d6ff09461284829906109b641ba41ac83526e95d2631d96bcae8f239c33157458c765d0e21d96d2ae83525496e57378b4241e2b97c4a12e5e417ab98c63b0c6e27b2b94c5970b2625a25bec58d16f9449625184a1224a3c1426d8ef789c63bdab7ac1070c6e583a892c4a30942443c77f9124a5db4bb432e4821a55a05a441049f3804a004c25084a70c961dc44f956cd916e23b2afdc7fd2d3d54760ce82d294d729ac512937b1399507611089c5295a262a9dac16b2d99416e32e91d529593e8e0f1865123313e7e0b381ce9cf718ec31c89e695e7508c22a953094175cdc50086030cad28065548a00940b119ca8e4a01804a0c14b2c49fd93fa28145008a0b2af62872554c77315131f74a424a3b8e2e45724f9d20d030e1752419d2dd106617024bcc0e90aa90fee1fd8aa92bfa57ec3ee908e8d2b195cb9b43fb87f627cc4bc86910d161a0c34a843708725bd49e68a3a94ef15dca0e4a558e2e5a524bcc3fb13e6115432989790d221a0c9e691c101d21c5ca1187af0fa1286607485ae92f325e404f87dd14322aa251fd24510510fee1fd8aa9087628668af8af2936f0094009905a8b7748b496e43fb83d216ec34580250036004c1fd89b714aa39ec51f840b08120fcc0c38a1904ca3e8c5444a3f9cf6122c24389b714aa0fec53b843f03d216ec348868b0d0628fa73dc7dd0d061a2c3489405089226dc52a83fb14ee10fc0f485bb147f0094009809f0e5a25e43918337066a286411f8a3f04420ac473d8f9f276a061c9b58a88a0b7063c3058186936f2bcc3ee905b07f629dc05583cd081610241f989b71432072c544505b865e027c4bc43fba0b62864b9487dd07f55ca61ae96f4a0b7416c1ff826b08860d74348868b00365bd43ee945326d629541328a8915e61cac12287212049416e1ff830504d6110c1ae81e90d16009400d8013136e0624b7a945304ca0ffc22185bb1f163e1c1ec827515123e4c9d987ad2e6116ee2dd89b702c6416c53b81672e85416e82d915513e5416e2dd816315be5ca21fdc33707f602aa7ebc65101d208027e5c77315d3113c1c84adf8942129c3be8abf8c9617522ddd7450c06184c3058ae9157e2b7c82d81d91f965bfcba385bb2e823f5aba3c4a120a6050c8164fcb894612843d987a91fae16ec7e590510bbe417282dc613157e180c57484a30942416c2619050a0b7184c55f860b15be16ec82d97418f5e5cba83fc4dd1d81416e25184a11d8e5d048344fd7894612847eb905b20d2136c2ef907f0f524242ba2c60b15be058cb7a816f2e8751b44f9574189ba416ab9fceb9207e1374820573d8f520aa2b9dc7dd013d5ce625284a10e2a03ac8e5573783c6194c8cc5735905607bab99d11b0a623ceab98c35107ce0e42b97c4a320da461426d9082ae5b100c1148392ae574754331572995be05a44db572791d222cc9f3572581fe0812b91c46927c15c867369198ae3f165c330571dabbe5b12b8dc8c1229d5c662c78660ae2f493423d845f151d5afe0b496beae2b043c7bd57138e3e041c7ac51c9864e4722487c8b9121d5c460828a58ae1f11acad1570d8036004c0519387014d0a6e14d86f6ae170ff491d5709820e254ab83ca7b13f205bcb5757058c9e1f32b81c4631e2d154e3228552ade7128cb8196f31cae136472d56f3adf65bcc72d57038942417c72996faa30b128c8c287b920d94616b8184d70d161a0c26e87b91d961ea43d987bf212a424c37b904f04d60a6c1489017205257ac01d928b230a4cc2b81c4a10f72417ab80d6f30f725bfe25184a12dfe414426f9054adff13642729062ade7128c250905f09b241b277fc4e91dfd084e10982150fd5396eb798e5b2df641e2b7ec5b9110d5bee335866723315be62218492adef117c23d56f592f202b453b496f8b2e25bab79c66d1cda19943349198a5630ecc95854cb8cfa532a65dc16b02ce30c2614ccbb185205a45d841db80d2076ab78c053024e13ac046521f8d4e487ab77c5611eb948960a89224a1c3438413d90cead6f191cb5b509989f2050c84c521f806a487a3a8c903242e1d42015c059005607240474297852e0632b76c7b709215bae090860d0a46169299ac04b266956560a180a8922f1d0caca8908800f244c48b87e51016001c06a56e980ee52fab73c055038e4d12970c02f25c100e626d80388717013c1c556e5805204a404656e38e3e35aa90fc531243d5b86305933ca68b13a49a25283a5065b6ab6fc5cf26795b762f7936cad6f1124b5b428580d2010414280a49047208c31956db8d42136c93256d989160ceab6bd28104fa09dc80353c9885a4f22a9cc1692a724ab2b6ac7210fad5b4e22e9202a2af043c8ab56d1820e160cb2a5419889e191ca0c56cfa3aa23dab66c19b240e0f4ca9d55db8242168a426c84d25153b5eaed827304da3b5ab65ca09141a0f3c50154f3805a) (ReplayFast.packedGroup 6 0x192c3b885d50cbe058c4d3d2d911d125e632c8021003607a44b189f30c121dc43dc8a932e96526c2d491a314590c7e1598329063d1a0e21b83dd08f5169e1f69376894b05a4b4b44a38f2a5d3a00dc01b094600948e096590ca64f3407486828947006c32691c101d25d6200dc4a3094a0fec00d802113ba27e4b97845f0f725bfc2cdc9790cc5128e25283fb0036128c25084a70c76166c2fb972f0cbe1ebc3dc88e711d252f48b188170b4e45340b18abe8b4f07a40108025002612842538aa31562192c2ea8163030e4d940f7945514fe110452591911459166e0f4801b0042128c0128013094206242cd89a1153a05a47c68f8f09b646147c9459b894a006c1fd972f0f725bfc33188e711d2458c40b914d2c3226f40b48ae4894b5bcc00dc025003612941fd860d0bf6269c55e81b7033a391cb7d8fda894b00842528a9300422ac42d3859b1532272631c94e88b4f17fc01089a12bfa128c012801b036e2a8c0ce957c894b129456286592bfa160438f94e920e618ec2d0946f13c5129630485a70bfe197c473916b22c61294348969f15d925e69fd88e68d23160438f95208b4f2b2c2d397308d071a443418a3a8b4f166c4bc455b88765bda2a9c0210e3e2ac2252c021134258644de41bf8abe41da010c1bf00420cd42ab84a48a7703fc98944a5837e00849e6853b140212942a983fb0cc2239c8b585a7240a156a2d3ca01094a154c1fd866111d2205c473916b037e008419a91cd137a481ca568a8f22c229ea2add1632802296229dca01094a154c1fd866111ce458c0df89f928aa47344e444a5804206fc2a983fb0c6a18ec31c93412e72279a010c5a7037e154c1fd95fd0036129425080210b02045c29d89532e121c8c7b985a5139a194407887150ab527362a985a707f62c3ca74897e938b1f7473a45a7837e271419387dd0b4d27162a983fb138a27344e48a5913db18eca7449cd938a27324eac63b132927362a983fb08ce0414104916b11ce165c33095d30c7627e2097c083025d2716afe81bf0042006c08b855307f6160425191590b4a3d4c839856720c12706381877a936311b452a499588d25b524c5d027211a0bfc7ae498581ce0bb2345c19b2e05169e0df844522ea57f4345846f05664d7caa44555a92219720dfc55307f6169c0df83052e6106fe2d3898b0aa60fec0df8995130a112434180250026155447388e922c6205c4d88241030e27344fc945514160c143ee935f13da27040b5941d1f4126c63ee8fa32ec20eda4c5c55307f606fc2d38995130a18ec2aa88e9102e52b44c58959129e11040f792ad02c62b7c4b9498b8aa60fec0df85a7132a261431d855511d2205c4739163222a290ca568a250c7629ac51c93dd15be103c0b181ee8aab154c1fd85550ae219824c2c98b130a526c4a14995860a154c1fd85a72e6215542b889c5132a27544f6864f0fba416c1db8a70932b154c1fd85a72e6215542b881bf0cba23a440b89851362193c3ee83b7132927562a983fb0b4e5cc42aa85710cba23a440b88e722c629ac4fc9455286627244ea90e3865e39f2535d2ad081e11049ee8a429467110495649c58aa60fec2d386910d061c5cb9881bf0aaa15c432e88e9102e28cc7d18013004203ec34886830e2e57f41208a6b1362271438f8ab29f471f747434a5587ce4cba4d8d4ad25ba26c22d3c6910d06194c2d38a549daf0cacba945a7a85a15542a98fa30b4e17fc32b4cbf88d649ea56ad5c904de09f48644ab39e5a404c164908494434ee40554a0b92a6288488a89c8911711a44454875889221d20dfc613037e15542a985a6883b1f0c235841c837f06fc9c4840701320cdc3418013141646cc12087b90559282e0df93890f7206fc2038099066e1a2c341801b00260ab41558241268e47a24dbc7dd271106fe3ee81bf08da4f520dfc5550aae050c0a08a0b0816009400d91c1136e06fa505c40b00261a0c11e877328b5165676b904e8aaf1f749e045558aa60fec2c085950aaa58242a98a0a8aab16542aa95fd0946418483985671ea604cc8184555894a12842aa97610aad28be22392e28b2b154c1fd85952ece28bca719070945f1654559974b145d2ace38187dd15a928be51787091565165634886830946004c2508a010e2e32fc2878595201e08f414a90e3249e57f487245958d221a0c38b8a010fba004c2508021284644ec07d97330b2a3cea65fc7b90d221a0c38b8ad58f661f2a519c9f915aa4dec5214a018aa616041fd49fd88d21c9c08493a28b2b0b2451945538fc2191cb5b87b714025adc22494470aa61a2c00d801301561244237846d23d232fc99f86110c1a5c343d985951d060cd41db89fc8b2b1ecc2ca4cbf8d221a0c19883372c121c5a500d6b7089219948cc842b2dd9252e07585548aa7111c240894b0aa65c449b896b70f6e02ac174833d294e006cb5b87b7286211b434591e9197e0774500571188de50c4508c7b72d6d154e4a59371002600842a9894b0042006c08c972112fe2964b88872314215c8600d802102321c7c5089709821e5c22508d5fd1ef5154e9c880f70aa61994b90494b8d0650b49ed86910e2e511a2cac01b002618349738e831296165450849698c1a25a2bb4c3f102395d9e2ba857b15655d963298771031a080273dce7b13ba2a6454e89a101925afab83d70715c9)) (q (ReplayFast.packedGroup 6 0x45ce1f583f1144628ac22e84372bcd45960908eb7a0560a8610c9019042e402410c921d04de0a8475b493184d604840088019042e0864aef80a50182007c498826b0242004400c82170432577c052801f04da09ec811850b2042049408b8f4aa277086410b9665203124c680382752022142c807811712613cae2388322845b09ac06081210432004400c8217003e08b4b6280a50a16045c79550e593f6031c4df50b79302031c4c343af868e0eba84ec5772795025e04b822b0545407636d92a49fd3094480e4fa9819603246224f819f523ab47f481c91f013ea684e8e9f038e3ea284ec1c503863bb284cc0ad16fd38fe71f8206a0d31c54a89505b8a6a18742df4fdd9f8a1db27e4d5110b0642727aac77d2aba58127a8c6390b1e5b4a76dc1710b653b5e2048ed69d6b575c007891e95974654565927a9d2316ac32e8e7ba55617024a9d29b0ef50c7e159831f06520c648d5895305d9396e3818496997710ecb9a855a9853041c4724befab72223a5f3c7032d292d2e22e8aedaa76081a572d3bb24092b7e22f8e8e906718fc0b788329597232441c4ac587420e7485b4abf9fc60e7c7ee4abd813e25d2525c36914952ade350805704ee4d6c9a2478b805e139c02b878a802702d402280129563298c0b389de9547113c3b9960a8a871a1c1f683510d1219f42a14a9daa8e445254cc45329be4c243e7870d06152a4e03891f0901b41dc7ae81271d911db631b865e8ed719142ce866e8ec71124a7246e38dc60c3c95882628eab012484d84c10df31afc3e84013802645ca352c0132cf91a7600995928d33004c3b646778026555233ac0132ae1064600981908c63004c3b5462d80264ba22a2c0132acd150e00995068a3f004ca7b40d98026036228ec013247d0c2e0098698804f004c01342798d9a015c3518279005a0c2c953851d011e0f4c97f93588a3b1a8c943430b8d9a1a8c13c922a82c3015c9b08a42800f47e428f853d0a8a148c98382bf267a466c2e7800706164abc0b0920100d201ac032901f20c23ca47c78fcd1ea200c4057812501aa202433a82fb23cd0c2e00391f90a7a150c37c96e10616004c99e85cd23f2147428f853d0a8a18b48cd86c3042e06f4b6e875502c21a6490084cb00e2051c7498af7164e2cac0ce8fcf1d4e13ac7e8430ba0c2419439d9062800f47e428f853d0a861514291933d0b6a4c1c15f919b06ba17342e78007255e0584900805100d201ac032901f20c23ca483290691f1e3f347a882110d4a00c40a880af024a0354404880d0fc6246433b8762800f004c99e85cf0b9a47e428e851f0a7a150c2a286310c5a148c2da9307057e466c1ae804f0d86085c37c830b037a4c34b6e875502c21a6490086c50dc201c47498a931d823a447618e951d8e3b2475a8ec50d3a00c43a3800695272a4c13b907d1eaa158c8374a93a04a40842b18f4a861741847948ebd20c609fc094827709d640bc820901f050654d4037830b1ea2051c5a546f980264cf42e691f90a3a14f42a185450c5a148c2da9307057e466c1ae86c3042e2a4c3d490611e52419475e906920d61d5401481290d4a1d1c34c86c50dae1b74833901f000f1be410880070ec52a4e00991f90a3a466c36182170db61a642d884cc951f04e4ac5407583ae17bc03a925885030a049864a7f852a426253dc605031529c602184ba94d70f3c9264a59864a0ca40524a5587ae58f2525c1c517ce069c5f749f9809a27e2521c05729e528ee051803f040128e609e9288945b041c5984a258e461c7c6bd4a1d8e465b8a4fcc5cf0319278e034828b253926f61ee975092ff05a40f64973885a108c1c640e584420b3a06dc01301b60392493c01301c2249a4b4cfc91d72070c7c54959997630a24a9c0130d7a533234ac00f24e90fee3848c42804351548b2920480370fac98c40138026184c4ac88e712a6006c1fd80130042278c3058ab70c6e1984bb3946f2e5100864ac888f00421a544b1c45f2c5d25763b9947c92b30084922869492a75c04010801b07f625bc34a494f886e4ffa4a3ce750f5e468a34ac01b07f6004c301860b15ca18dc32f88e911e6205c44c86952e62008400989f92e0e10ec8a68405089e1dcc0b1839107260d44547971708b20f5450e82292a9a290a2b2d41f28d900860108ab1002611ac30883fb0c162a7431b8603154616ac3e192ef291615949f0494386a24dda2cdc8c91169154e2cb86612c86239a00dc6110027004c1fd8e5b0b0a004c1fd96f3003625a2250c5972d19004e00980211562006c4b185970cc6239c8b184a10aa623d2250c02108d62ac2009c013003612844bf89bd13f2078c32984550b2e198c47488f311aa22648a3847f151e0f341ee83e114f628743b9915d06a21c0c9c68a430872553422b8eda8943166c00d8013128e250c0f1845f0942198c47388f322c62264a2a914708fe55344a9895d07ba253c8c8895889431284b94894f0c1210e44b98a0b8c6e4822500d54d13e7225c4d0c8c113cd25be92297468b37117c01244a18ae25d5c4b740258b2e166a009c021003607a40128013094206244f989a1153a258c0b4949b1f3628b43d791a312de39ea4f9c43b0942006c4ee897f137a2b94956881711d2279e2cb866292f3117c90444a1894225e24eec45f139b10ec253c63b2411128631d84a1094e) (ReplayFast.packedGroup 6 0x20cc7c2836b104120160ce8b4a8dab2ae42d589a314c6006434684d30022008c0c6965913be10fc0b58219042e20cc7c28f871f1e0dac521805704de1b544029538909b181434280110c1a12fc0118611031a1f6c00c82170146596407a884d13462ac44b289df1f1a3c6474a8f850192031c041890c909b184401186052cb21834008801901461ddc34685fb09a61a1425f818d042e21344c8898102de2392426c217109a05ac472c8e51f1e13747c648e59d3a3a6c74b84db1d421efc3d98e9906d63a8a426c95513960214b0e47778c0a17ec308860d156a2b5c53689ad00321a342698011004606340ce81b72cb227a40b384c31efd072e1ef81ca8c5b270c06589e481eb004400f80f31cea03d21afc33f04324c4c4a8433993ea2514ae989c6854324e49ee422d887e51420fac1f507a60f3c4ce41f593220f5c52f412b8022008c10e8217071e0e343bb8188800308b40fa835f00f2000410c821d0782064c083812b040907d60fa835f00f20ce43ab822d0002085c238969114f20a84522812b29dd10760f18455235907d60908019003e045c11683390c5a10740c9821b043211c40fa8319065608b410e959714822ab433bc45d2b025d8a20ec21702421072316c22d043208740908339042e496c20ed573020e3d3c1b58f4886bf08b40fa8121042e086415182a9043a107419f847106bd107610c821d08da0d7e3d483c2867308b40fa81210432085c1af846d08e218b40fa822d06720d7c23684710242086420e83c70f3a19da20ec8e50242004400c80a303820e6400081f5045a0d7c238841f04d61a3410e821703aa06bc1c684d3083a26a47938f191e523c841b4884c9353004400f80f325ea03da20ec1212ae6086410b901b200e3d2c20e8f8691cb04841af846d08e208b40fa86f50cef0cfca15462d867e0a8a20ec36905410d7e19c8219045a08743cf83c2867340e40908011003e000479780f307e2399c22a841d23590a860828a44845b0fdc0fac121000207d411689fb07e645d4150422d93f6004400f835f01e608b44d4902a845b004400f80f301ee27ec10c8019042e577c1f88e8114564be41ed8a2283eb000410d821d11ca07d4713822d141a11b42248432845b000411681f51e4e389c47281210d1a1a1434b821d08ea3c9419c84710c5a470422782171e4200440118a0306d60da47978f571e3107d6472822d02421a3434282190022086c00c8697043a085c00f80f303c638cc805902b07e20ce4238862d078619dc0fa8a031f160dbc825879b209d38ce0908011003e03cc0f188e50d1a1a1410d80190d2e087410b8e33201239dc238862d0cee07d450183691f1139de4ff81212ae645fa719c011003e03cc4d4c34307e3078c1f848e5845a00040908011003e0d7c07981e306c20fc41a14361a27640aa1afc219042e3c84791826d1e4d08b6000822d02420fcc1a18f24845b0484008801f01e608b40fa844d06be280c10b87b70f7a49b21afc12107e60d0c150422d8242004400f80f307e6078c34686850d2e087411682a106be0ce2116c1e3045a1a343428697043a27fc1afc4710c5908b61f9812105f20f3419c82a1141a116ca5c888f22d653bc50d4001818208b400091c121c900061b081212ae600041af83f71e9e0414063929b138d1f1e0918eca86c311c409086930d1a086410d8019003e045ca7f42499dca11fa000c22d13f60fdc0004247820a2392000c35f0242000450f95732bc1000610b835f201600cc10c901b1ca208b44fd868d0d0a1a5c10e839905f211c4a61862d0786000442791f5044a486c82386ad0f8e412a000d28b0492091c82086cd000217c482284ff1d710d7e116835f13f60d841e6821d2b2e29021b0c35f143e041409095731c620d84515846d089246b21b0c12108ea0d82285c2c920110d7e1af83cd0a16041c0638121003226a48e191ac9353113c22a8449139642dc1ee89d88a17032c11680c1024208640088019042e107c23684712ae626a419f82a32856550c28580a2935303048728e7714250d8619f8f4c86bf031c1e68219043a4a6c1af836124b627d4a5089c686c308b48728219043a048410b8361071a0e3c0ea90bb055226a43ce83c2935311b420ec471067d0d860638219083e57d44fa435fa536031c1e68219043a048410b89cb135210740c981d51c660f0c3bf835f13ea086410d87c308d6081c41b883d12721f6438c8313138e3adc191435f86c20d7c7c24e33883a064c21e812108ae11c410389f52ae6271c41b87c3020a0ac43f583611e7d107621e83cd0242086410e821724b655cc4e389f5020a0ac47a4835f083926a694d83cd0022008c73f822d2536439406389cb1d6610f40088023032626a416482c106be0da47198ec71d2a3d5e3b8818e9c6704840918205106e3adc7198e311eb63d5c3f584570f8e46b275bc019276d26a60908019042e007c4d44eb3842e0f3410e81210032007c1b5836d1d663e140918f49022a075ca6149a99d66048c08b8f489263107c1e0422d926208b21f8c46d088e46b2116c1211d6e4594116826b024226a41f883429353032c135812100220064050917308da121c4d480831c2a46b24d4c0c1216e47444d45173824245d28b2c26b0242004400c9165045a45cc0508987010638548ba846d090e46b28bac26b0685))) (q (q (ReplayFast.packedGroup 6 0x119c42640f581ea11b424981212ae60414a638f5e8927086452b89c7148e18ec2cb970307ca066c1d483a1131e102c80d40f58fba11248d681212ae6004400c80f50ec2124c2488e2b1c2a0a74b208e12957310ecab64a83a84603d253ec63914cf10dc9044407a2ba101a36ac43f1ce118b636a862c94bb16cc9be4697a8321a5a468c21904363caa239c5972da90ce638a82f4814326b42428457014211c41a0847311a20ce44ba8a51109b574c5774339909a0ce44a88a098b2e5d12468c3f70432004401194cf28da1dcc3b8879b0f5a06341e381d52a4521361fb821911a225ec4268721127249c4460819327ae0f1c4b5879b23452346b19843b067247042cb80c1142511ce524895f2ba62ab2050c48508e612144d68a67083e0c94050894912be25ec4ad887fa2b64b92050c8d10022006453e8a0910fe165c050974513a245641bb8a8314ba2a1621b8f5094fb087410b958f079a0f54a2196ca94cf115c5528975015a29cc527c4372ab5285638a8a94942755e4082919e935b121420f821b042e0ccc4d682f501ce04f407587db10fe28344df8a1513be284a501d08520e61cec83e49ad935a0ca4349868d2472121422b93cd0fb6293c50191811491293e8c089c6940710ec23e888f22d6481438a8a02949b26fc50a8a458b025d12514c219042e4094809827120f9288e21d864103dd280e52889c7149a277e2c69744935b0ca400c801f023d266638189d913ea505438a857713c921fe10c821712521eecb8e47a787aa11ea3aed6cf25b91cce40b88e90ed91b5606380c9146119c63919048873b0fa47f442a787ae54da0c7d4d908fd04aeaf59094800309ac34280110032085c09581c1081a1ddca1590bb0dea00041ae93cf097e063c94c8392831f086410b87ad0f3a42e485190db21ee43741cf86af007621fa000c12b081a50ac3d4812b081a1ddca1590bb04320a9c0ea83c7031e00044ad42a782561034a1590bb04d61a740e081d9073904ae81e812b0ce20a9a34ec7bd13590a9e15390388ce31eb43d8942a854f0a9c0118011030e3e2439985b5042e4024135836f1c46211c48c867082570a9c201844f02550a9e0088019003e0a9c201942b0f661a72153ca0313be16d44cc86d504d608640088019042e40f481c90090f4e1eec356903b054e40cc3a380a30eba135c48a949e9407277c32689991405142e2858f2494071a4c34284550fa227a6b30871693bf008cb2c49ad8f7250aa4ccc7b70f6650aa4c8c43b2552551211bd603046e435a4c3c44d043a085c0c18394921b10dc21c8a228e671ccc50189ac8e6724344ef8a6c83f7194c0fd439da1b6086410b8fe52172428c7d3805f073a0da401b929f07c643dc3ce90f483eb07d439949818432087410b8a2b130e26041ee959d2d22288a4c0ca2b130e0f5c514473394ba29f41ee8998880f00440119764822b2ae408a841f043a085c1ff9442831f063c2038abf1fbd101e1d48ac52165063e86c8ac51fc5045655c846f08da086400c8217003e063c53c8a411516295c4c08991143638642038733022a25ec0828f611eca3d9c1ce8f4506d207547a049918432085c1228221212d260655c846d151626e40cd8023003206d47e344a59eca3dac1d48f44831f063c55c846f094a287c2ab846d08de291c522898f0336260441b9606930311b42378a4707a60d1c21e886f06ea058c0b3946d138d1cce04c8e18894b1ccc40b8ab908da27a43ee93c10d2e205c01187dd060a59642528a7313de4b7456d44a5902e1f0c55c84571c661294aaf8a6c894b18dc4c08991094a272a4f4c02314ba1f7418293c1150a4b74b2c89d08e672ae422b8837041211bc349868d04321ccc29d48318e4e043ca2241f3836a56ac4c7418f8eae1f74a428011003e2ae420f87cd0c9e03ec31a8023060a063c237846d08ae38cc4188a791516295c56889f515c210f41a382b103e6033c0b788291c4a201a418c0230022063c4188a5d14ce272c06796a7105245ac9e09207132120c621e87c31c8a27a45278a85158e0ac44184e45887a1f0c10b8e45148e2a0c4e882b103e6033c0b7882927163c6a722c981138e29340b780cf1e3926061a3843d0f860ac41898807106e20a496e93c1240e2602719cab908da288c5148a3513864b74414916b240e4f044c34ab9843608742248ab89c33086410b8e1895af086c10e84451573393c2194ab58e2a114cb3c48338b5620ca501ca0313212ac6b8e821704321efc4944a639f161ef47cd4a0382de26024efc16713d126ce38f8a789353006401181b6934718342d1499d8c1a1bda4b2c43708be494c9ff4929adae4a04811826f2021000610c8217000240f4815901920121eb43d19039298240ea472c219043a24a2468d17d1559213610c821d237251543bf895108e256723bbc09921751b5610c80110032085c94b942a875f1e141d746978d1a006401186970c2218142fd860d0b66134c3bb884d0daa23944d989910022008c0c686472cb226040b784c31c8a23442be8fb491cb184430285fb0c1a1ddc42686d50d0a004425f8697004616cc0c686472cb22394486c16902d6272a472c0190d1a134c47248d18d26007c46848e58d26007c7c68f8f1c8613647c888d18cca234236ac1210022008c0c6821714c6268c55c816b0b56596436a89df087e) (ReplayFast.packedGroup 6 0x494c34142c388b618642b6886b1186104ca87420daad2239a0a9c4530e2a4ef2000c21b043a114c7278001086503ee228898481a70e1c1bb890c80231a4c3468001247200041f88217211e404c0088a2904da02c63dd904880230284000908f135a0044762813d1e5a050c83980b1026e3d640578217202600cc1f8805d074a0b0c73280f308ae107c106821d05f603ec3e2908b06060b14163847d100e224420e874906ce205c42288471092202c48c80d30eca18fc0f7816302a60e5449e87ee860700cc24140fb842e2acc4fd829f140502c6349868509090046847821720260e940508001135a0fc4079841f0d261a14008801f04de03ec0508001211e26b40f980c1238202c451582c708822762058c0c12382028400083f1042e404c84789ad016209bc17d82c31cca115c1d140b1842e404c016800107e209bc84783a5014226b407986930d0a3d6409d813320e63cb418180b1090b148c297871721090c0e05080011eb204cc8e083110586218c84789ad1cca07cc22b830314920e8e1d18387100d02c616080b10907485490d43a3842e404c016800107e209bc84783a50586218c05089ad08ae107c20d841108fa225448583a31eb20c0c1888133143e3cb4164841d0e7a21048c1855c8747085c809826f211e0e9405080f30d261a14008801f074603ee796814120e6120c38b80fb210a194ca3687d11c6a4164295878a8907050483983a50c9e120c24243a381fe01e4847821720260e9405080c1028e15c41d143a58d521ab41d2908485f70b0417d89fb065a287a1d1c217202600b4137908f083a0e8c3a1441d844a089c8428367074b1f1484543a38d9a01744208849230649e495391d7074a0e8c26b84e3211a3f542f89066858f000416180a1211e26b47328217202607cc22b841f14560b1c3e2908b083a41243168a0d065a2924158880706ce100c52f462d8f7628a2241c523027a1544762905904de1e2a163c0a10002423c4d681f31456085c20f862d21090b0e050908f135a085c80983f103e6115c20f8857111e242416182c708fa28ac24187030c5b1c245598a950282193c242d4b51405120e73282172026423c07990850e7a0b443a087c504e2030401985712116283420e9049053a3b140a3805709d603fc9b0808c883b087410b83cd06d60e3c52f42c7842e404c0f980a10d261a1420e8a2b08820b1c4ec89e92109107605086930d0a087410b838708fe10e448691c128da59841e6838f028238d438b8a3120e64164295908485872424447841308fa28ac15882c314921cf4196827114190fc6349868d043248e48124387887210ec4e141f5843a085ca214135868e080a000c41f01421a4c346868504321ca41c3831d01fe40dc000862d23824f34b3081350e2e40c439b90348003120c05081f3083e0d8481e838708e207d410c86930d1a1ca418e80ff03d20fc43958ab50d2e000452643f188ae107c10c821b042e10ec1f894e108f6030444782ed22d6458c20e41f583ea12143b996ca8e5745a4568462da2d227d2242c21d042e0f340fa838f2d950e1e349868d0e52086400c801f023e4c4c349868d0e520e1c81b448386c240f40f9869d141907d61e6821b043a00043bb93d303e9107611b8a4087e31904b5143878e3e295a1b0d03d06c2086410b87bb243907ce3ee8449043608740f98e6d086507ce10c821703e640a480b826d207a120c82741f381424ec4349868d0e5611b484781f30e424e1c50d41f38032008c52389ff271207ca1afc45d2c96471a050c0f312f603cc1af895f0142571c4a2435f8fba03cc4bd84490d261a3410d821d1cda10cc23789510e561c8484740a181e602841af869712e90d7e079841d12f611bc4a883f112b6515449c883d06be481c49f435f81e61074237895112f6515449987210f860fc44ad84570ca60ddc4aa8347062625348ac896b0b1a1212050c0f3083a0d7c4a8897b12be1a5c22a862d01420e1a316c0f304d22532050c47112b625d422b821922b202844b5967920321634381876086bf03cc4bd8697083a1a4c34682f90e4255cc395862d206e02841af49cb8e625152079c0f3083a115c4e3d1c1018256f2426d1a1204d1d864978719063a03fc124839f275d18b6b2d903c824b205c07ac8e92e3d03ce0798125109a03d44e395148673086c10b833881eb030407a85970ec2086c10b862d13ca114c31c93d705ea0bb4b2a88ed11e61c0c19280ff121622643a089bf0e324b9446889d0938f03cc21b89cb0872270c4c7c77323452136ad080f2824b03cc07a863b08760494a4e81f0824b03cc07a843b08ba5d1423e812522dd03ce07a80f30436085c4ec8597293228ac229884d0182032450a82f4909b03cc07a859713b2526451584530c7619844748817043a085c0f881ed087e058ca7d8a5e8ec303d407987611492276431d96268ec303d434b80f30ec20484ab9821b043a0414b198e311e9a3d7c21a843301420cfa3b0ca09138d124e31d843b2d1d03d634b80f313de2a94ae38aee81e71a5c079841d01ea165c22487dd23820484349868515060e1ca988716890b2f9c49740f5824211bcab986930d1a1cac5288abd15de041424287211ed103ce07a8493022a0cac0908011003e03cc224846f235a389c87287dd0ec1124e237832715ad03d634b80f514a2)) (q (ReplayFast.packedGroup 6 0x3e6493f85cd1d924cf4271802b1086405208cc03720d60464003904d025242047cc84d70a0a3b2413f802b24f2240c96790910f5e4252125c007209a04a4840828304962464140428382524204351869f202a256c8484281806e41ac003904d025242047cc824b202a483c42492790502424493f8ec909c600aa140c007209a04a48408f990496405490791f511fe00dc8358119207623c49678ec909be010c48f814320ed092e01b906b000e413481d812921023e644788ec9052a4aba01bc007209a40ec09490811f3239a42788037202a0a0499e90270b9a42449398123adba3f6201bc4f1000e413481d812921023e6401b827b02463b24021927f2122092c7ec9273038a409c1f186e905165752125c91f2d3a050c370907702c31ce484641238232001c826812921020584813812304f1058627891e48233001c826903b025242047cc8e690d961b34363906b204e42342788281113623ec95f830f202a3f642eb8ec923c2483c02a81c302a20e643154007a07604a48408007009f1b2c4c2906a800f40ec7348007204e0a2408c9015009e1b0c71c8281050608f4835806f05aa3d74099c6e302c1046681d8007204e0a240998ec90252420413e81188267010c28281df2641046608c87b72121046681d8007204e0a2409490811f32388c420881d023204cc76480430ba504ce26b828909c641ac1da929511f652ec7ec41199f32388c8fa88ff02524bcc8404007825242047cc8211000e405413881330a0e3b2402b855f001a002c0248f310f6e424471188411092460c93c824b1486475c17c812102323d722afc211000e4054094908104e204cc2838ec900ae39ac2e58f310bd6424435f85cd097e13c4280906b20ee157c2b086312dc917ae094908104e21a8c2f58f988b97001c80a8129210209c409986a31f32172c84885eba3f6388a2e5c12921021afc2e684c1097e152c278907720d602d4b7745079f3200dc81d80430a0a49fc14e87e703be4abc0538a39141e42447ae8fd900a23cc471180af244904ce0039015207604a484081231d92010c14e85d28247135c094908104e2090c81d805709c613ac8359077024600340058049297e3cc409988412306092c17c932b131504ce7cc8e23044a42447109086824740ec7348507210e048c15f82c91e62238c2a581410cfa4d2cb0687ed0b964cec26941238a0e421c094908104e23e6401b8e69000a21048c1824b05f224fc370872d099a19fc2f58546800f40ec09490811f3239a402786c305264c1411e8f31057e00c409984d7267a47e42e585230ba63b2413b84e320d6001c99d8a931eba5b7409180af1fb2022c40180d48ba7135c0ef80a72b2a0936035907709be41aa099c04f20760a4c0949081049a09dc76485050fce077c05395951eba01ac099424da076013c3618293267e421c9828f310ba6424409490811f320934764850503be56544af424d8d3e015c01886f1049a23f44818399230649e4125808f011a475c17c81c1038604847ae953d1fb1261636686c7204e423403b8289120d25fe09b897badde41da4bac27b260125ae8f2902692bf1cec83b495b8b9a4cf20b0c567211904ce835856120ed04a63dc9094816b40ec0948f31016a04cc942893c825303fc735895b1d9213ac094873902c1256e81d8065026e1414021903b014a0a74826927f123e4a648488fd924e63e624aac27f1d9125364a6904c92a313f428481bf20d5253613d90151c76421c4a2d2bf127f1cd4846493d8e76421a48cc27b2029228e0098f9890af002c8f8484788aa5a1a2a3c4bd097e151c29e88458b9218ca3c5c151074207140d4477980824c823bbccc1186e33b45e08765ad9e52b23a4c471065252bc3a44761a1c2403a3a4c47105660c6412e84530e9203640f2939a8e93114c23882b31c9e0c7e8ff831e860710e493442c7858e5a8466e8455092e1c0c163863908ba4fbc67042c7858e18dc31d8303186251bc594430388ea0c0a297c05f0a5d14ae1f6852a8e8711bc76b472b886e26f2394c63f12fd1ab613f96e68d53139477f4339884e4f220fac44f03e90a3e229833883b70a3c0ed46a78c9e1de22a2c4290a8913e627c92b68d4b11a4a084693887a593a318c05726c118b623093e48be310f4766456d88a25642297c2751c3914ae2388630890b116c73c4483a14a3b8a208c44d0d490e961729680872b1184a2c436788225292181c30308aa117416387712346182c1ca888f06ce1a0cbb18b25193a060c7eb43958c161dc48d1845d22d6500c6548bc12ec649ec44b8ceb118217d466d857b0cc50c0e31d8c37280224ec44c877123460c0a163c2c7072a048431d86390c6e18d41d284830b2e12146168c33096b524cb4f448588aa45648e0946d068640c4a9590350a961f44816934f0d4e402401d84b511461fd41138e17087a125c66889bd19c5120e1d2863b0c6e17dc6188cd1090647021d2c637060a0e92163ccdd0c7218ec6178395090a333c22e93272a2232e48b582c6890b0c1466e44838182568220ec4392a290fc622a91a30e2a03c4107934f29f90e5631c839522fa33821cac637072a0e968be8ce6874705ec1074395824218ec2cb860b060a1dc48d18343172a1154a95849686cf2ed4bb18bac8607309cbb18c2c85f745ac47389e6858f223c34142c588be) (q (ReplayFast.packedGroup 6 0x420400296eb0a1901d6094908100ce41ac365800720ba004ca6a406789ea0012031d68b2cb1017602a84d50bde3f62016d03b000a0174016908d000a13f483585612d8e3d72016c1292102001439c805c8027004c843802d00ce3b22016c02d204e09ac09490811cd209fc13e903b209a018c80a40678026421c002806712a24232016c129210209dc1388ec9005a4052033c129210240ec033902704ee09c47648e3b2029019e81d826b02524204734806700c64afc80a827d1d91004e009903a80bb142483b4013800a04a4840805d204e09dc13882751d924054826804103be13f428488e100250176094908100ba405413e89451d910176135812921020174483893e80cf04a4840904d129a255202ec26b025242047348015001601bc03480771eba3b24835827f209a38e402e82d50265017671c8239047a0dec33e867f23e6098c15e92b0800b0014764805d1cd209ac0949081207609fc8268277204e09f480a8063210e1cd484a908d03aa0c3c9f1800b2db20ec41d98e392645018e35e82e5267e08ec006800b07020dec13391f30d0e0af4958826080bb0174033906b000e41740028ec9005e04a4840890324f201d4031907680eb01d479881292102001c82e80051d9200bc47f91d90a1a148c81d81410b4501d60949081000e41740028ec9005e23fc8ec850d0a46240c93c806720d624b48eb90771eba0e5c374902700ae576c0464067800e41740028ec9005e04a484080592db623fc48191d924f2143404685230242485c03a4063ade23d749ae816080bb001c82e812921021a8493286f120d6013e09490810d9a25aa01ec05700aa409c1da8fd8805704a40279080800b40ec0949081000a409c015906b007a405414586cb00d24a747cc805d12ea413202ec005204e0a2c015906b03be1f9caca897a807b0a1402082f7007900ae4b58005825242040029015207638ec843802b20d629fc4af402b82524204015903b04ea413494487e7007b050c4bd402b800a40540159087005b38ec81d402b800a405402081292102001c82e873b207641dc14a8a7f02865654547906b164e02947ae802b23b2487c79882e32c1a5a6c97c82388057213c0848062800b04a48408271000a23fc0334005805641ac035903b000e417401d8129210209c473491d923ea14340028523057e02d447e9183037e421ca6584d3005a41dc4968f31007a04f407b80f9017251b40fb933a805b090c27c83971eba017401641bf82524204138800720ba00ec8fa800523b21c2428640b582524204033c00720ba1a849ac402b800e4174094908104e24a0c81d802b028625fa015d2370bae04a4840903b04e2001c82e802b053a413401d8067109e476428692c30a4601d62d1907680cf04a4840928b0da60e647ec81d91d6900ae81d800720ba00ec094908104e201e4735806720ee050c5938075246e02d4427806305f20cf40158e1e816b00ec35091d923ea143425980050a2618f42d584b11032188203ac03b04e2229c45491f510aa001496f806280cf40ec094908104e2161459381372ddd00b6813908d13164cb2015c84923ee4bf49994013a0ee5bbc8354007800e00b401580130a0a3b22009c007002600b628190808027004c81380672075004e01585010056076c25b8013000e00b403a9014805b41dc0ed81bf0ffe460c2ae82f9100247d4009827700f200b400280b520760afc39d9095210e122c2a88147067d076e0df9279120609dc01584d7000e38d4848869f26b106fe01584d700f206fc80a8a430a0241dc05a880c837f004c00386c300eb4cd4149903a802709dc01584d7000e413413c903b202a085c0df80751e620b8c93094a721221a7c2978fd90026076c2a5814126924c9c07c41db9eba41dc2b084f120d506fe366802b09ae001c3ff92792306240c36992cf1fb242440ab8e35294e45641c5407580ae135cb72850120ed019e0158075211a1404033907680eb01d4835802b0a0206fa03ac02b09de41dc03a816083ab09ac483903a80eb00ac27790772076019e744893c8057001c026918721221a7c01581db00ce01d476481d5202a00b499891f511fe07749fa90870e6a4234112926520d601dc95a422589c613ac83596e920ed07762e7800683ab5b7c003407580ce001c4f1903a80cf001c8c3909103b61a7c81385cf267a405403a852f04f23f6476481d500cd01d600385cf267a405481381db0056461c84881dd1d92138c016906b266201d44208fd923061b4a0eed027000e173c99e9015207601349fa908703b600ac0ee80671fb21b4c42791f5044a092c798813d0151019e02684bf0d0a055c033823f004d092e00381dd0b9e4cf480a903b009a4fd4843890103b600ac8c39091044a092c79880a30a960932125c295027a40547988033266108fe026890124ce482a0edd04d02331ef484a402b800e09ac015904d006e405413e82711d92076c81340378d864cd2015c26b000e013413f827b04ea3b2480a90270ef21b0c99e817f047d001e09490812076001c8268119005609ac13f827b04ea3b2480a9027008649fc3bc86c3267a08f411f806905c229649e39526805700dc835811904963f641418007209a40ec09490811f3200ac84888f124e63b248138043257e38f48468143037d00ae08c803720d6001c82681292102) (ReplayFast.packedGroup 6 0x126c24e8322896313348f8867d001612f2239c2392699104624c849b010a13b2203d31d0b7d0f8e0428499093604c427688ad10250ed63818757108d0ece14484952d3d0a563e1849f093a0a521d8c85709750e2e22f93dd117e0dea1c3c57727450e0611c88cf0bc50dee24d849d0e3e4ae21b0c71f0b0a4e8a150c46b054249ea191c3232c310cf6a0083238e3e4eb2187c5910a690c2e24d849d0af215aa17bc99f153650844ed42f5893e1274310883f040d0b0e0ce82bd8e3e49c2150c8390fee0a2214ed607040e11745574295910a0a82149ca9712c251bc4ed428fa72e2362144c49f093606742f142838eae5ada140c08307be074a138c25107ee11c44959369064509be2e186170b8d099e3319491294509368848f1104e64322125c35115d10926052861913f9090e10b823fa3aa1b5211ec899228d08e624e849f10d908de21b81672ae9089603888f8843b05c4079421b864a3a3210cc5492149017e01d805e842f18e4b8c41f787a60d1c37341f588aa59c20f9c4392d1d077e1ff83050315077684c8d9a83b711440ff41b5884e46ba0c8d3cd28de532ca114161ab9e211a099c221202504a60948133174205bc607413382ce05ac63f412998b62fac0b48d9882470da443e402d8d721bf40334001800200b208cc00115310456000854281e7000449340db8002036a06cc0010821034e0008698816b000433a40b180020642050c0010a55026e000851e80eb000406c406780020c2a013c001004d017e25986af261d004602f928c80030004008836080bb10dcb4740018002004434e805c800300440338a0d00020452033ca1b01e62524033845d0022086423e888f22d6458c11b802113fd019e008821b042e10e421d89fb01f626fa02ec0112079008e76a8023218e09bc786402384fa09c476f401183e6004200fc5810e46043c16196548033481c8b691468023004403a80190d2e117c050961922be24e449d8439086e230444c847f079a007c9f7914f0e0618dc02e8a35121a1dc44c3401f83ea29ca008c01900ea117c34b801122be4fbc21d89ee8023006438f870300ea0064b1a908f04d201d434b8019003e026c2b896350142086c10e8023027a398c0088a0300ce59143d187ad0f7627ec4c09048804701d400c802322bd026eae389ef22be548421a84370c6a18dc24b915d14d901d600f801901421c7ca0089371272242c4608697154a16043a0807513b218ec33040758e0601745158709152a1154329884701d2101a00fc01f00ea184455240758032007c23580a100ea4fbc9e68a2b0e1251bc54a4075803e27644f680188047086c10b8435070e10ec4cc82f4803f008c34b8019003e571c4f7401f8046006422f80a1003e0584b0c89391276230444c847d27ae10ec4f2401f803e0062011c01901424f3400fc0d322bd00660508019003e008c50d80a10432085c49481430136553c2be8ac080470264099401f955a58d44dc845d003e295c90291e722d6104c9a8401f88ba02841968329143629041f084391c7e09240cd80b480332ab4b1a80a10d1a1a1410c801f14ae0cb41948a1b0dee290422e843900321ee401189b907c21ea471f82490326066c07f91b11515008e21c80a10432085c04d859502320f3420283f908f226cc545888f044245ac8a5909f075242c200cc6850d1a028400f8a57065a1bdc50d9635155a086400c802300ea1e8c3dd88e515160f5409190bf221a026c1d481b51fd501d6b1a908e803f2ab4b1a80a10d1a1a1417c872300ea0cec50d86f7003e048c0a1813709fe02c4898913d0ac23dea058c6850d1a1bdcb1a8a1b155a0cec00f80b08247086410b81230f76429c779826f217d007e050821d042e0f341ed83e114f226e4225838f013604a400f4075955a116c37680a106661bd45208ac10afa452403a8910803f295c00c801f023e5c520eac405154506febaf87cc80bb086c10b80e700b90586075828e82671034a9141298432085c3d887ad1d05046610b82190f520462091c219042e432c857826f1e29046656a95c9213e09dc85640b5951603fc46840a588d211ca027d16322d6013c103408f8bd218ca03ac8992a99019e10c82171561017622882f4809f4fc48dc403d9ebe1f1c799402d8fba11240c8402b8c9e1f42009c7db25b5001e1de83b908650016003905d0252420400284d709b61394274906b20ee3b24009903b23ca29fc426401382524204003905d000a13a476484e520ee136c8358013202a29fc81d40138232413400284d7000e4174094908109ca41dc26d906b009e13a4764806b207647940a1902725323e64907884123064c7c0914005800e417409490810d42004c0168ec9005e019c83b802b209a0014400927923b247d448a890325c224b48438f31212a1f148489331259e4054339875f06ba0dfa002c129000e00b400280670a1e41dc82e8ec9005e004c84096f11eba01c401e8057204e1ba402e403d82520014003802d00ce143c764802b209a417484086ad1fb217bc017801320ee5bc47ae808f2dca07040e48f311352228a015c129000a001c01680670a1e41dc81d905d1d9200bc0099081007a1d440948007207600ac82e801325a64202033c00720ba004c09490810d42019c83586cb238a00b4764806720d60164009800720ba00bc03a808d0252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e457384730c0626d411c83cd08f629d45548773154e0f5c1f08a87142e0d449c68a3d2b2e5d8c5f78a5288f708e41ee83d307be2a9c5438a170fba39f404f833712ed11ce23d823908e62a9c0c18a75093710dc8d341838b5a19342fa877d2c0a060c2d783090ba911ee11c8473154e11fc22a86530f86127c24e888f110e13c40ff823908e62a9c0748977047202b453a843708d6556423d4473847211cc30189b488e751b411c816308e617dc56e4473893216d4239826f0eae2a22239c7c30472127c24e88c5119645ac4438827240e13c40e98a87285a25dca77808314a651dc50b43b3a8461ebc423430fa136211a14ed46f12e10a3e07a80e1053a0c2c575828f04722bc422e863709da1054904429d853a115411c8499093e52149a9875715e22b4c57186370b7a231c474823915e2279ca37897c86171f74557429d84722bc4575858d05060a3e2fb8ae2850718e424c849d05064a6c29a42838932127c45a88c90ac903d64fb846b13ee08e44f8849b093a1c7c47a89370ff216042b440e181c203d411c89f1076627da07ac0e1047227c431b89eb0c160a0a070c28304720a3c07080f512ee0a74a1084f0853b08e4567829d23ba041c185429d8ca6126424e88b1118a0a74295830e853b08e424c849f02c605ec2df8adc81eb0a0c14780e1053a51b42398499093e058c0bd84f1159216fc46380f4853b0a0c14780e108e6126424e858f0c720a748e0447392da15d4a36816302f625c494d84728a5708e406080cb0402114451e429d81820a7228fc8b311050386141942101c114360d581ad01e513c611c84f115ba18f456740e1851e143427880e1279a126451b946d096e058c72a840689e318dc31c8ac881c30a3c28693a1093e127444380e10932126c72a8e591c524d242788e4b214a0b2473040e18932126c0708e551cb213c425d450d8472126424f849d15ba2b3ca3684b70c7a058c2df88c51caa221a147d46f051d0e2eb8f955711cd0a3e141828f03fa0e2c28687c328da058c22a8651080e25c42cb87dd2a625a52203c499093e127431b84068a1b07f4a3681630716126424f8ae309ff18dc2df88c724410e2e11c973b12ed0a3e11c828f12ee2a9c1c58af086f70fe417bd30b009e09441a1428f85060704147896105ee18dc55785970cb6239c8ee837a851f0a0ca10845d064625f424f849d0b2e198c47388f3113211f420a88870c6e2b8a141c239050626d44c1828f0c6e18e44d789ab0ee20c144dd91a3133e262422f946f14022502147c9bb047226d43e1828f0fba0c8c4cf428f88aa126424f849d290a4d4c3ab828f135d13b624f849d25dd0ece24d849d0e3e160445e85688507067414143238b020c8a150c45f13e61a0a14ec65b2d9a14d2141c283053a0a821c0c58312e10a7624d849f0bc6235c41f83b3040e10641c08639053a27ac18289da853b081414e8a9b159250b40838970853b0c1414e42a184720a8457844b788aa194c3aa81fb009a38d426086bb108d10460359699244d0a261f6824a850708e424f849d033a0a2446b87f7107e0a84103841911b218dc57842398bf608e45758283047214bc25b84110a3e183424d849d158627dc32493712582111c060816308e62b4cb30897d020e47b471b8a8d033a4dac4dd44738932127c24e84fe867b1eaca184283850617ec11c8aea850708e4141833d033a26ea19ec41104720a0c0d3946315190a0e28f863f0822126424f849b0bc6233c46382830b7908e619e87c30a3e14ac31f8239106e13bc414852f08221834235927b08e626948e392dd150250d453244738a5611ac19e87c30a3e18fc11c883724f613bc46288ab03d212dc2088499093e126c276850d08e616fc03c8193034e1dfc0b1854308160782295c52b08225adc3ab851f0932127c2ae85bc8a5712dc24d849d0a9223148ee852a8a9312dc24d849d0a92234c3fc852a8a93147c31a833d0a5e104424c849f093617843c284492d6e1d5c137816325824ecc4e9452f8fc2104225bc52f0a3e18fc30684b70afa278225bc4112d6e1d5c29786350a3e18f42fd860d09324b040b1826f118a23342a48acd051212da2a4d46f0b0a15f44b3452f88221f842fd860d0afa2aec561852f0bf6183455d864913c218442a4452f8f86104428f8499093e18442a4852f2582058c2df855d89de2312297c52f130515263e184110a3e1524239838108da0fcc9d9877f0326572a2a4c7c30932127c24e88d908e623243c285bf02d2266a2a1c4110a3e260c4cd816f1362264a25bc6111355104625b84110c22267a208c4b70822276c28f863f02d2126424f85bf118a2abc277c49f093a1f0c44344118a3e12dc3068a910932127c0f485430a92233c46988c7115e16fc31e829309de10422a4c5fb096e0a2455045438c92147c25b816302d6523c530451f8c0a147a297c19d070111ce24f849b08e5147e28f8ae28a571c7c2b4433d8bf6183419e8aba8a3f18442fd860515b20a844d7450d8f860e02283c33522c113fe31e85350b3616fa27ad42d12e113be25b860d0afe2a42269c49f093a18fc96b8a32897b158cb01433d893612742be833c8703127c24d8380896f184425e84b70bf60ecc57544b78bf60ecc30684b71575125624a85e2897b18344d2857d064626ea25bc57d064512ce3ed8e748647) (ReplayFast.packedGroup 6 0xf3498c45d3814a083c1008c0918f2165c31d8df307ca19843bf88e711d245ac40b92072c0e52b46dc81931b2215261f6931889ff2e9c2498c22847b18ec31c8c88814b02941078201184237c46bc80ad1b5a325422d83dd2b6e264470296251c1502961008583041e080411e80a50e2a193c8ae84ff086e150c34e44ff9a9636bc4ea8c60814b08f41078201014a35bc64489d51c0d02962a486392b6e029211ec20f040231e431d84fe841f080410782b308e608f46108df1015a36b431583dd08fe225440a91c1018204b409880ff010633a4192821b0372374c7e345ada2be384211ec20f08e608f410045338a6636842a1c3dd094114ce9eb88e711da23cc8b588151132452c09881c708fd08f62a1823d182a308c297c6390d2108f632981e3047a14bcb8f88f3113211fc1ee85328a5f18e470395c11b4108f68c8915d0ba61c0c11e863927de381a11ed71f0a5e08f447945438b0637946f986390cc2239c8ee91630f862a7ca198513237238bc2a188870e0e1c143a585ac89e3020c124c3df03a1091e388870d00cd083e1008247184237c46bc80ad1b5a116c1ee8683111e224444a886310de20541078e05101e0802123c2010b0613c410091c122b2533c0608773049230846f88d791b5a38441ee82468493160c1248a131ade2a146a5469da2be308a12cc3f70ee65412124c5831ac609246f9420f88b6083c20d81092871083e8d1820f0eae058c12c469982121a5e391909c8d1b10fc0f846858ffa55e233dc6372da519de092959a8a6b12ac29a45c58eae171233ac32b0559152622f85488ce7102c08e4635864e5c2a2e1c58b0b850b8613f8ee0814b029464b42d585aa0b8421946318c62032c0648c408c6334bc0638c888c57165cadf46218b4a1882052cc95014a3142310c5850e5e289483945f58e1212122f5c0191b9917560cd86768ba7117c22c8dd48b5b1e2446f85ac8b9b1cbc512903681c35454100400981c200222e5c0e10fe5171e07087e28b87038446e45b581c219ea2d6c0e111b5166e07087e48b1703843f7457981c21fa22b2c16702d2369a2b1c0850b15157e8be8df28abb467cb01454988b635ea2a1c7250fa61b442b445338d2236ba297c6911ba913fe6f980a51ac513d669e899519f513c68ac940e89df5b4410044eda2c646e43bf916b2c0e064c1e3825d26ee0d5c07744d383363c5a147c45f051d12f62378762894f1c9c2ba93aa893f1c8c087920522ee42720ddd5250e12033c9bd84172aee58520aec3b902ba06ea24ec45f08724e9a24cc45b240506ee03981ba88f71174b36920484032e44100802116a1101e3b987dd2d850c861a883e92b2d08065c882010642101a239c2b307e20c94834440796ee57045af4321864208043ee840683f307e48044407888e2d7c23d8b3f080e0cac239447b88de0c9c490440788de2482190c20116be2e4458f843f0642457c5bb4321880e2e3c58f820116be191c1f18321167d11ce595939528d10f8e3ef93908643112421f87dd060a5a549af87cd17121c0c595875702de4b74110882f105a2174438832105990806239847b03c62e445548b7704022cfc8c8915916d62e0c9eb88e711e65134b554201972211ec5548b7708d65534447889122d6458c46a96070faa064c3bf8653089a0f8c8ae93190e062dac00c8b0902f22574a86820081eb45ac8b180f488f7101c239d419171d101e58f89ed17210f8e1f683ff080a2dac5bb801916110d66193830b87fe48ea17ac42926ed08e63f093b281c303841ac830b047210ec17a430b86b2117417ac2f5061508e61ac82f506160384253823886b339bc07082390c7613b217ac23901c218ec24f849d2952488214ac35929b908e60708239052a2a9c21d915f15e10a5611c8295060a2b7214ac23915e21f0c070849f093a18fc14a8977015a29d496b92dc852b038411c8295136a18fc57887c308d6134c17a8a3d03360cd473e8a86852b038431f823907c620a496e8a75015a25dc11c8af12366294c2348239052a2bc21f1c23909de2bc2125c16304950c8e21d81a71c7d0c3e446942685271c8c2339456851f494ca5c4283aa9a0bdc447417b88aa0f8c9ec830f03f503be06f80ef004d03ce07991c081eb12f447a40e181c205ec239828f01ea0a0c56c915509fd0a0e1828323154105ee0bd828f08e603d41418293285a0c143e184ed0c6e45f44b843818b020a76b58940085270a4c3e189ab060a2aa45648a6902d6101a149c7c30c7213b2141c17b051e11cc07a8455053a058c141829312de13fcb3083810306494c2c1845f12ae1a0c4a043e3809a461c9fa88468527117c0b187c3093e127414983e30c724bb21f1c9ab09fe198c56488f3030622643418a688527117c0b18575135613fc564818314d20f7421b86832b52223c8b584bc850711cc07a8293152e18e422a8499093a1634141865b153623a44598e5b0a650a4e07a91c10a4605ec4cf829d08e60a4c06081630b2e13fc1f18a9b0bea2a4214ed46d01e905ee14784730f860a7407a80e108e605ec23d85f9153603d4239828f0f8613b4278917d09e905ee147847301ea05eca36429d8c6e13b20bdc7c302c605e40bd84ff14de10dc27684f1053a117c295c9f308f913fe24c849f09fd11ee24c849f28da50840b184ff15b111ce07a828f01c2)) (q (ReplayFast.packedGroup 6 0x482a2d4c5812be1056632c85812c6d00e601c898f02b100e60ac835d0bae19642fb85ff0d7616a45be84830f4a1ebc3de87b920ea414c002904320de1d1c36487051226246c48a88a5247a47dc47f80390f1241841d085ef1f9d1c16355875e8e0349dc905448389721afc24146fd8d22315237bd57918a9034e32780d282b317fc0ac40fd8c7639c406485132be61054b7e80fc850b116411641598bee056414246e98c7618dc63b46e789b641b2371cdef1b2a4b7463e46d382de32ea368cddb18e64b746c542858c06251c14246cb9bd2365436a8c7c8d77196434f46a796324b745ab469f96fa4542264c4c90d3e136c83f469fa0c613a475e44c9a0a241542718eba850b062c32c85d716fa16a43538f910f4a1ee43d787bd02520014837907520861b2434f874706da1d7c489891d247a1fd43c4920f07420e7c8078fcf204247e414285ef0d4112663f88b1d160e059c5ae42eb886e126201cc4db2db600e426494d104d63e44028929d1d7d094e38080bd0a41076e0d981b1004d05660ac86bb22b22e1c31c8b7b04a6163433188f311321174169819303b62d8c21b894f296e126459783cf16aa5d3c5b741db8ca611448ae877309ea2c34b5e81db16de0bac1f692c48d7705648ac86bb0d96060c2fc86910c722d6c1628b0484a7194c3c8825302311b3644b88c127ad1b2e35d815922b21b0eb3986908d7705648ac86af93922dca356c45f11ce45e447942e185c20932354c7af0f7a0e42350cf050d523bdc88744cb899630041e78bf284a71e343cd825289970f5c1ee8d888803198ca48813084a7091c42341af835e006a04ac401064a08a404a825281db10dc53540dd81ba03b21abc6370d410a5e1ab964482b3180c8be829708ba056432681db01823f220acc60322fa0a5c8ac845102b20d742d88653238212dc3b983b722ba0374265415988ba4564a36965902b21abc35d876d0d421ab235dc45d08a2078c47388f322d62264abc92070d0636246a7847124251abe60c8a7d17e51ab63b686610b1e380a14bd15903c630346f4858f0c721984473916b2af2481c6b38dbd056611c48c885f703c651b414b965889970364a6787110e1a0bac03384cb0cb217fc72687b916fa16a43b0906f20a6403c98890608d4f595c83c46a18c72380a34ec3fd0ece1dcc7d1855705ca5a4233dc245075519de2ba8b86894f119c08784a68c571f74a03451f8a3e1dea310c4a50402196473a862b0b4a12940528201272217ae083811b1ea5174e4b993d107250ba6114919d05e21f14ab1412b85d2184405282e90ca6473c8c684a528ba0dfc2ab93a508161124510812b01df102ca3681710ca6473c000965f01dd04ae10080a505d24f5423784a50aae4e94a428769081611249b5865328ba473c060960d0c56532c509879923d204ac6ab44a58fba0292174c653014a11243ee82e9094a17367268a20894b029455483052cb208043a195170e5e041c5128f5885d3029422487dd276606e432991cf2d2a2aa41bf946d060a1714b2c948504024e441749517015610243da87a12a5209847678cb1198e041425245c5802e002c0c645b983863eb214bc1592c8900fe01f829680ff01fc14044ed866221d2242d47b06fe211a168c71f18450386385809a814b0b440528485283213b407044858402121405287db0b0a2bca242c0a52832121410085b909da1a7422e941909da457cada8c968b73121422e89c70401157e22993528abb171442344938196124a277c59b11f912161008de51ede37ca1ddc6370c7237fa092c0f90c623cca052c0a51be208040568dad086e16b2076c0ed004d029605282010b2e12141dd859708a613bc3278715092e457409284ed2d1e18ec31b8c8e89db10ec21b8c60824b325c6d7863b024a13b2277c23d0d2208f47038677192d13b664b92dd1c191216052820118f218eca4c86611a4623a42298817090a379438a91a3092e1dcc6f592dd1b2112160528c79090a0802052c201014a13b42af85970c1645f469e8e0d087219ea276c4ed08e60b4410084ef0c7245f470345338dda1eb40b044f58ca605e43b9840522ba59fc0fd44ed89da0cfc2e644ed8402456431044938e1214e2242c63b2e3e239c4748817116618ec0648e710daa57cc3bd80fd0a2610546c88703110e58142dc8dea816f207c00440a5816e37c410080a5015a36b469d843d0b5902de10080a505a202dc2cb83bb877610e48af949b192d0eee62084931a7902de1008583014a0b4410080b7077645f461143bb88ba080450091c10182117422a82011a7a13d42ae801901fe345c1dd8d35092e1a9c381870b2a5624bc04d834304e31c6413843bb88e21db425088e7079a13b205bd1c128da194c22a820129ae583405b92590ba6165c8e080c108ba194c22a81e30a6645749938703090a0eec2f586372406128421c83d71a2d0eee23883ed06a20f141dd925a890b165c27a84ff090a35ba27acd3d09ea33ec31b90a11cb634d234ed15f1c0d174e5e78c1509ff4f5c21c88e911e6235444c820f082e5532168cdf322fa08020e7c16b039d083e065870905a10296100820f014a37c4b268c94814b029410782010ba6165c27f869d0c7618dc11e9625191d1a7622e92030cc210ec21b88e711e6325c630916b22c6226400c940d2c0e11fc636877f0326) (ReplayFast.packedGroup 6 0x5d145d580e7233a4b945e042058b1a034410287dd0e4d081610293d711d2205c45983a717a64dec384895317550e9e10293d711d2205c018835917e64f341828bab25ba307a102c58127ae239c018846f065e58c41598423085a23a440b86590fba0c14426887512425be424782050bfe1efc9bd85a117422e54377913884e310ec3564205972e2f145e68bc7087e0e9c96e41f588aa194c8e094ab28da4d4c3dd4063860a1d9c031410d88be5532068c58101a200e431c80310cc2239c47688f322d620544858899240e21f408682050fea225499497631b7a335c384879503ea09c43a04895a40e346c6938795229654240c9974f195108160188039021a18e41028660821b18e433088f3113223a446a881716865d8c384937b16f62c8c18287dd08922aa45c6935f16c60434597487d8c722156330940311cd1fd63fa889a8927094415442058b1e239c8b5920711d222cc31c820510ae144c249420591d222cc102877b81961c24a8d420588de23b440a88e723ba45ac083925d040a1c640c9812f19520cac1f782512ade530a19cc25128f20f0c0c9972506711cb62389234863f0e74b084195ac7e07ea086c43d04420f7c166841b0e5903469eb831f10fa18e401888e711e645ac44c92070b1a215422e914b2ec65954341950910ae06540cc88e722d6481c2c688e9116607a409084510566039c19491ab0e0604348ce8a0701a1043652d80d18c7204343bd93e7006a171c068431fa7ae225422e887d0062239c479916b1132452c1048683032603fc18f87952e9e1524aa6950919390f2e12883cb1d190c7e23881e308a20acc073831e912b4f5c42ac8e9116621f49e6885513922236693870912a502761fb832d04a20274acc487d90aa00c4446889b27ae1fd622e88e711d223cc8b588171132481c8a5868303261fd443e88952ec630f244ac795112a4c6244dd3d711ce23a48b188172802031244ac3cd07da52dc21c8c3a911b215401893d70c72239c47488f322d6205c44c9207111a11748a582090fea03fc3a4869118e12236473916b240e458c31c888d280236f2446c8e9102e239c19491ef18fa4e7ca628d9490fb11743418877aec630ea062c0c518f92156018846f065e2154439c9210f7a5d4a42bd4e91a352156018832f0c72272442a846f0c721f7473e96f90f124f5a42ace7d10390b6e11082da9027239c474916b102e481c409484d87e64dda424d39f26f6343a3c4c8e711d245ac40b9207273e36221f3c3e70f110476060811c8ac716342b1885f284d158e31c9380856f031c15b45558aaa158a15bc2211e3500c615b88491ae62124018870710970c141ab484980620084a7483052ce9210e1829668904f33fc2838d4e903b31c4b5e8baa9033109c716451d8fe23e6a15bc57500621f742ff86592e6d08d603a824705e60bc415b851d046a019a409cc7126f6346a407cc110956307a342c6851aed203638480cb224920267d48b23019e2d0a401c6590e5e169489e871f0e4631549c18cfe8f471c7c3918be48f1f5af46ad4485838a269a1c4c1070f450c8e2318322846f0f7411b437d87120df2023c0470909101e1ff840683bf102c0ef43af88ca0eba310c40512b913ce01c8620882313cc20842958f1e0a5210dc2b304350e76238839c8f130c9c91d411588e2045208ec11d056611bc1938e4f088a1e223ffc6371d2118b61ec862c875f067c1d747fd88ba0b4a3f8c1c112b11f5601c8b3a8fa7160c582457b8c7610eca6d455b8aea15ec6ec42fd88ce481c0cd834707a620dc41c92710fd621dc17e40318b0200c20c1c3d3232d03169bd8d2680631ff43f88031018a156c31c96751ae6060c1628d468f170f7421b95a88ab7031422e866111e62264341855b0d22353a2adc45d0cc2239c8b5920711e622648b184550ee64f746ad83ed06a255341c78cff0452542465a40c597ba18e433088e722c61f4a018c7fd08ba1fc42eb80b70cc2239c47488f322d6458c40b8899040e031401887f50fa903165f287f518a902de31d8639189900c622e8bdd131a2e6431c96930cc2595447388e911e645ac40b8899040e4534b3d855b02a2016c3c58031018a02da3fec7f11abe27246b347f1803e1fc23fac43b229a0714a5b47f3986e311412c8c708fe31c4431c80211bd112b625784ad0b851fbe20987eda9f24a4a3f4cc05240e36d2068c80901a11c4623387108fcf0d4c07181888fcb18e431b8c128fc72f0c9bd8b988fab586462a47d3ac322f923e8c1691b1d1f1e21c92228f770edcb45818c875701d48ce42fd85fa0eaa3dac2410096011c0fd406380c647023d6c4e9156d1e8e0878b548e0b2c34b5e8b6e807300e4382420d8b02083433147a18e425c8a3cdc3052ce51e46a748b548b7316e47f7478d8a3a0bb23c4ced305d91de631d96be8db73064b5e8dca8213042462a45d38452174a170c6db0555093612682e11dea09dc86040398fba00e23b1c1c71d291d862b896528eab079442547518452558c8ce41b384ba06cc94945eb8cb2160c2d285ea8e9718ecba0407f82d601fc32e472d82d619741b8887311e51b9e37390828e4f1964a974725a9d22dea388c10f2ca51c36087948a8e0f08348a743918ee60e42382c5ff02b11b2639a90828d77091c8ae41af86a21e5423883ed035e4cbc1c8c39129ea))) (q (q (ReplayFast.packedGroup 6 0x39c19983e9045246744b982b5016a024c12b93f882ab1b343414125806200ec03d86392e9a0492062c8e9102e0312092c485192d03168a6808382c6034203dc52f0075017e21b82212c2e106c1b8403b8c7200c40628083014a04945bd8aab0b1e197447488ed11aa22cc40a890b04920d740cb81d11a4e032c99487090a7214dc3a28b1b059e04c42aa91df0c3a145428b86c700be00ec113807b1082166c2e38165069a05520e8c65303c6113c1ae8639014a2dec2c7865d11d601f4476890b11d2231c47388cd0ee6457438183671b7a067c0e88cd70452100cb4895631eaa0e4ca9f8def02c6091c2d591930b8216fc36287470d5612ac3af891525a21d121b3d1910941065e0628083024a092431c8b7b0b1e197447488b3102e59ac0cb8def1d0a5812124c0c5010600c405281250c722dec2c7865d11d601f447488b3102e1b2c6ca836704921dec69343679b2a36f40cf83d3039f073cb4286091bc1092631c8b7b0b1e1974475807d11ce45ac124428989de1bc2124c0a509421e3ca5983df01fe086c66b419798fa59ac3944155832e0552084c367062503463b98288810703140188125021204ac04180d10c72163c32e88ed102a23a4463844715521f74182948507ce1d5c207824926be46a4342440f8b1e18e4994807f1a71092631c858f0cba23a446a824919510f9e31c858f0cba23a446a8d0f04932034a8e40d1821203445548b6281a300c4084812b0c72197c47488c7081d020e01881090256034455486390cbe23ac03e85d901060f9c198887508ae5472041c08303a236240ce824881a318e401881090256197c47488c7081e03445b1441587b219ea207c6390fba0c14a428b8d0eae46a21f3d6bd199507460cf81d082130f9c2c781091012103c221841504ce30dc3ee935f100510562c794990ef20c1469c440f87ce0424404858f0cb2103c6328c45087a1c2413385630eee11243ee935f18a9103e1f381090b1e18e4b95884882130f9c2c786390cba239c47488ed23ba205c40a8109081e0d6420a869918a9105606495f302d2528c3ee83052496339a207c8ed102a239c8b58639082a11bc3c486f6821318e41f3858f0cba23b440a88e9102e0afc1cc846d082a04243f9835107e657cc097c1631f9504261ac86390b1e197447688150106103c084812e882b196420a84ed0eed10562c786390106103c632807f060a324a207c0c902610f9e31c80311646080447b88e711d2205c4638677060a2e3421185ab02d24ab42df841529d9034638280d107ce2d52092c0c5081e0492031c46f00c5103e018840f025517963c285e48f770cac43a46c19f461dcc716468b88925d5232dc5290b7d0496062812483e30c9c73e41258b1a049431c81f0824b00c410084a509e60492062c0c513921a2c31c858d0cb623a445993cd11191a2e2238639006217642c6868b0d82514c1e686390cb623ac03e878fa2aa5882360c6390bb2163434580d10f1d1a2e3458dd48bb3111cbaa4195887a0f7c11080e5059a030420d8194881f18e42c681f18cb6239c474916323ba04763e185130e3e46e42b485d910d9031631c803113921b0432f811d11ce23a4250916b102e52ccb5e80c501fe1d246de411d8f7618e432f88e9102e5474068881d10261e24207878f023a07c23ddc6390cbe23a440b88e722d60344a5980ff0f76438c62a47bb8c724e0c9cf8827065e1d248b08d0e8d8318e46f98c9727ae4e0c47388e91a7a45ac40b8335240e4e7c6ea91611b5d16c6235951c8943359c0688df283675af46ea40d188ce5472018c0d1006230640d986370bee304a0d9c03101a21fd43488c04806306cc43980d1006216c421c915f170e12846e545b180721f5468984a187ae128222cc45f08b2372a018c1b30072210c018818123825a2c2fb96588367228c018884310e603442d886c11a6610e40d946c1806203443fa884310e6228c2d886c1087217dc3dd876d1a591b06068884310e600c445187f50b6217dc44a87bb0ed916c622e818110fa17dc2d88357241116c643e85b107ba536c31b82691a5916c61348d06836711741538dca83630f743f441818f2a11c40f1844d07da04541a885b10a9206cc44e8067036202843608181004e0e3c15c837c91474f34421489b83360af244aca551b8921f621c84371a0d21ce06887f51bd253a42fb9676909b5274a564843908603444268c8d090b10ec31d845d0cbe536c24282d2909b210c34885f72cd1092e3b983ed04962ae2421c0d10fea37a44f68c748fd30f5c6c047bb91ce23cc8b588990fd25d8c3dd47f581a21fd460c884322fa2c12421c843109a00c2421c84301a21fd4a748c1883a3020c1ec81d090ab1f741db47f590aa1fd4018846f01a22e1c2cb84490fba0c143b3935f06ae380c6d2807f19c121563fa917d0f3653a23fac03108de034419787f510e6210c197914f11ce45ac9038e7d1b951fd601887f5109b11bc19788728feb210ca7447bba40e344a393c22105991ab65e58b0529322e8a211cb230ef22e320e7cdbd1bde073c6ca41838eae10f40c141cf87a6073a1d3c439086e2cca102cd152a8a30f2068c0d10c7208141d380390b1a1984479889910aa3034bb18bd2874f0814068863900622724606858d27ae595447980ff11325d8c5e9874905660ca460080ed17e6) (ReplayFast.packedGroup 6 0xc043018c9104ea325431e873d122e16ac292886c8757361cb0c8933102e4b7427740958ee602541d5972d003a05ca1fac3fb28e50bd621682f4869f33f41a78c52861f0c3c6fa40978652094497d821b07ea025a250c3d518dd108e30985a08647314c2118c42861f0c3c9e680451932170c229845d0aca375c19193531c1e12842b9456588ba0ca43a494c501fe36c41048e4f22d6171c44785648b8f0ca43a4829707ea094404bc1130222025c01345c3893e35f21d5c32905660eaa2d7c603192916a60878696861f011418782b71a7d0c3e69f830f0aee144c3848c990ca64704a36918d2842030410e8db1008e383c31e8539117605f443080e519d9166e04c832d02890c3e2bb85131afa34fc21c87090b36326432080cf061e14e22cdc709238250840608e0f284e18f4a64417d812252020b9c17302fa009a2bdc6031b5913be3058dce86470adc69f84ef1b62127c6be8329064615ce3018e108647101422984a10646383c1ea817f0ba633b2277c3cf064613bc7084565929e33b2097ca23084e04ba1d5c0950755158e1fa95888aab0adc29ac49f19f913be0768891102e4b742fb8e0e898b3464a588d58894310ec8e395ef106e45ac6d88817111e1dcc51181632e5a1e9c6764481ab3e5d8a1a7d4b103763592118c231004d00261a78008870f144c38f838688d318f428985730a69116623487210a2615dc08793a2884715dca2542db8e06511a168c47104a20fdc04d963a849309248e340a7a5ba0f6c9544045808a305c05384490fba027c585849f27262f8a15bc6410e1212020fac3292355029e0228c0b014e2c2c0568bf1086e07d2053c0451816029c5e893cd175210ec0fad15f1849029e022806384d23092022c2d1008a0f8c3ef84ee808b511cb5b86b90e2e1beca659419060a018c022818b014e2f7460c8ba317da304c390816f1f2d029ea0c83050316029c07c849b08462f0c5e98b97178a2f34390816f1e3d029ea0c830503161f7c22493872eaa098c2118bc3172e2f145e684a102de3e1a022c063060a5064a2396b70d72532c3ef844926e24e3c3da84b7008a1714baa85fb03ea47a426a93870c1a029c8c489290989018e18294192d6e511c35c87df08924d7c192823b00c6062c07c82db17962e8c5f68c1317722c140b782b685b71f7c224935f064a018c07c9419060a155422c8bab17e60b6c5e045558936062c5cb8bc52c522f3222cc32500c6126ca2387030aaa190422c45559ede2bd2031c063064b1f7c9d842d1864a0b4228fc32d1d19108e8ab87091732108c3f142d18fb613bc1688c0517921c2428f9489180e47042fd8c0d0c7a030460485130aee1f0c99b451f8a3e2e7a168c2d1283221f48af8c188a8b0f3c5ce451f8c821202168c2d10376147c5e942d185a22eac28fc51f05a31f6cb5d94230ede532c38b86fb2d761dbc3b4854508aa52243ed941928da52ac2fd965924aa17143aa84d508e21e64002908f1fb60b44836452f8c8259ea28fd15f04d210ec5cb4423905e19040678422864b147c22986470fb61f3c1928703180a3064582845f2b45147e9ed851f180a3064ae38ba28a3f1f6c19242d18bbe0b42192c3250c1a4e949ed84530c8e1f3c38185a30a3e1624873451f980651cc6084297856611c414b432589de183428f84530c8e1f3c3e68e4d0f6640f41728325015249bc57b8bc1176a2e5422f95b68a3f0acc32385fb08a64d4ca0c87cf0f9a1ae419495ff0c1a062c7cd905f025212ac40785891836144ca00871f09864eb2277c72f0f46423a263cb9f180e05bc5f444c589922eda22cc45926f5126e24d80cb01922e5a250cbc7048a2eb224dcaf5019e2be2240d37b019e11664178423916e29da207c71f08760f3cad443bb866e21d2163c5a9112d08f611e8c5d02d6321a11ec16702d2367a0d8c4c5098e170a01dc03b006206c4703823d1bd20b1c6e58459033e0f5c2bd8c8d08aa194c240847f02c62092163c03b036200c4703823d1bd2117439584852a3a3694646946706ad08f601d81b10d16212c36d41b188460b1c01d8031047a103c6da89dd18d206c43488637077506c60d8849b1b01103e2328785081e185c74743bba64e371211ecde5014a08f49e682691a5d0b1e161803b08460b1c0188de508be00ec01895c11b42519c1dd975d05a62b7c39081930efe15246b742c78942108c01d84ef01a2058c2d8863b18ea06742358aed24e20f8439082c7064202da277c5b10c7631d43958c5c8943108c01d80311bca08f611e869088c3192c3be9610884700ec018868b084600ec2d886372bca0c146e244239b8e481c8b5830511ce1db46ff441ba45a28ca20ac63b0b61103e9b2819f0bc90fa649a87f723250f9e5b480c71a250d9e1ee8f9e869b111c9c94165868e059215cc87b23250ad640c8fa2849320f449c951e83a318e42ba96d2836718e42c087090a3d065e2b28c6102d6323a0b2c461082904962ba8710816b0ca4a62407b85721cb201dc03b00f600c423a8121014a163c31c95fa80f701ec01d8031016a04920aac439086e343a092c63908ba54740d940b5824a01ec01d8639006202d40aa974d1a7a5d8c44b88c128ce1db47064155806200ec03d86392e9a36bc22e8154816b18e4ba6820101ce11740aa8daf0b5e38343b688f3113202d4a848cea816b)) (q (ReplayFast.packedGroup 6 0x3e8c3ee83b70c9e532c6988aa918860c1469b81690ee60ffc69f87c3089233f492f87210c5a329c19b83bb080e109c9a4839107f63fd42db900483030ffc23683510585033669f8bd100c6349468680cd065e11bc3ee8e7d07760d3468c8ca70396310a066cd0d00c6349467e83051a6e14d49028d31106e50b440b92dd1885026e066809b03020cbc18541818136081c8b380cd03020c143ee83ff15523e8c1db864f2996497c10482c9240e20dc41d883d102e219c49c82c118a60ac439083950fb20c040f5839f066e4352104cd7d193252c47044181808a04ce32788548137081c066844901360cbc2378133060a1f741dd834d091e4e540c583cd0412193c3e687570302361c6318da90836481a0c0c181186a332418d8ce4841308dc0c08da3056e318a0c0d4d31f3904ce237832f089201145f8942d17520c143ee83bb183a062c5df93952d81026e10380cd0302026c1048133285a0c140c583790e5e1c7c25081671f49082610381810266033404d942d066e08240ef83790e5e1c7c9d484a0841304cc182821482672fc45ff957b17c5026e0c080cd0266026c3ee941704110b262078dc8826706040668449066e0b24245939506f21cbc38f813309390b26066820701360cdc097946d238204f418285c504c25c7424e42c388920eec36042c194664dec700423799be0adc61a421583160de4397871f093a534c1ef8faa84131c7c81b42078d1603320c0d1571af903360318c0b1bea03340c041af913637d2066c0cd089e018c6fa8c0b06a2081c63d8195041237c43ca83ed0ee60e7423081ae841332fc41b881726f6379c32782a6840f018c6fa8653054e018c0ca40cd80c637d460580cd0303226c6dd40cd80c6364c6fa8c0b040e060463d81670f2a03340ca82b71bce4bc41048cd5047608847c285f703150826327847107ee0cb412883c308421f3405886f32a1503363ca80631b2631ec6fa81950e3e49c40c9974f19aa0f7c3de80cc832b455c6b2418180c6364c6fa8c0b0f2a455c6b2871f08aa10f4a0092711266064c46a886f2e9e33541ef819503021c240b18fd71bcd081e60582c31be1026e191809a83d732cc61a94b119bd06666f3849f1ac9018e03183cb0755030e15d86de80c7018c061845d2a9a223c8b583f481e7382452a8dc8819b059c110847d1f15030e16080630796462c07980c3019a193c8ae870b0e1e025e1f68096819b0d4422e84711c1255342d3888e81871174aa6888f112245ac8b184230f2a001406183dd08f1030e104839924f611e40b3823703d6081c06180cd042a0d240cc858b124a09a43c34209ac32326204dd1571ae1025e3b9835101360c7a031c3cb2316457c03186031849018e160845d08ea011c32783cb2316018caa6888f22d6082410380ff0326457c6128e11238e375c1f58351012e19e2031c2c900c60f2c8c5915f08f21174aa68891102e4b74add42c98796462caa942c1a2ae11620f5c86f102e07bc0f5837106ea186c16482c10d25131608787232b5a50dc93144a1a2ae314a24ed157196511f69bc900a879703cc22a83cb2cc234c21e5c4552cc20f2a0c0c1950442060223cc43922be36c222cc43922be35f21e5c0f304d238221dad1571ab10de68ab8d4c81a71c3c0694181876a0de2079c0f303020eae9188d3e830303cc23a8523008e34fc0c0889b1a3106060798d3f08ea148c0238653030233f415382c51a190a9e1a8877307da0c84b08418188be272ca2a872122be0f3449b92710826219c0c9819d06024f7c69d40f381e61c2421c84750a46011ca398811054e375a079c3cb08b2117422a87092a9a224446a80f306a21dcc1f68181071e087cb0b82b108f103ce22e954d112221bc46a888f22d611643ca8709087211d42918047040e064c079974f07560654a398db0875751cc67640f387560f740798479a8e635f222cc45d2a9a223c8b5843908ea148c0238423a4f616b2191c5550645103e2628c6e879706ec1e543f5a40e09a46eb43cb87ea32621d5cd4d1a1a12746d8430f88e20f2a097c4550ca650bc3da40f3aad652da023c0471bce38241348d31279a571c6454097865a158a023c30f008a011c1d580f30e3e11ac04b93cd18f6190436c8dbb2b1a144c09743fb8c82231c32d886c8757349438f846b0e1224bc2c495c481e711646b24047861e011402380f2825f1f0c2d593992a3d03ce07983ab07f64f34207843b079a0ca4159845f09de1d34097847c881f117c61a809709410fee9e6845f0a4a30d404b887f18dd025e04b8748875703cc9e6845307f50d3e22f917a81e703ccae383f484071f1471640f38406117c1bb80f30e9a494ca5c857308f103cea36817101e60fe4935879f0f4a5212101c33b0a1a56bc1a7417d868e0f3c101409781fe0e1a023c30f008a108c0238097279a02540be83ab2bca103c2bd417d98de57942d74047808e0fd4b0c9169126603fc40b859b018214ba023d1c128da0ddc023817d043914368e08377018214342fa95c11a19108e022830f0e5e15dc38f842320e515ce21b8d0c8a1b09a467e440d881a026428682572e7a0f1a2b2c4ad0b7d04be44788912c62205c09745258876469a277d5ed0e91029e21d80a687f7571c22f87c3186a314c390915f28aa272c2098437126624dc1ea8c6310ce242c6378773278e) (q (ReplayFast.packedGroup 6 0x5de03b84f500c101de030860b00ee08ac0bb859702f233ccba18c3882ef05dc5a441798cc223cc44c976304522d2203bc061067e05e42268405043e35841198b4f00ee1dcc0fd80d1111e165c015854d1aee3554a2690ce843f05e410f80d119fe33c4af286030149087e31b81790ee618840fd8847043e030438182cf2e36217a11ac4f3238e00e462490d114123542119d76319f108ae31d8637189d080e2c6825a83572264115417788ba27340d589f3046d01de6b08b4f1ada13fc67c406180c201dc6a783051a9202fe31b94e880ef01845ea8d430076353c03082690d2233bc31b91a30ee23522030c06100ee04cc0188bdd17c20ffc9eb88e722d6471c5eb846d06a24ddc5f24077826600ea030c06117b2117403b8b99139a2f6203bc06117b226345f287c300ee00c45ee8be10c724f5caf287fd2eba583c56f88e917ae016c0d1871d0e3617743c088c701a2519c977816317be145c2b2407797b24c9c4c78bdf1fba08ca030c0610076263c327915d0e0602fc10181770c7601da0bbcc4b18aa11749f74077889e193c3b987cd22ba263cb5e865f11e62264115835107da05dca7a8076840708d42428157846e3f7462740bf8076263c05f825902ae11ac31d8b0f13ce312c61c8fc52a99055e12c85b10bee029205fc235090a2c4c61c8c55189e165c0ab4061807602fc03040d98cbe239c8b194011acd02fe2268fd702ea2864328948d131e0edc8ae80bf0c6e01da05fcd611aee09a467c4077931e5af432f88e711e62264115835107da080c03b8d672ec633fa03bc46b017d0186328844d22b24c9c93381ff067e036481e877322ba40e4a958551205a1aac02887bd0f721e948159033000a13943a3854f0ebe4064489807300ee22947e38061205d08ae1158d5084b7069cb81425996aa33fca4d8c54849b10e4123c63724d108d66b08733046908debb18c38846b2f646798d611466312a119d763178508aebb18cf08453526462542158b7207240e38f8284173ac477a81c51d4908262ca9373049907ce6888a331b6d06be9bd8bce82ef05dc35441ab961e27349048439162106662ef906c831310e431b920282af18dc0f940a788ba029a079c1ab06c9038e07180f304ea09fc76f40f3a18e09cc78640e3a20e3bc413b90bc81b700340058e7281270034a7840638c9e5a52023c15724650106031894700c6011c19a8041273a1f74023c0f30082011c0e0806303320acc1948093241a036c07195b10ee64674201972d0fce4e3206dc0e70ca652148ce856c812706640798041008e070403180db01c6024cad840e381e6036c02380e3003231bc2928dd681c706bc6dd40938ee60ca4159845304524674201972d01c65a443aa80930311044e0898f368333066402380f3038256c410480191aca37d43168cd4841336ec6ac89cb1bad066602080470382018c199877308065cb49c6875106a6039c0718189241a024eb02877d06660ba49c6807506aa024c123825b27f103ce0208063016a141c031804104b203440b1877308a60d441f6838f046653d402380db01e606646f38d6518f637d4390945524e224cc49b819d102e219c3208467032637c43f781ee83330f8467695c7186903ce815845305ca0b8c24b90471e4e130481f853101e6322a089c63d21a6433423f85290b6e51c2079cde708ba0852020c06300820cd425e806300824f3419a804701e6368c24f8d4c81e739f40798305054e044c6298d750b76481a089c113087e1f0c17e411398de322c390819b021e42748bb820a8223118cb5a40f385823562020c04700c606640208d931bce036c63d86411bea03cc3a48dbb18f6546490340f398f603fca8c96028083066402380db0082204408883d70572011c06d8199008210dc088881101e6295411b411190220822020c06306520acc229874908e204440898e4f052e47fc03a8027046a0bb4020825f045646fc36b96832ba233b2104cd8718de08246e4419983320adc15a80471b0e0f5caa080db0573318c21d84771122205c9568da90bee36c41a78dac856b036c02382b72a820f7415a82b88583127c6e442b9846e382215bc199054e011c15b871f0f16353215bc46b13961c848af9455079a0f749388413126e064c0ce88670fda36b215ac9cb0a4a314a153cd7d093e382211bc209193108564c88e0084131904116404780c6251c031804503d6011a103c099263507ae19a855683ab0cd497140dba79a018a05fd16b05ea013cb01825701fe036c05f8026832b10844984181875e1e140cf82b8819b0ffc22487670ee60ad204dc7dd270d018e031809b019a3494224818107fa1dcc3ee8fa30ece4e2440c418180c603346928449013634343ee975508164e249d88d190e5e329c67e83d10ce10336066809b032a07048d980470c9e018c6fa82a7030236ea0cac09b019a0ddc0e08063080a06540f587dd0ece109c0ea41eb8ee6018c0238d6518f6193c22096111bea0d144454195936e0652066c09b019a07ac197855683d7018c0e080471bea364ca01946f18f620a4b234181abca1b62033c2d100cd033604d8063032a11243ee840b2eaa4e1c9ca8379076a12741e891bc8137018c04d8d2517a2112406683050fba0ffc5548d371886060468c9207106e205c39481eb065e206a0f5cbd100c634940c08d190336) (ReplayFast.packedGroup 6 0x56ca070c64f0f4a1e7c97880e10f9103ce1fc926b08e203cc01341a5847e19820c4c88b1add05d61e883ac82e709a459941138b062c8a085cc7d26ca319a07dcc45010630f2004c46705a6068ca45810b0f860024b5640e780b636da00dc35d00360362004c7810011006e04b860b0035034ea9981e0816736f402dc4632169006e04b83770036025c0598c3f0eda239c8b1805b188a30f49b280d18c063102059c63b0cbe23cc44c80b308765402059c09700b618ec32f88e91166239c8b5801b01a603446888d1b144e345468b91b31f4604cc2358e8f27c2581cb0181a3166a02cc3818d130f021e0c38d81a50b2e0404256853681a310148b591c71a7a348ca2691b30fba04cc07c82010c623ce200dc01b01a209341348c9281a3291400d405b880a113c06280d08037016c00d8c9318ee025c8d9917d1639006e02d8637012e006c8d994e918f9006e04b80e70b2e1984473916b2c3631f41f296070efe064c00d8c672bca180c63c40e7a9d22c8a02dc63b2936197c47488172d2e4dec0b180d1012e016c8d994e90cbe239c8b580971b7a471c3018df280b7016c099872480b753a45c340098cbe23a447382d32916084c403805b0011034e30180968193154c69340c586a20b740b9807b83ce01ea059c0c907cd025e04b835d01b2014419494c5012e0d7406c805106520acc0a980b304661dcc06981e301ce463c99380fb096e211c8ce81fb0e060df41c18457018a08ac3b688e722d6458c8e393dd180103160188c15018a2ff46118c1b177a1f0c1ea811281a700c41648175037607cc10180d282eb00c460a80c517fa308c5d3827127ad02ce04b835d06b20362028c09706ba03640289191022a18bc31382950d750146119822f04fe0d7406c809706b213cc01c877304964c9ca3691c1108e1f94115816302ea030406e87030cc216ac3ff805111ce23a48b588b3118e08d42df86ab037606248e396550a7212bc0d18997180202cc28a85cb07ca1e0c3c085b4849709fc1648661037607cc473916b238e034a119c03b045f263c04b4205a7c23a3ca45962305a5062616980f588d6118c600409786ba0364b0f809701ea08143b9884703c6113c238835107da0e3c44e86bd0311081601d803103e606ec9eb88e711e6458c44c9763056e2f3a0ddc03b006208cc0d540f586ba0364b0f809700760b043b9844f01ea0d441f682052ac20c846068bd3183206ec5d5420586ba0364b0f8097058203d41a88773089e0fb41c794f50d7a08bc74396052b4a1e942a44189822a0fb41a88773089e019cab040f5807600c411981f301ea034e4ef8b9c812f04cc04b80d3264e081422e824b17a6307c2c08188849709a405f8bcc840b303405f8c0681eb03d4611848117a503d622e95e5179e03d45d341f384963022069c133012e034c0f9826913da2e5a0f9ca451755034e5cf89ed1819025e32780d306ba0364227877300561c2c04b813303e64c9c97b8163040a0b441748dd104d23452174c6370eda23cc44c976310ad0b460cd83d7169508161028db7017e36f2102c19b240e45ac473876d040a37ba0f9c64f01a60d7406c844f0ee600ac3858097026607cc1688485003231b461e969f22da5d8a168c2d11b72319c20a8dbc85a35d2463c95e518f90ad664995e518d507ce32780d306ba0364227877300561c2c04b81330bee07cc3b682b5090a31ac2ea8c3e856b36dc6f7819b040b0ad493841f391ce23a4479916b102e226490381f32ec608120f9c1f318cd0b3e22e846317e906be01881ab035e2e9a069c67d0cfe034a036c88100d905e62318178859318ec31c8ba2858746d447442c1807600c40d580c5174e06ec5e740a1913a028210ac7b30725082e10a820a857307143b142b7978e4d945e942b58e3e37ba153d001220a07147df427f8b1a1f4a13bc14b0a9a051213ac6810cfa1e6212cc10726ad092e5fa95e5181908de37a82ac846b471c5fa423397f2579460c422b97f6579460f4229a85a04aa10fc63b0e0d07b68ab8c40835700ec60a41798c6e134a0bbc63b0c6e0084649415782924efc0a640d9841a0182062c03b1811018603b8061018a03646a1844502f2055c0ea8d412bca353a0abc077168a165c0bb8d4727ae239c8b5807701b2350c0bc91c71a8211b403080c50fba13b4a2f8cab188e0324200808702ad05de03b80d91a86271406240d980ee06ac0bb80d8835701dc5a280612dea182c6a4417980ee01843018d4a82ef4f3406241578c263512062c0771a9e03144f68c46818b01dc0628d4300c207f46a4863729d2353a06cca45188d031603b8cef087201dc22e80610c16282c6a44083a6ca1e140d383e880ef018403b869d0106026c06640838106031431d85972932154c67f40c5966204cc9c18b4c81072aa462a80bf010502de1828b4e81070c14627407780c201dc04193c5131e02dc06c93c5131e02dc062869113be35ca062c98f016e1bf2041c0610c1601840418177018a180c0d540c588ba08ac0ab80c51aee57941258d54818b11743b680c502f106ae22e8d7b18a233ec07ad7632e8a03d444741798eda0b4c47981a7035505de11580d881070ddc030407780c2182c03b8177010611740bc89cd162505e6041822b2da1020e4c7822b169235846258d5f0eda032447388e922d6205c11a808303d9))))) (q (q (q (ReplayFast.packedGroup 6 0xec02d8077060a05b405981bb0106080c3d08c0080ef00c401d807681072f945eb808317bd02ce3458094813318e421b96d2812b016c01d8097012a306460681d117e5025602d803b012a2724602409580b6025c01d89c92b822fb203bcc23006200ec5f084a70355016e00480950c7602cc19a84450816123422b80e701d6016c2b8814901fe522a02dc00901660cd4222805b0816123421480e701d60bb41798125040e01dc07d80992a4e025422b863b2ca61cbc29d4125812a00240598335088a102c246842901ce03ac17984570c7609dc0a680ff0ec1039e30980b300120cd432c85a10b0240c2059c009043a0acc1948153024a025431d81f30b02198447488170c16002410e832903d2039c37194c50c0202ca092c0950c7607cc2c0866111d222cc40b860b0012087419481e901ce37846f781eb1bd21b8c311812481cf025431d81f30b0219844739163001208748f780e6843b182c2c0809503e618ec33088e711d245ac40b9205058107d619482b302a507ce2c09745012907be3838d6683d737a42348dee82ef10dca0541258b0e3d0c2559726812b00240f58009279a025205ac61915c9025604a8c7d016a008462540b5801231f419482b302a6272463a4095812a08bc21b8009024a18dc31c80b523461dc40bb8c4e824b002431c83290566054c64680090c720ca41598153086e45a438f80ff2b521d241e78c68816b457c6464095816a049422e80b527ae239c04a91630455025631c858d27ae23cc44c80092caa03fc3a4809529d230dc9728c70816b00240f98c5d03de002405a8c8d18d257943018c8883e7114c075871503ea07be00f806082eb0d1c0ba40c587d603120d5c0310355075631f9600836709fc022418988ba0b420b6c7e50089056601d82c881f711140ea40f383ca0a5a06cc0611a9903460e0823281930d7406c407786ba01da01dc1c1007501fe31b807e813714042a3404f928e002602783050136032402780d10012026c59e8c3f0c76589cb0d8cf88137013c00480d100363424224840b0fba026cbaa904f19460f4468a40ef8b1e5252068c0ef01920342077c00901a2013c205844728a650b400d87dd025e4704a1193d50aae5d5404d8191027a1c0c22b82630b2a32a464d8ca10e42513a068c0090c6e03bc02784492eaa1d7407d80d081df013c224801b27aa5d542378d011a1e0184af289951a16164c2ff8d048193006c097804f0fba111c20586591442184c06440d786d60da43ff40098c260022064c0ef0d3d0026004804f0fba0562048c2c30cbd0026301800880b7102ca29400980b600248e080c10365016e004805b009e50b422385d9019202447018dc5081617c4a298d6c819310f4223942d1b8e381c205834728a60622048c04f28da470410e80910036111ca16840b0fba026ca29819104c6082467080831985016e00d804f088e50b4baa8d811b3e36840418da48013013c22481c10036102c9ea87dd01365d54a298457272a413c73790170c2600241b4836b1f36424caee9187253a1ecc130905f1d96420c3d690288013018402d82b10c761104169865f11ce23a44038817073607bc6c28d831b1205b4004405b98ca317c630808318ad013e17483010496347c31c804f01922cda027c1f305d2092c1808d1f284251b48e08d2102c603041818d1d0c0207cca3691c1043a058ca1094ab03e6035c06082e9009e184c02d40e7a8660a52059c0b31be5013e31c8deb1bde039c23584a727ae0fe46b088e704ba013a02dc639060637746f0805b0b1a26542358e8f1b6603cc6ae430183e6470406081b305d2092c18d8b73063e36d418081f308aa0ba412584971bd21c0cb87430185d2092c5b996771bc61db4b1388e71abe0c046f4431f85d2092c18d831f014a17e418d824b05d22dcc231967707150c7eaf28de885eb10f411082f4863707cc12582e92842006c0978d8d063e36d4301824b05d2378c18d8de4863f51b48e0821d018250846f1840d0c260ecc667855b0e063d0c8e980e486370ba412580831bd10ba6174831f03a310dc0e842e986360c8c05285f904960ba418f843708ba282c696432385d2092c18f843706362cecb198cf71a6611741af8d1306024d4218fc31b05d2092c00d8d07166618e4b68431b8c060c6c2ba81f3063618e48e080c10cc223a445989c107650c6e0f991c128da0874a10801b025e1174174824b10fa341c6968d2f0c6e0d7ca6d8d1307b6103465043038c72161c25588831166231c82d41258c72049202fc3db00bd0ba6305824b08720c0c8af835684970ba4125831b0c16165c330863722fa37ba18dc2e903e623b440a929b1db90ba612582e916f6182c05f8b74860311ac1bd424b8c16092c180831b00360c7c8b5888f2a0210dc68485971e850c7eaa5830086370c0498b88e6861710dc31b89788603092c1748b3d0c6e453c22e801b074e46da125c45d04950bf622f94da85eb0f441b942e9a8de07ca168c46b08ce359a160c06125ba35820d2c58f03490ade6328221186d0a56a748dbc81e71dfc07941f38c1607ca138c2c710ed0496092806084970b1caa6422f886e49a20f9c5810036198c474881703e61ba4a7486e283e708bc33188f3113207ca117c01b045e1ba411fd4e91b2908be33188e722c6006c22e89cd04574f7463241f388ba) (ReplayFast.packedGroup 6 0x1f430a80e10f72146414084d7000a3e4c3c18288809f013c01f405180a200c4062822e80a3014440b88e926e9014601f807f00a2083427980b7003e11bc018809919262eac6388c45022605ac1e98347087a198c474886f06e21eec15b40b7806231f45bd949b1a4d01fe01880c5293a00fc028820d00621b8c03f809989e6083401880c5295a080c586407f8062007c2388b2319262eac2cb807f0f7630da028c031018a197c47488170dc606940288bab012b1d7460f4051938a002201fc0312cd200fc32f88f311320144041c45f2b65014601896690cbe23a440b8051007600c410684f3035d01460189669007e197c474881711ce458c01d936500a2020c04a8b9d15fe090c5fc40958892007c2378009064e5392041c26304b901460189669007e197c47488170076007c0288449010606cc73e87dd07e60c9c195939501f21ab424d868d1e6a3ce406b8ba48107007cbb4800880a300c4b34865f11d2205c47391dd22c609740f785970eba047463a403f806200ec05a80b72cd2197c47488170cb21694309803f00a21b540e84051807600c405a820d192632342d581aa807f00c4642875d1bf100c601880fb00a200c401f80830b0612d42fb812a80a300c401d808322b20144068817316c5020e041917d007e014401880d1060a3652041c03f00a200c4068830516ad00fe02880310076034401f9159010645f401880d100a200ec8ac8b5d049a2cca041cdab02aa091a01fc03f22fa00fc028803101a202fc5ae403f80a200c4068803b0382007c5b18d951b56165c072812f02f21db46c4812d1982099c06087dd00020fcc0fd825f007e0822028c0310582160414e80510106160c018803b0fba2bca041c051024200c42cb80831b7a0f4c04a812b276a17dc6f740959b7a00c4068819f0cc623ac03e81ce81070484041812b006200ec00f84731a4e4704a5580c101be08ac0ed84a28107165c018866311d601f4476890b0076007c090847301a204bc0ce84f123822bcc66b80c10a6609441fb942508010146018803b28de01440188b7b16de4ed41828b8c80a3020c3458b7a806300c48be8050806300c4328809900a2115404a8c0d043a07fa04ac09900a204c404a80f5071504c604c8131012b18dc04a413180a2026400f8121006203945e98597012e2fcc21e812f0ca2198447488d50716105c0968bc104422f9c166412d91da242c473916b003e11bc19583ef04a20a9419c86ed0f3a0582072c0f108e6032e38a91c8806302640288121006204ac60c86390b1e1984473916b238e3004479889911da242c40a88e911aa025c0f1801f08aa07c45e9812f2ec6303404b8bf3087a032c2c7801f0e12083c09681310e8a03943a082af01fe01e43768bc10e324d9c33a41f18c722fcc0f8822f1819026613f805122fa026431c800908a20d5c0fe81f31bd20876060821c8133154cb688098846737a46de858f04b502661068009003e0e2c2c181072e3e1064231950311ce02642898de91b960c9c5174099a3ba09dc4434051810602640288b0d060a02fc583405181322c34580805100bb09a457c405181322c040288b0d003e11cc58281b30c72017210fd5e516c9026600f80090ce6026427a847316c627245ad4099803e002431584730132087c3058009003e11cc3618098843f002400f862b08e61aba04ccb7b0cee02645c3420d8012016c27941ef9bc6090c63b41a580761d94649864f089208c407741898a8631f2077c16b0529018603b806116f503262fb8c22816f2e343ae8b22816b02d403b8bab1832069458640b58c7618e4646406180ee31f4b358de90c7603bc3464021860a303200fc381016e016c00f8be500c200843b28c548043007c05b805b17ca018411982c11acd007e10f8021003e02dc05a80772c4a455c62240b588ce0314386401f804202dc119801f0e4607bc2c080b4818b18ec31b8c92816f0324062917d016d03161068061016e092c6bb80c509e633fc21e838922e20b1a062c20d018a02dc1258d770b2e062431d8c5505862f9425a82c7860a359a0c4c20d016e092c6bb83050311092e030863703120b1c279800917ca4ed412542c78b2e18dc33088e722d606248e3824b8d16356a106c24b016f03141068b55058e13cc59887910c6e09a405b42c780c21e4431b8b0f169e0b0c57d872b016f02dc5a442c387460022118c7570fba1f32062c5eb01890626030818914ce359a062c0c516aa27245a640c5806208042338231018a1e6c3d082d3034e1a2c5b7423184622e1cae08b5a846318e42538b630cee0baa062cb7b16e6129c5a4407b88960fac03d80c506a24bac16e823085830f7421b8297858e52da14ac6370eda16ac73d418f87ba063a13fd159001109de2ed856a84c7319c36a8db480732e7c36a8c04806300c401c800884c300245e4949b173d09763538b7483db07b4628424b85f655e2119d42d00ed01460288afc84570afc1ae83430eea335a10ec45d1f91081eac1954b1b79080e88a92dd1a7107ce326952c83a3380c0e88df683d7118c26241d18b261d2a0ddd1571ac106ae31b85870956197447488c70b7e16f41b7900f2692414a0b6c4c70fa2054e0b3816b18ed01c60388144824b18742b440fba8de00ea073c30518f902ce38a9314812b0c1460f4083a8de01de04a9429012a)) (q (ReplayFast.packedGroup 6 0x2de42eb81e30cae041cad183610e061444a369421108e18cc9088eda806300940049551172500960048df4803f1f6c08c401b8c22002400d801f01b22d4c010c0090159007e00d8377001206845b0401b8036007c3088009086e54545a9401f8c22006c00f80090f86116c32984372c6651540be893312764704a368b6d113203040b883f902ee488c5968025168203740d6825700420f1c3c9811880430fe4a3f401f8036002421b96331725006e308801f00360024223973b00122d4c3ee936b10622db200fc01b0042007a012c8d5021100868ac833f02361cbc38f8f69020e1cbc5a4871f2891007e00d861100121f0c6f38b791aca11aca10946d28aa16446f68163126624e49e185ab0c7a231c44287030a4e157200dc01b003e45645bd8d67020a0cfc08d872f2ac9007e00d94210236359c6f78de907121cbc39185ab0c7a144c34b8e411111006e30880092e762e4a004c0090036263c012803113ba002404b820d004a18ec910881708d6579400d801f0c6a016c010821f1b6a57cc2cb840502c61f5cb29871901fe00ea018c0090036263c00f80310012006c04b8025041a579401c846b00b600846348b17139e18e410b858d07ca488447396b92a42595423f87830f02231c8b587190e3603fc0818101079a581c0d185dd0076058c0bf8565056900ee004801b012e1dccabf805b003e3f2cb9680d3036a01a497340218012025c00d8021003d00e631a802118cd0096004801b131e009431d8009012e083402d801b003e18d4010803904662dea01cc009012e016c50489df170d00960048097041a006c018801f004231c48e3916b11ce263c9eb8c8c804303cc03d4009801227b4012400980720094010801f0012016c5f9832f0c765af473e8d88807300e4012863b0042121411f40398042002402d802500a236542428bf2804b00840188009003e0094a148c58804b0084018801f001201dc0fa8270801300241828024801300e40128021001200fc027949b007658944ee8d02807700ec028c9dd17d1013e31d80210d222d5a01fc63b16c62fcc2cb803b292e5894687400980720094010800911ee239c4748817007e013c8ee9163041a002431d80212c4a165c4ee811d1b19013e01080250072002447b88e9102e00fc4ee8b56807f2d8c6ca959b2c4a369201cc025060a00c40108c6518b2117c58a80250a5610e461d96250076182c5cd4025870200845b18597006203146328dab004a2fcc01d8663292e23a468788c709e6468c3ab81d4804b00c4062802118ca36ac004820d11ee16ac4748817118e00948d187150eae16f42548039138a365201cc9cd2cf6106406092ef0a22472a012c0310042319447b88e91166205c4738b6301fa3692010c3810042009402d80390c7610fc3ae80910cbe059c4738c01183e45ac8e380c88073016c0188bab18e220d490340218702009401c803f00ee007c0fa805b0eca23dc5e988f311325d8c010403f8c76213402d809480730094018803901ce00c400f807703ea311421e805b17560f7414b40398062007c012803921c631f201cc031018a016c0c78baa804b00941828051007e00c401c804f0c76197c4748817295a01844ee826080c318ec32f88e9102e52b4479889915f20434580404f807e45f4027403980a200fc01280312c4a00ec0ac80610cbe23a440b807f13ba00e203fc03b0062056432f88f31132020c5804061806200ec0ac80bf173d013e0188b0f017e2c6201fc025060a0094027803f00c218ec03f80b70996026454e8bd3050a346a04cc63b161a0a145b74061801223dc47488f3102e226418280312c4a01840768dcb2b362dba01fc04f004a014406580990062007c01f87650169032e03f80b71412121458640998eca2c34a4d8bd280ff00c43b29625016901463058024809f009418280310c162eac0c48b22807f112404c4025807e00c4028804f00fe083406f8025086e032cb7b82fd112e268458740cb87ba1512012c051007e013c03f80df0062032c31b8b0f18d6119401240cb806200fc028804f00fe08340c580df09e6193c32f88e722c6032c06880d7286631aa06bc449007e014432f88eb00fa23a443788e722c600c4027807f01be13cc327801f02d6035c14087dd26be1f346158183184d035ea198b1681a300c4768815307a6298a065c65f11d221bc018801f173a2e7c5cb84490fba4d7c3e68b950eae0bd203fc07f08be27340be8031061631aa03fc01f00fe18ec3b2875d11ee239c4749163102e4d943468db717f60304065800880ff193c01880d711ce23a48b1807f118e042c9b28b9d089231ac31b80d081af00c43b689e7163901fe004803122c62714085404f80a200c4027820d01be035c03f40df89e60834018863b0cbe23a440b94ad2d5e4b7424c949b179901fe018807f0d161ba203fc04f00a2197c03f868b0cbe23ac03e820d0062007c5cf8153050211ac1028251185901fe474881700621a2c12e404f80a2013c21b807e81af02fc31b8b0f05422e9205fc45f14cd01fe22f803112f214ac587404f807e013c03f87650eba2c1c603949b017e2f3203fc031009e062c028803f0d1601fa068c231235102fe224801f01330acc1939409030901fe2eb87c30062196437489d7173e2c6463b865f02a603bc2d588e911d63e6c3ad875910da) (ReplayFast.packedGroup 6 0x3560dc812925963df2061c31901860c72059d0e90e6e43aa049c647008102360b6815318b1016e78987351e29016625c90a50df1014e0b480e4809f18f4565402f8082013c01780b306520cd40b9845d07c218342fd8a1d144a02240ce958724f5013e302833301664f6c02d94190fb6062c28e40358b3a013a017c3290e5e024c19982bf0242416473180d501b6412401a9073028604ec2cf8ec51eb25b74029906709ba00bc812943f00e60ee41de828d05aa49bc0464035a092398c1998329057e048401a8ec509ce00bc8128e8b287e01cc1dc83bd051a419c16a926f00b202369179012805f00bc15f805704e6023491788012026476417182e51e5a487c8424035824200d206dc0d501260ca4397905927b6016c15f8121023e41cc06d8035827a04dc01a40db86521cbc02d93db0126035408f905920e63b14273860501b63e5c30685fb0225047e1e6872f0286167c267817701b618142fd8f97022713ec09440db94f613ec1f685f30e01035604983290e5e416405982bf1faa035406d904881ab04840e38ec5028604f409b9073006b3cb47ac80350a5a02bc06a880b113e24b483e84d10225036e194872f0f7a423a04ac4fd2575024e30686050126010c25d927f2345024e0c7817f01664f6c02d83330652181499e80db01d619140b581470f72024c25f93f50cfa4acc1cb811f264a584c3de9585031a1fc404a418f82fe0ccc19492af0c1a063c335860501b603ac0a380931c364fd4959418f86664abc0bf83290c0a05ac06dc4bb2696036a0bfc60502fe16742cf805b097617ec34a417f8b3e167499c866d23f2050c05993db00b60ccc1948605097212ec24180030cfa002c132817f0415061630684b8808f173c02340959f0a3e4c4b48e951f0e025413c40b380b601142ce8185016506360a393251d050616194805b030a01142ce80eb03131814306922901b612fa0c2c05b008a167402d80450e264c5435f91a283071a541e4417f83161ef4494851c82fb3f4c0be8ec2824b4b34092417d83863e520bcce9b1d3e1394750417789921efcb9f416b8b3a03ac0a3809302d505ce38f87231acd05c631292c682d719143b585590c524fda098c64710a904b62238238823b1e1404140e1947e5512069c32101a645f459940d384a257b4196851f063a10b438c959721ae0f3439840cda83252240c640bb817610ca050c0d3014218445cb40a181a617ec620819d057a3112031c3dd02d62012015d17d01c1001e0b2815502e200ac003832f018a018c14380cd2c3602dc09883d9021211bc221835101420e3a066c32f064e0364062802b000e03340768221023a1224854411d805611bca3240cd8fba110c01592d480c70cbc193870300c604b2015c32f064e122c01c80d9000e0ffc01c80c501da08841f9840b01e202dc064816703be3e12003c32f064e11bc003848b090e0e1401c80c500560a1c3e5943b0d7a3b4c15d81be80571c0c015400782ca0c9c066937f28760cbc003802b825a11240154007819a0cbc07680c5064e4dfc981937926e650ec07188a1060e001c8858fc306da4512003ce5f0912047400381e1016d033619380cc82e301040b8415582aa0cdc1958171820a05963ee803882c31844022415586560cdc0aa8b550e3e2d543ef84492ca22d1c12485fb04010556195833702361cbca2396b70fbe11240aa80c702c2078c9b8938f01820b7cb28835b0866115cade4161ae263152063d4470e06110406395bd1dba105c3fd4159818e57620aac33706620cac59884490fbe511c67f872f0b0a1c7c516811b08d605547b98cf70b3247f467a8f7101621bcc7bb84e92541055667f8f6f166104c607683df018904be4b48ea703923df2096d44702021c2406c41259c8638540e18e4681e303b408480f1020a4704060946d02c6194cb4a87dd0e861c0c9c880c5287a0362078d1c10182194c08480ed068e118c07880c52c5a036421e96950e064d543e180b481e34704060946d02c60424076834707a2049406c801b01e202dc080819b02ca21e43fc85a8824b10f4158822110b60b2a08ec11d091640d208ed0471d8607247ca4119899a23ec17041138ac2419a004c00929a501160048044821700240ee410980122db2082c00916a5040e0048b78820300245c240fd8012370207dc009171503e60048c1c81e7002460540ef8012377a076c00916c1039e0048bf081cb00246d440e1801236c206fc009184903760048ba881b300245a040d780122efa069c009188503460048c828197002463140c980122c82062c009165902fe0048cd8816f002458540b580122e4a056c0091bf9027e0048b7e813300246b44097801234a204acf911f26137c7c740919f623ee426d8fb481071f6449a89370fee1fe409285e080ff15f4350407b8f0a0f647f6401f8c8e007a03bc00916f22db41e78b6080d3048400d40618d6e0a6a020c0090081016e004861100810146af68148809f19144a5403b8c7e1b4a018c0091bbe2dfc6148dfc8037006c301812a80370ddc30880090036570c5b0401b8062586c00d40398012027a018c031007200ecaa8800902fa2db201dc031007210dc00d83f90076117c17b9350807f117c141403b803600c401c847322fa002422f8b852c320e1c49d80ff1132086c4a78b2c807300c4004846b0ca6))) (q (q (ReplayFast.packedGroup 6 0x6a078c0410fc2191c3028449015a17ec3458611031601140dc8f3b028639340484051808a03ac2ce802f00a1021e0438097140903be43488b90add02160428ea681db008441040e59d164e14a93801a81c35acc8364059805e0162003c6ef000d03762748006810f021c00340818102001a06dc57d000d0366273800681ab139400340d389c6001a068c4e1000d033626f80068197137400340c989b6001a060c4d9000d02fe275800680f7067c03d40bba882081a05bc43d0e4d02d601d84c68167007c1f8404783ae011a056d4190031028e69a8e0d04d237aa04fd33d0035026619d802f0681024e252945d0149023630286690cca4d0a042c085000d020e2fd808d012611949b8804501d204ac3c2860d000e15f438f84c30105025e2bf80068127024c9b8804501d216145864093811a0e6407a804522b22f4c9b880e9161a1924223938f03c6511c3ef96b728d6506c1ad812b0372041c0d384c51fc23d1c5f2831101750236046812d1801023638f9371008a03a422387e127662bfc235858505b624ba044d2510166494439c873b21dd01d638f872316a9007e020801f0cda00bc81e40678bf6010202cc0750f1900fe0ce8a24803f114c0498e4d008250643ed855f27b61844259804508a617ec9f69309003e00bc02c87b3005e4f6c0c281c1031600fc8f1860d000e4aec03380ca807f07040c5803f0c1a001a02cc04101261bcc2fd94190fb6184430680450316001c02c803f00ff4aec08c40778b12001a01fc03f047a1624bad40679db21fc200cc0410031018e2fd8d2e80bf001c373905e809f130c003403b83820232018c16702d23422010c089000d006e287807f000d006601080138036040c05a803101b210e4009801907da0d4401d844d03c6194c8e0877322ba03041c796110e061af442c8105022a11c444e80668063004c00c83ed06a200ec226865323821dccafb915c80330424009803b0ca6006c8c680b70032040a00dc03b1552004e009810301da00ec00d80b707ba10dca5b888f22c6500405a40138d1601da003c03100263784009803101de001ca0c804f0da220a48b5805f180632fca41405f8062004c30880ee809f00c4009860501dd004e02f804f000e018c00987df08920c140c593b30bf60352009c063009e2fac027800701a2004c96e8305181d018e098805e8027025c414916b0026581c031868b2595018e02780631822510458140978bf6017a031c05f009e0c949028bda809f184402f40078146018c027942d013e0084085844722b2025c05695e30132001c3a181f9044202fa051c063025a013c3f085fb002603241148785000a092450e846f0679018e027946f006237848be8b70809f013c01880ef00bf01040b2809e809f1f6c02785d129564704a369485284600c4a0c86110f6e1eccb2e837f0b8a03dc05193a524de02ac1568ccc809f508c9ed94850d721c5c37f875728da058ca558455006252242fd8611008a033402f87551bb2376c6ee8457009d017e2239393025a03c2018c06300be117c01880d127fa258a018c0d322fa45640188269167100c6ae380d100c651bc01840d38062018e020810b2b8202b2018c16108ea0b14018405f8bf6004a018c60528321f6c6cc8d8b01c2034401882691a0900c69ed8e7500be00c46cb405fa8322d62009c0ad00260344a44801301a2034c6088dfb1bf202b4a0c8d9d00c64ed46f0812d0191004e0698c111bf602b432394190fb636740b3843f01b637e431f92ad10660444417882d102e1d5c064885d00fa21c444896b727da004c3e68de11a561c0c21083dd06ce1f1c02f81931ad6598c66d40db8c0a02b2069c6110159005626686890d0e0052065c17901963ec42758fb2819713a42738fb8802b47c400a801714b902464b482b9025d01a60ce819b198d00fe01f809080a733041ee8cd68013002406e80e702de03e2004c00900a6032a01fc03f1f6e13647d9403f89be13947d7403188ba00c402280692b6e0342018c03f0062506423a81211b3a1cac2fd80a4807f02b4018d5e308ba56dc068845503c6048400c80c900620f741f0810b2832351465b803f2c72034a018c45d08ea048423f888f22d649ec05285fb024200c201fc59108ba048415f84390e125d8c01f9171125e224407f871911aa4d9c157820e81a303443028611174203442fd8c812832316c63f80db00c631ca06dc0d12832062c5d085fb0d160352064c0e51b66036c06440e581fa03943088bf7064a17ec078c1b925961cbc50e8fd481cb2d9c8be8dc281b7184407e40c997ee03f406483dd01b5032607e80c901b750646bf40c997ee03f421b97510bf636fa062c5f3097501de078803b8076040424f8077020a001c25e4077816a0324ae38102807702d406d80c9018a03b421f803b020a457c081868b138a0424abd80d8807703b405a82f901ca040c08f962501f601dc01d40e5800e155a01fc475007d03164c7813301b209a4081407781da040c1ed80c500ed036e0728113020202dc06480db089204cc18287dd0d1603b407d970503ee042206dc103019202dc06d811f81b209a405a40db938a263cb12810301da036c07d4113819202dc08981032b8e02d2062d6390189044e32087dd0d1604249038837102e4dec9cf80d901da0ffcafc40e588d602d206dc63f0459) (ReplayFast.packedGroup 6 0x39e019802f03763482029c0530bae037c04e804100120674019802f1a4e31f422095390c0a37ba029c09d01ce0024019802f07be014c1968d6722ae349a073c0331b2902762eb80df001200bcb4f80870139037e020800903821f6ca44946f23825aeca368191096e050409e85c509aa1ecc00d40b58c0a0102004c0410c220022058c3630625002606f80410162167401986050c1a00340738009015a0cb405a818b17b21c8439780db1f79039ea3780b081bf003401780b128de035e043915e818f031c06080d11df9031e78180d9222502f637283c6817744cc06c8f0c8167035406e8f068163058402040a79d96417c065906c813b45ac4479500809f013c8974087887610e4050403180620282032c065010e41540609062810f035406690508107440c87d80c921fd01fe020801280f3437486f80cb1dcd01968309053019241ba02ecf0b019644a202cc0a7008205940094039809e41b2006c00d17a6007c02c4035809e178a006c04501be0164a37859d006a2f940068c0d015a00242fd8bf3065a308cb248c010c0a0fdc04e818b007201fc06d804f1f69016602e80de806b003423d8c0c801b037c0068bd3006a1f7c39787a300f243cc0198b0c806b00345e980df00f20c94586400d81be01140418be50e5e00340198331161a046c5e092570b32021a006c04501061cbc22280df01621674075814d02ae0524032801d006a003402c4035808a020c39780b101be1674075814902ae02f401a814d00ca02cc0558505053102ce3f080de8163035c5f2408387c6037a03cc0df0106031c5d5406d84d22e7a02ec0b305f2011425980a70fb64bc400480ad01ce03fc44093e9048201b4a7385fb014a02c421a8455030e01742c282cf01764a848b58079111e03c41e680f3061a478c11b804f205d03ce1e6826b05520a8c37a901d062a013c7c79067203e40347e686cf024503c61678477181a2fa409a8bf48163029c02280e727d202b400480b300da1f6c97884b3048203fc9f580b10de6095402e8585059e4a8403c87b7055101b63ed83f704a211c407885fb00d903c61e083c708421e4c05840e7814e01143ed84b324860176580805d1619038620f92908167011425980a7067e02cc39780d784b2046cab240b397ca2f641348bc2814f1f6c004844924924d7cb15872f02aa046c12c87231ef500e660f816f1755002602280ad01c200242598039178a029c019808317e62bf40ac8b9a814f02b40228009096600e45e28be90872457c5f94039808a002425980e100722eb40538bb506861814a378bbb172a2f0496e882b0219029e0228009096600e45d680e10066020c57b8bc102b22e5201cc045007200243ed80e10066112432784b30b9900e60228009096603841a1946f00720f6c21b8605234e307c0538baa8073011400480e109660d0ca3787db015a193c9238bc90442181405a818b1f41002607080ad008a010400980e701ae00e43ee80f306860f6c8d1962501661ec400495a681c302b407080410026039c06b80390fba037c4b280f281c3011405687db09664bc411d80f1079a03d407b80e101f22fcc1478bc481f301142598437079a49048d38bd281ef284407840f581e2284402284b3175a0f345da828f178103c607880450fb64bc405684b30476402486d827b04da43b485c86dd133903c60788bb5015a2ec402284b3175a10f48af8bc081e301142598bad015a2ec43ed84491cfa123c5d98bc108de55ec5d740e1976a2f249208be8804b45f401240b981720382077c2ab055a23ec99e80e581ca03ba04fc2ab055a23ec04f40ef9d763b040648ebc81cb039482a80cb20c5039606980dd20a103862a08520819f180c1d840b7801612fa03dd07920be035406080e12105018e8248ec5038e3f52019c02f066e01ec020860d0bf60cbc39780ad288e1c0c302868b019e00cc05b872301b6043c07280ef0b52573430f9363194a018c00382450b3a000486286dd226903be461883f240903962d581a7009e1254ad640b7816e343c4188d0a816f036c391829303d6218c65e8909000e1cfa019c72300663614680810f01b6013c07782928067036c0878033193e345c003804f0e7e243c2b74033821e119c158843d052621ac43288690c3e146428d88d504261fac45c9427016e0b341a583490ade00cc66382230361033e017833700825adc9bf832f0e5e01ec06787231a2a33146c180db021e08847b1813b201d033e07280cf1062369a072ce0d03d634e2067c721019e328c0ba8d34819f17c43cb8ce280f7033c0208337065e00bc03d8cb519fe315430296b7015a17ec3458d770eae353c6bd8d5b0c7e05bc2d582f527e61702067c0410c1a0cdc017942d088e4dbc9c785fb027a050499c80f480f70394020860d065e01ec2fd868b08d631440678c4881cb0104306832f005e17ec345846b19f633c4067c0db009e1c7c08e407b866e0cbc02080cf01ca02b4345807b0b3a32b46a38d530c22072c022407bad6e1dbc34585fb0892191c3f0861102e206e40c48e4d0f3e476c6b78cad1aa601ec02240e58082183419b832f005e04f40a085fb0c0a191c22496b7288e02b43458e4d0eae1ecc9bf830901ca3a0c6588caf106632aa067c0410c1a0cdc017852300ee033c078813d028217ec302934b01eb511ca659189099a)) (q (ReplayFast.packedGroup 6 0x4442992791cbe007489980671526173c7ba8fc1024e022a030c061011b014488e8079816a5aca038d0570962031400591eb0cfa03e425c40618d6a5acc482800b01f212fa028c05100ab3be405a807080a302fc028805500c212c472f801d00ce173c7dd81c32dba3ffa030c055017e397c2f78061003a41c2030d33902f9015605f8e5f00c2007403580710bae03e42f685ef267a421c7ff900f2d52479402a86a304fa430c1d48011109e21448fa881f044e0efc0d4835d1f76053c4fc407180fe019e8f88067099901ae07a80f7020647c4033c67d016d018602280f7019d007606180fb0a7a007431985e7002f47c426680172ccd014605f911701ae448a025c04b019a03547d7404b9f6e03047d9403b81623a7a01ac019023500c606980cd1d3d007e89680bf1e05007607980fb1089006603f806d01e2014403392a30172002400c8101003a04e414880e10e5d007603380b9021207ec9e680f100a24a8c0048145003a1efc025401d862e1cba00cc019015a062a00cc0f100ce006407684b900e2007409180f100a2019c36b806100750076033800700a203b405c8009003e00740a282531c9e030c07d87bf0c661a3c046401d80ce03b40048e4f0039007e078805100ce1b5c00c801f01da12e405c800900d600d403082f10a1600c406b8f9a80d71efc048406781ae019c00480f101da006425c807921e6437c09c85671ed9019e02880b90012134427b814480a3035c028800921d9014607880ed003212e4004806701d60144092401f81da007c947406780d603c400480d700e2019a035c00900d6035c090406b8012035c8784019801246ec06b8019024219f407881292286450410c806b019644b409c85671ef104a600491bb01ae0064090867d01e243c410c812580d6019a090d0ed0e6a43ca00cc6b101ae1acc00c411f83160242038c0b901e201c2035c0b901e201aa05cc0fb018603c409080b90d0e047c05a84cc823f035c09f811f01e2029a065c0cb225a444c06e8f02824302d4090811f027e03c4b59812381ae029a090c1210c5e047c09f80f101ca4cec26691f10d12005c03f85b28197032c06480d31df9023603f80b50c5e02342f48090824318cc06b8e6c823f03b4078800911c64d2c8fc8049061219fc07980b901f6172431981e3084a10c4a7582ef2d49032e78880cb224104767fb80c12001046e06d907882330494022411382263ee208acead1d52035475741139f6a03247d84111801249f4112814a821f431c7ba82ff227d04362bc884f049d042e04381e72349006696d80188043008400c41099246006200ec01d003102360468018818b031400c4107a71e0062082d6b70031040e307801882034dbc00c40ff8caa006207ec667003103ee332801881f317cc00c40f78c0e006207ac5fd003103ce321801881e3167c00c40ed8b3a0062075c7db003103a6337801881af19b400c40c38cd20062050c6490031021e322801880db184400c4051803e532a003c01901d60c9400c8007001a01142ce800900a202848b4808700d9028600c8007001201142ce800d014245a4043c0e9290d001e00c80eb064a0024063800d01d6007c0f4808701ae2ed406d871f000e245a043c46b010e0af49ee9169032624e407f883d01da11c41878251018503b600c85fb01d9021e04380190e3e0af48b482692b52064c07f83cd2b122f1caf285fb179d0146028801881db08d460440eb8f461cbc004903681bf1f8400c40d981be036478480d51e1d036606e80d9226d037e88f8efb017e4462063c60d003102d62fd80188087010c00d40a3833a029204cc9a3003101de7f88ff901923ff2009c09700ee004a03fc605003101c6370806ba3d60024035807080871ee40194019803201fa015d66f004b0024021809880330594012845d149e0064015404b85460aac0259474811346ec0444033818e00ca009c0a3002602d41828449170e2e0406f8b690bf608040c0804528c211bc4188b4c81bf1a2c05acb872b822dca051c0ad16b50266024814c80fb584c94c4067a1be032486e405d801202aa020d5e9147500b60169070803b17ec332866922a600740af8822806b00d43dc9088806b13e4284905720f60324832403380ba446a017c695123d00b601680c101a23be2016d11101b23c02010c02103c651b43ed96bb0322508c3b4802d0119008630680090fb6036c8734009816a02b403380df00ce00d4019802f0132021c01080ad08ba028c0338035001200bc956863f102e08b44488d0b021a36ba010c02f00ce00d4010832d03d9008604c803500ce117401780870012010461983e108ee224c03e860d004202b40cb81d2813300d4033803318f200d401780670066348c6f58009146620a48b58441008218346f992071b720264196847119a603b41e683df1286364204cc0991ac60fdc15887210d49039e75d80d51d8102c675080cd1d390276058809d01b2035477740b1a1f63bb406e9102813b3ba405f90fc80a73ff406c8ff2806b02b401a403b8f7e085201ac0b500a602742eb80df00820024019802f0076183401a832d01ce16ac23587c3033a32fc57688371072231c03e87f7039a178c06585bf04de18fc0508c590162312a01ac033001200ec235819d15da03ac2d58009033a32fc41c87f7006903ae6c783df19a1) (q (ReplayFast.packedGroup 6 0x540f381e303ca0464b098026800b00043d5800500321ef406380b500da001c00480a9081200ac0524009800e00043d58005018600643de87bf018e02d403f80e5043200ac0494007800202d403681b907e6006405a80a5018e00043de80388003031c007800701ae004402f8007001202d4063800f0022007400d85410026000400c80a501ae01b403f88fb012a5b748f88a930dca584c1e38005012200f4006401d9cba394c06480dd1cae025470a401b8022002400380fb01ae021c00780c7016a01fc319801700bd004e004800701ae51aa008c7a9016a031c00396b30002006405280d7001e01b400280a7005e00aa003c007018e02d43dc800f00f5001e00780c70022006cb6e8049003a031c05a800f0022006c47d80130552002403f82ab074a01b400380010092006c47d809d0dca03641e383a124322f1c20e8bf48027003c00880c7009201b400080b5000e029400d88fb0026069c05e8bb28027001c06380b5001e004400d88fb0012000403f8ed91d060e941a14007818e02d4007801100da01fc016804f000e00740244011801e031c05a809500c9002600780c7016a01b402280130046007c00480c30022025400ec09d038e039c75f4009802602d404a800901f6008c00f801300da011406380b500fe005472881c71c29002600980c7016a1b940108023003e031c05a801311f601b4022800f000201fc00e80a3001200b476c804a8047031cb6e80128023031c05a801311f249f4036807f0142030cb0981110021007e05a801f018e5acc009402180a2004a00fc013001e031c05a807f003a012407d80c31c8e005200ec013016a0252009c0c7001e00740208013003e1ee401f4013803e031c00780410f7200cc00f806d008a00843dc8041003a031c03f803500fa004c153402180da011400080b5033a0084052401f8082003c0638064803b010403680c7016a0074017800f018e01943dc80c7006900760638043001f00dc0118001018e02d4036807f003e006406b801d014a0094014800f0f520014015c1991fb500a60228a710121003e00f80c301f6035c01b80b500fe14f43198029001e16cc3a9874f0f8100a600f807f018e035c97884be804b030c07d8695097e12ec340853d011d007e012801e801b00343c28afe804b031c03f817a803f01b40008025016a02940638037004601fc99e802b0f721e9407e87af0052011c34a81b9003e247c0188393097e12ec24982a901de1264340833f02ba0ef42f482d7021600ec7494029800a00a42ef80db20c100ae0008025016a029401180c7007100a67e68fd1019a3f3a012c009018e01fc01293f5005200ac0444037806e01b417380c700fe4cf405a81b9084a10bc1c68e471c8639245258e50806f0794215842f016a01b402681b700e600dc1e1404d885610bc1e280378f4a39b2011c0b500fe031c0334001818e02d403f803700ce014c06f805d0046015400080c7009a0122029c03700a302d406396b2809b00dc06f805d00460154000806d016a0164063807f020a02b43d9809d038a071c0268f811d360354750404d8b8a47c201bc0df00ba008c00080c70066037c02e802300aa01b402c80370a06082a01bc0c700fe4cf406f805d00460154000806d016a016401b804d230e12fc3e080510bb209d2028c18b2466110ca09404b80920f1c034403f823a3fea011d4050096031c03680a900aa000405a805900fe0a7c056803f00a60254011403f814200fa025c06d01be015406380510151008e0c5804b004612640e2809700ed0146055828b00a1015603680b50d1606e2000c4490002037c05a806d276606e2020c0190131000606f806d00b2031c03f800101560064237832b286212440548443023d0006000879f020900fe08384470b8a0102000c01900da02d402c80c700021cbc031803f010a01d2000c72f0032031c2d180df015601b405a80a9053e0a2c04a86eb0001014e06f80b500fe48a493f86810cfa1e643e04051832a594201dc06f022d00de01880371f02070c0e480d11fcd00de01880371f02071475780cd1d5500c601d80311f6e03447dc401f81d6007a008c0450026004475f401f809e5b74957801e806300ec01880bf1f69013e02781d9030617bc032404b8096044a027d6dd0035012608a805301ba02fc7f8401f809e007c02480d11e21013e89c912901a63c2a024c0cd003d00de7768eeb019a3bba011c0830046030406a9100805b0064004809e8053006401284be804743f406690f880233e440e49042800700a40088023005a01fc00180872cde01242ac80e90f7200a6011801100523c0478380cd1e1900a601480bf01a244aa014d13301a6449a011c0110186035c00c80b5009e024a00ec0c301f64ce402685cf0a9614f404d86330d0200740ad80f50b650076026815b11de5a22008c079002200740118f0d01ae016c05a92bc8047037483d401d80f2004405980ba802301c4028805523ca023403090c70422015c008826b0102008c07190e9267a00dcb6480f91f823cf4266936d15264af437286c520063dd4087908707520544057810c802347948638e5f00d65b740de9003210e0ea4008884f10a247d440f801d0bae03fc2f380f9077e0b6499e8fc11e7a42ac96480290d3619f411391eb06ba171200ec1bd210e479486396dd2006) (ReplayFast.packedGroup 2 0x300021ef43df80c7016a01fc00290792106035405f905f08223b2a002c00300021ef43df80c720f2420c066906c800700043de87bf018e02d40028095257a001c00186c9211d001e03f806d016a031c07d80c3000a000404a800723e2002c266867d097e005c3df853f003a18ca003d1f10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32731 : (runProg 6 (evenMask 217) (s32731,get4 s32731 0) p32731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h64 h79 h80 h103 h108 h120 h124 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7376 u64 64),(R u1 Z3 1)⟩,⟨Z722,Z4260,Z722,Z722⟩,⟨Z1453,(R Z5001 u127 127),Z1453,Z1453⟩,⟨(R u108 Z2277 108),Z5797,(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨Z157,Z3585,(R (R Z7477 u16 16) u80 80),Z157⟩,⟨Z1016,Z4475,Z1016,Z1016⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5151,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6498,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3797,Z7699,(R u15 Z302 15)⟩,⟨(R Z1170 u24 24),Z4740,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z1855 108),Z5431,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2719 113),Z6851,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z4050,Z502,Z502⟩,⟨Z1344,Z4869,Z1344,Z1344⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5589,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3011,Z7180,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,(R (R Z7415 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z894,Z4316,Z894,Z894⟩,⟨(R u93 Z1485 93),Z5042,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6006,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩⟩,⟨⟨Z188,Z3639,(R Z7506 u24 24),Z188⟩,⟨Z1035,Z4531,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5318,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6758,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z353,Z3854,(R Z7758 u64 64),Z353⟩,⟨Z1199,Z4763,Z1199,Z1199⟩,⟨(R Z1920 u103 103),Z5457,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2796 56),(R (R Z6932 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u15 Z524 15),Z4080,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1370,Z4911,Z1370,Z1370⟩,⟨(R (R Z2077 u103 103) u120 120),Z5619,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3082 124),(R Z7214 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R (R Z7435 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z934,(R Z4366 u127 127),Z934,Z934⟩,⟨(R u29 Z1508 29),Z5096,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6155,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3686,(R Z7587 u64 64),Z247⟩,⟨Z1101,(R Z4586 u127 127),Z1101,Z1101⟩,⟨Z1763,(R Z5351 u127 127),Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z395,Z3975,(R Z7836 u64 64),Z395⟩,⟨(R Z1252 u120 120),Z4808,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1954,Z5509,Z1954,Z1954⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7041 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,⟨Z1407,(R Z4951 u127 127),Z1407,Z1407⟩,⟨(R Z2159 u44 44),Z5667,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3100 124),Z7278,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3534,(R (R Z7453 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z983,Z4427,Z983,Z983⟩,⟨(R u29 Z1564 29),Z5121,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6331 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z284,Z3739,(R Z7661 u24 24),Z284⟩,⟨Z1132,(R Z4670 u127 127),Z1132,Z1132⟩,⟨Z1825,(R Z5389 u127 127),Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R Z6817 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z4007,Z455,Z455⟩,⟨Z1310,Z4833,Z1310,Z1310⟩,⟨(R u39 Z1984 39),Z5535,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7083 u24 24),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4151,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1430,Z4973,Z1430,Z1430⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5716 u127 127),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u124 Z3309 124),(R Z7335 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u1 Z18 1)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4266,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u124 Z1457 124),Z5006,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z5810 u127 127),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z161,Z3595,(R (R (R Z7482 u16 16) u64 64) u80 80),Z161⟩,⟨Z1020,Z4496,Z1020,Z1020⟩,⟨Z1647,Z5159,Z1647,Z1647⟩,⟨(R u113 Z2512 113),Z6578,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3826,(R Z7722 u64 64),(R u39 Z310 39)⟩,⟨Z1177,Z4745,Z1177,Z1177⟩,⟨(R u108 Z1862 108),Z5436,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2750 56),Z6861,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z507,Z4063,Z507,Z507⟩,⟨Z1350,Z4883,Z1350,Z1350⟩,⟨(R u56 Z2042 56),(R Z5597 u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3023 u60 60),(R (R (R Z7190 u16 16) u24 24) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z920,Z4322,Z920,Z920⟩,⟨(R u93 Z1490 93),Z5075,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z192,Z3651,(R Z7521 u64 64),Z192⟩,⟨Z1039,Z4536,Z1039,Z1039⟩,⟨Z1712,(R Z5326 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6769,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3866,(R Z7775 u64 64),Z366⟩,⟨Z1230,Z4792,Z1230,Z1230⟩,⟨Z1931,Z5468,Z1931,Z1931⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6937 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z536,Z4086,Z536,Z536⟩,⟨Z1380,Z4916,Z1380,Z1380⟩,⟨(R Z2082 u120 120),Z5633,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7240,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R (R Z7440 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z958,Z4378,Z958,Z958⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5103,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2359 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z262,Z3710,(R Z7622 u64 64),Z262⟩,⟨Z1114,Z4595,Z1114,Z1114⟩,⟨Z1789,Z5358,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3986,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1260 29),Z4815,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨(R u49 Z2902 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,Z4136,Z579,Z579⟩,⟨Z1411,Z4955,Z1411,Z1411⟩,⟨(R u108 Z2164 108),Z5675,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7296 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R (R Z7458 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z988,Z4435,Z988,Z988⟩,⟨(R u29 Z1568 29),Z5129,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2472 108),(R (R Z6342 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z288,Z3759,(R Z7673 u24 24),Z288⟩,⟨Z1137,Z4676,Z1137,Z1137⟩,⟨Z1834,Z5403,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6829,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z4012,Z472,Z472⟩,⟨Z1321,Z4840,Z1321,Z1321⟩,⟨(R (R u39 Z1998 39) u47 47),Z5546,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7114 u24 24),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,⟨Z1441,Z4980,Z1441,Z1441⟩,⟨(R u108 Z2219 108),(R Z5724 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3320,Z7345,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,(R (R Z7405 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4276,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),(R Z5020 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z5856 u127 127),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z172,Z3615,(R (R Z7486 u16 16) u80 80),Z172⟩,⟨Z1025,Z4515,Z1025,Z1025⟩,⟨(R Z1655 u80 80),Z5173,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z3832,Z7736,Z329⟩,⟨Z1182,Z4753,Z1182,Z1182⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨(R u126 Z2778 126),(R Z6873 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z511,Z4070,Z511,Z511⟩,⟨Z1356,(R Z4893 u127 127),Z1356,Z1356⟩,⟨(R u56 Z2046 56),Z5602,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3033 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u1 Z40 1)⟩,⟨Z926,Z4334,Z926,Z926⟩,⟨(R u93 Z1496 93),Z5081,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,(R Z7566 u64 64),(R u1 Z200 1)⟩,⟨(R u29 Z1044 29),(R Z4552 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,Z5334,Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z6778 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3881,(R Z7793 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1238,Z4799,Z1238,Z1238⟩,⟨Z1943,Z5476,Z1943,Z1943⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6944 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z554,Z4096,Z554,Z554⟩,⟨Z1388,Z4939,Z1388,Z1388⟩,⟨(R u109 Z2121 109),(R Z5646 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3091 124),Z7249,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z88,Z3503,(R (R Z7444 u16 16) u80 80),Z88⟩,⟨Z967,Z4402,Z967,Z967⟩,⟨(R u93 Z1534 93),Z5109,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z268,Z3719,(R Z7637 u24 24),Z268⟩,⟨(R Z1119 u24 24),(R Z4618 u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1814 u103 103),Z5366,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6795,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3994,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z4820,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z5521,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4142,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1415,Z4961,Z1415,Z1415⟩,⟨(R u108 Z2178 108),(R Z5692 u127 127),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7301 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R (R Z7463 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z993,Z4444,Z993,Z993⟩,⟨(R u93 Z1590 93),(R Z5137 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z6350,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z293,Z3763,(R (R Z7681 u24 24) u64 64),Z293⟩,⟨Z1144,(R Z4707 u127 127),Z1144,Z1144⟩,⟨(R u108 Z1846 108),Z5419,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2652 u60 60),Z6834,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z486,Z4023,Z486,Z486⟩,⟨Z1328,Z4849,Z1328,Z1328⟩,⟨Z2030,Z5554,Z2030,Z2030⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7133,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4171,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1445,Z4986,Z1445,Z1445⟩,⟨Z2235,Z5738,Z2235,Z2235⟩,⟨Z3326,Z7354,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4296,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1476 29),(R Z5028 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z184,Z3619,Z7490,Z184⟩,⟨Z1029,Z4520,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5186 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6753,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3847,Z7746,(R Z349 u103 103)⟩,⟨Z1195,Z4757,Z1195,Z1195⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5449,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2787,(R (R Z6902 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z517 15),Z4074,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1360,Z4907,Z1360,Z1360⟩,⟨Z2067,Z5610,Z2067,Z2067⟩,⟨(R Z3051 u127 127),(R (R Z7200 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u1 Z44 1)⟩,⟨Z930,Z4344,Z930,Z930⟩,⟨(R u29 Z1502 29),Z5088,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6134,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R (R Z7577 u24 24) u64 64),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4566,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,Z5343,Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z386,Z3885,(R Z7807 u64 64),Z386⟩,⟨Z1248,Z4803,Z1248,Z1248⟩,⟨Z1948,(R Z5493 u127 127),Z1948,Z1948⟩,⟨(R u56 Z2846 56),(R Z6991 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4118 u127 127),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1400,Z4943,Z1400,Z1400⟩,⟨Z2145,Z5657,Z2145,Z2145⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7266,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3528,(R (R Z7449 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z971,(R Z4420 u127 127),Z971,Z971⟩,⟨(R u29 Z1554 29),Z5116,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z6315 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z276,Z3733,(R Z7641 u24 24),Z276⟩,⟨Z1125,Z4651,Z1125,Z1125⟩,⟨Z1819,Z5377,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R Z6806 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4000,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),Z4828,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z5527,Z1974,Z1974⟩,⟨Z2956,(R (R Z7078 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u108 Z600 108),Z4146,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1421,Z4968,Z1421,Z1421⟩,⟨Z2203,Z5708,Z2203,Z2203⟩,⟨(R Z3237 u47 47),(R (R Z7305 u16 16) u80 80),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨Z141,Z3577,(R (R (R Z7467 u16 16) u64 64) u80 80),Z141⟩,⟨Z1003,(R Z4466 u127 127),Z1003,Z1003⟩,⟨(R (R Z1628 u24 24) u64 64),Z5142,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2503 49),Z6386,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z297,Z3773,Z7688,Z297⟩,⟨Z1148,Z4736,Z1148,Z1148⟩,⟨Z1851,Z5424,Z1851,Z1851⟩,⟨(R u49 Z2682 49),Z6843,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,⟨Z1333,Z4854,Z1333,Z1333⟩,⟨(R u39 Z2034 39),Z5572,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u126 Z2989 126),(R Z7162 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4188 u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1449 124),Z4993,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2272 108),(R Z5773 u127 127),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3335,Z7362,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3353,Z7383,(R u1 Z10 1)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4262,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u124 Z1454 124),Z5002,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z5801 u127 127),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z158,Z3589,(R (R (R Z7478 u16 16) u64 64) u80 80),Z158⟩,⟨Z1017,Z4478,Z1017,Z1017⟩,⟨Z1637,Z5152,Z1637,Z1637⟩,⟨(R u113 Z2509 113),Z6502,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,Z7706,(R u15 Z305 15)⟩,⟨(R Z1172 u24 24),Z4741,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1858 108),Z5432,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2734,(R Z6855 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z504,Z4051,Z504,Z504⟩,⟨Z1347,Z4870,Z1347,Z1347⟩,⟨(R u39 Z2039 39),Z5591,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3016,(R Z7187 u64 64),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R (R Z7417 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z901,Z4318,Z901,Z901⟩,⟨(R u93 Z1486 93),(R Z5046 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6014,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z189,Z3641,(R (R Z7511 u24 24) u64 64),Z189⟩,⟨Z1036,Z4532,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5320,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6761,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z354,Z3855,(R Z7762 u64 64),Z354⟩,⟨Z1200,(R Z4767 u127 127),Z1200,Z1200⟩,⟨Z1924,Z5458,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z6933 u16 16) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u15 Z525 15),Z4082,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1374,Z4912,Z1374,Z1374⟩,⟨(R (R Z2079 u103 103) u120 120),Z5620,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3083 124),(R Z7215 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R (R Z7436 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z936,(R Z4368 u127 127),Z936,Z936⟩,⟨(R u93 Z1527 93),Z5097,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3688,Z7607,Z255⟩,⟨Z1102,(R Z4587 u127 127),Z1102,Z1102⟩,⟨(R u39 Z1770 39),Z5354,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z398,Z3976,(R Z7839 u64 64),Z398⟩,⟨(R Z1253 u120 120),(R Z4812 u127 127),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1956,Z5510,Z1956,Z1956⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7053 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,⟨Z1408,Z4952,Z1408,Z1408⟩,⟨(R Z2160 u44 44),(R Z5671 u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7286 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R (R Z7455 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z984,Z4430,Z984,Z984⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5122,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z6334 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z285,Z3741,(R Z7662 u24 24),Z285⟩,⟨Z1133,(R Z4671 u127 127),Z1133,Z1133⟩,⟨Z1828,Z5397,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R Z6818 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,⟨Z1311,(R Z4837 u127 127),Z1311,Z1311⟩,⟨(R u39 Z1987 39),Z5536,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2970 u60 60),Z7091,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4152,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1437 u60 60),Z4974,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5718,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3317,(R Z7341 u24 24),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R (R Z7400 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4268,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u124 Z1458 124),Z5007,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5838,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z162,Z3596,(R (R Z7483 u16 16) u80 80),Z162⟩,⟨Z1021,(R Z4510 u127 127),Z1021,Z1021⟩,⟨Z1650,Z5160,Z1650,Z1650⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3829,(R Z7726 u64 64),(R u15 Z314 15)⟩,⟨Z1179,Z4746,Z1179,Z1179⟩,⟨Z1863,Z5437,Z1863,Z1863⟩,⟨(R u126 Z2768 126),(R Z6862 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z508,Z4064,Z508,Z508⟩,⟨Z1353,Z4884,Z1353,Z1353⟩,⟨Z2043,Z5598,Z2043,Z2043⟩,⟨(R Z3024 u60 60),(R (R Z7191 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R (R (R Z7423 u16 16) u24 24) u80 80),(R u1 Z37 1)⟩,⟨Z921,Z4326,Z921,Z921⟩,⟨(R u93 Z1491 93),Z5076,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z193,Z3652,Z7552,Z193⟩,⟨Z1040,(R Z4549 u127 127),Z1040,Z1040⟩,⟨Z1723,Z5327,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6770,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3868,Z7782,(R (R Z374 u16 16) u24 24)⟩,⟨Z1232,Z4793,Z1232,Z1232⟩,⟨Z1936,(R Z5472 u127 127),Z1936,Z1936⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6938 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,⟨Z1381,(R Z4920 u127 127),Z1381,Z1381⟩,⟨(R u45 Z2084 45),(R Z5637 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7244,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R (R Z7441 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z959,Z4380,Z959,Z959⟩,⟨(R u93 Z1531 93),Z5104,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6295 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z263,Z3715,(R Z7629 u64 64),Z263⟩,⟨(R Z1116 u24 24),Z4596,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1811,(R Z5362 u127 127),Z1811,Z1811⟩,⟨(R u49 Z2578 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3988,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1261 29),Z4816,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1963,Z5515,Z1963,Z1963⟩,⟨(R u49 Z2907 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z586 u16 16),Z4138,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1412,Z4957,Z1412,Z1412⟩,⟨(R u108 Z2173 108),(R Z5679 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7297 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,(R (R Z7459 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z989,Z4436,Z989,Z989⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5131,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u108 Z2473 108),(R (R Z6343 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z289,Z3760,(R Z7674 u24 24),Z289⟩,⟨Z1140,(R Z4691 u127 127),Z1140,Z1140⟩,⟨Z1837,(R Z5407 u127 127),Z1837,Z1837⟩,⟨Z2626,Z6830,Z2626,Z2626⟩⟩,⟨⟨Z475,Z4014,Z475,Z475⟩,⟨Z1322,Z4843,Z1322,Z1322⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5550 u127 127),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z2976 124),(R Z7116 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4163,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1442,Z4981,Z1442,Z1442⟩,⟨(R u108 Z2220 108),Z5732,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3323,Z7349,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R (R Z7407 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4278,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1470 29),Z5022,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5958,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z173,Z3616,(R (R (R Z7487 u16 16) u64 64) u80 80),Z173⟩,⟨Z1026,Z4516,Z1026,Z1026⟩,⟨(R Z1656 u80 80),(R Z5177 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2517 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z332,Z3842,(R Z7740 u64 64),Z332⟩,⟨Z1183,Z4754,Z1183,Z1183⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5445,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2779,(R Z6877 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,⟨Z1357,(R Z4897 u127 127),Z1357,Z1357⟩,⟨(R u56 Z2047 56),Z5603,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3034 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u1 Z41 1)⟩,⟨Z927,Z4336,Z927,Z927⟩,⟨(R (R u93 Z1499 93) u125 125),Z5082,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6111 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),Z3672,(R Z7567 u24 24),(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),Z4556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z5335,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z382,Z3882,Z7803,Z382⟩,⟨Z1239,Z4800,Z1239,Z1239⟩,⟨Z1945,(R Z5480 u127 127),Z1945,Z1945⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z558,Z4098,Z558,Z558⟩,⟨Z1391,Z4940,Z1391,Z1391⟩,⟨Z2133,Z5653,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7251,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,(R (R Z7445 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z968,Z4403,Z968,Z968⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5110,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6310 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z269,Z3721,(R Z7638 u24 24),Z269⟩,⟨(R Z1121 u24 24),(R Z4619 u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1815,Z5367,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6800,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3996,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1286 93),Z4821,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z5523,Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4143,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1416,(R Z4965 u127 127),Z1416,Z1416⟩,⟨Z2182,Z5693,Z2182,Z2182⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,(R (R Z7464 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z997,Z4450,Z997,Z997⟩,⟨(R (R Z1604 u79 79) u127 127),Z5138,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2496 49),Z6358,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z294,Z3764,(R (R Z7684 u24 24) u64 64),Z294⟩,⟨Z1145,(R Z4708 u127 127),Z1145,Z1145⟩,⟨Z1848,Z5420,Z1848,Z1848⟩,⟨(R u124 Z2663 124),Z6835,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z488,Z4024,Z488,Z488⟩,⟨Z1329,Z4850,Z1329,Z1329⟩,⟨(R u39 Z2031 39),(R Z5558 u127 127),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7148,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R Z696 u13 13),Z4172,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u124 Z1446 124),(R Z4990 u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2269 108),(R Z5742 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3327,Z7356,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3403,(R (R Z7412 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4310 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1477 29),Z5036,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),Z5986,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z185,Z3620,Z7495,Z185⟩,⟨Z1031,Z4527,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5313,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6754,Z2522,Z2522⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3848,(R Z7747 u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨Z1196,Z4759,Z1196,Z1196⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5453 u127 127),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2789 56),Z6903,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u15 Z518 15),Z4075,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1363,Z4908,Z1363,Z1363⟩,⟨Z2069,Z5612,Z2069,Z2069⟩,⟨(R u124 Z3079 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u1 Z45 1)⟩,⟨Z931,Z4350,Z931,Z931⟩,⟨(R u29 Z1503 29),Z5089,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6138,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,Z7582,(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4567,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,Z5345,Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z389,Z3886,(R Z7811 u64 64),Z389⟩,⟨(R Z1249 u120 120),Z4804,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1950,Z5494,Z1950,Z1950⟩,⟨(R u56 Z2852 56),(R Z7015 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z562,(R Z4119 u127 127),Z562,Z562⟩,⟨Z1401,Z4945,Z1401,Z1401⟩,⟨Z2156,Z5658,Z2156,Z2156⟩,⟨(R u124 Z3096 124),Z7267,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3530,(R (R Z7450 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z972,Z4421,Z972,Z972⟩,⟨(R u29 Z1555 29),Z5117,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z6318 u16 16) u80 80),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z277,Z3735,(R (R Z7642 u24 24) u64 64),Z277⟩,⟨Z1127,Z4654,Z1127,Z1127⟩,⟨Z1821,(R Z5381 u127 127),Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6807,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4002,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z4829,Z1304,Z1304⟩,⟨Z1975,(R Z5531 u127 127),Z1975,Z1975⟩,⟨Z2966,(R (R Z7079 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,⟨Z1424,Z4969,Z1424,Z1424⟩,⟨Z2204,Z5710,Z2204,Z2204⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨Z146,Z3578,(R (R Z7474 u16 16) u80 80),Z146⟩,⟨Z1004,(R Z4468 u127 127),Z1004,Z1004⟩,⟨(R (R Z1629 u16 16) u64 64),Z5143,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6387,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3774,Z7689,Z298⟩,⟨Z1160,Z4737,Z1160,Z1160⟩,⟨(R u108 Z1852 108),Z5425,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2708 113),Z6846,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z498,(R Z4046 u127 127),Z498,Z498⟩,⟨Z1335,(R Z4858 u127 127),Z1335,Z1335⟩,⟨(R u39 Z2035 39),(R Z5576 u127 127),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u126 Z2990 126),(R Z7169 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4254,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1450,Z4995,Z1450,Z1450⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z5778 u127 127),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3337,(R Z7369 u64 64),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3357,Z7392,(R u1 Z11 1)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4264,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u124 Z1455 124),Z5003,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5802,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z159,Z3591,(R (R Z7479 u16 16) u80 80),Z159⟩,⟨Z1018,Z4486,Z1018,Z1018⟩,⟨Z1641,(R Z5156 u127 127),Z1641,Z1641⟩,⟨(R u113 Z2510 113),Z6510,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R Z7711 u64 64),(R u15 Z308 15)⟩,⟨(R Z1173 u24 24),Z4742,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z1859 108),Z5433,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2737 56),Z6857,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z505,Z4052,Z505,Z505⟩,⟨Z1348,Z4871,Z1348,Z1348⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5592,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z3018,(R (R Z7188 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R (R Z7419 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z906,Z4320,Z906,Z906⟩,⟨(R u93 Z1487 93),(R Z5050 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z6035,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z190,Z3642,Z7516,Z190⟩,⟨Z1037,Z4534,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5321,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6763 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z357,Z3856,Z7770,Z357⟩,⟨Z1228,Z4784,Z1228,Z1228⟩,⟨Z1927,Z5459,Z1927,Z1927⟩,⟨(R u39 Z2804 39),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u15 Z530 15),Z4083,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1375,Z4914,Z1375,Z1375⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5624 u127 127),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7234 u24 24),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R (R Z7438 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z941,Z4370,Z941,Z941⟩,⟨(R u93 Z1528 93),(R Z5101 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6198,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z256,Z3707,Z7608,Z256⟩,⟨Z1112,(R Z4588 u127 127),Z1112,Z1112⟩,⟨(R u39 Z1782 39),Z5356,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2575,(R (R Z6789 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z400 u80 80),Z3978,(R Z7847 u64 64),(R Z400 u80 80)⟩,⟨Z1254,Z4813,Z1254,Z1254⟩,⟨Z1957,Z5511,Z1957,Z1957⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7056 u24 24),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z568,Z4132,Z568,Z568⟩,⟨Z1409,Z4953,Z1409,Z1409⟩,⟨Z2161,Z5673,Z2161,Z2161⟩,⟨(R u126 Z3195 126),(R (R Z7294 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,(R (R Z7456 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z985,Z4431,Z985,Z985⟩,⟨(R u29 Z1566 29),(R Z5126 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2466 108),(R (R Z6335 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z286,Z3756,(R Z7663 u24 24),Z286⟩,⟨Z1134,(R Z4672 u127 127),Z1134,Z1134⟩,⟨Z1830,Z5398,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z6823 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z463,Z4010,Z463,Z463⟩,⟨Z1315,Z4838,Z1315,Z1315⟩,⟨(R u39 Z1993 39),Z5537,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2971 u62 62),(R Z7095 u24 24),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4154,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1438 u60 60),(R Z4978 u127 127),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5719,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3318,(R (R Z7342 u24 24) u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R (R Z7402 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z830,Z4270,Z830,Z830⟩,⟨(R u124 Z1459 124),(R Z5011 u127 127),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z5842 u127 127),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z164,Z3613,(R (R Z7484 u16 16) u80 80),Z164⟩,⟨Z1022,(R Z4511 u127 127),Z1022,Z1022⟩,⟨(R Z1653 u80 80),(R Z5164 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),Z6606,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3830,Z7728,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1180,(R Z4750 u127 127),Z1180,Z1180⟩,⟨(R u108 Z1864 108),Z5438,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 Z2769 126),Z6869,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z509,Z4065,Z509,Z509⟩,⟨Z1354,(R Z4888 u127 127),Z1354,Z1354⟩,⟨(R u56 Z2044 56),Z5599,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3028 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u1 Z38 1)⟩,⟨Z923,Z4328,Z923,Z923⟩,⟨(R u93 Z1493 93),Z5077,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6055 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3654,(R Z7556 u64 64),Z194⟩,⟨Z1041,(R Z4550 u127 127),Z1041,Z1041⟩,⟨Z1729,Z5331,Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z6771,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3875,(R Z7786 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨Z1233,Z4794,Z1233,Z1233⟩,⟨Z1937,Z5474,Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6942 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,⟨Z1382,Z4937,Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z5638,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3089 124),(R Z7247 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R (R Z7442 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z960,Z4386,Z960,Z960⟩,⟨(R u93 Z1532 93),Z5106,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z264,Z3716,(R Z7633 u24 24),Z264⟩,⟨(R Z1117 u24 24),Z4599,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1812 u103 103),Z5363,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z6793,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3990,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1273 29),Z4817,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1966,Z5516,Z1966,Z1966⟩,⟨(R u113 Z2921 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4140,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1413,Z4959,Z1413,Z1413⟩,⟨(R u108 Z2176 108),Z5687,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7298 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3559,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z991,Z4442,Z991,Z991⟩,⟨(R u93 Z1580 93),Z5132,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2478 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z290,Z3761,(R (R Z7677 u24 24) u64 64),Z290⟩,⟨Z1142,(R Z4692 u127 127),Z1142,Z1142⟩,⟨(R Z1840 u44 44),(R Z5411 u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2628,Z6831,Z2628,Z2628⟩⟩,⟨⟨Z477,Z4015,Z477,Z477⟩,⟨Z1323,Z4844,Z1323,Z1323⟩,⟨(R (R u39 Z2001 39) u47 47),Z5552,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u126 Z2979 126),(R (R Z7117 u24 24) u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4164,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u124 Z1443 124),Z4982,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2223 108),Z5733,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3324,Z7351,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R Z7409 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4294,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1472 29),Z5023,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2290 108),(R (R Z5970 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z175,Z3617,(R (R (R Z7488 u16 16) u64 64) u80 80),Z175⟩,⟨Z1027,Z4518,Z1027,Z1027⟩,⟨(R Z1657 u80 80),Z5178,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2518 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3843,Z7742,(R Z347 u79 79)⟩,⟨Z1184,Z4755,Z1184,Z1184⟩,⟨(R u45 Z1879 45),Z5447,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u126 Z2780 126),(R Z6880 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u15 Z513 15),Z4072,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1358,Z4905,Z1358,Z1358⟩,⟨(R u56 Z2049 56),(R Z5607 u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3035 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u1 Z42 1)⟩,⟨Z928,Z4342,Z928,Z928⟩,⟨Z1500,Z5083,Z1500,Z1500⟩,⟨Z2329,Z6114,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3674,(R Z7572 u24 24),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z4562,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1737,(R Z5339 u127 127),Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z383,Z3883,Z7804,Z383⟩,⟨Z1241,Z4801,Z1241,Z1241⟩,⟨Z1946,Z5488,Z1946,Z1946⟩,⟨(R u56 Z2841 56),(R Z6958 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z559 u79 79),Z4103,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1394,Z4941,Z1394,Z1394⟩,⟨Z2136,Z5654,Z2136,Z2136⟩,⟨(R u124 Z3093 124),Z7257,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,(R (R Z7447 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z969,Z4404,Z969,Z969⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5114 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2409 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z270,Z3722,(R Z7639 u24 24),Z270⟩,⟨Z1122,(R Z4620 u127 127),Z1122,Z1122⟩,⟨(R Z1817 u103 103),Z5368,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z6801,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3998,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1287 93),(R Z4825 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z5525,Z1972,Z1972⟩,⟨(R Z2942 u125 125),(R (R Z7076 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z593,Z4144,Z593,Z593⟩,⟨Z1418,Z4966,Z1418,Z1418⟩,⟨Z2187,(R Z5697 u127 127),Z2187,Z2187⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R (R Z7465 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z998,Z4451,Z998,Z998⟩,⟨Z1606,Z5139,Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z295,Z3765,(R (R Z7686 u24 24) u64 64),Z295⟩,⟨Z1146,Z4733,Z1146,Z1146⟩,⟨(R u108 Z1849 108),Z5421,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u124 Z2674 124),(R Z6838 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z491,Z4030,Z491,Z491⟩,⟨Z1330,Z4852,Z1330,Z1330⟩,⟨(R u39 Z2032 39),Z5567,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2987 124),Z7158,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z714,(R Z4186 u127 127),Z714,Z714⟩,⟨Z1447,Z4991,Z1447,Z1447⟩,⟨(R u108 Z2270 108),(R Z5746 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3328,Z7358,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,(R (R Z7413 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4312 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5037,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2306 45),Z5994,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z186,Z3633,Z7496,Z186⟩,⟨Z1032,Z4528,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5314,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6755,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3849,Z7754,(R (R Z351 u79 79) u103 103)⟩,⟨Z1197,Z4761,Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z5454,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2792 56),(R Z6905 u24 24),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u15 Z519 15),Z4078,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1368,Z4909,Z1368,Z1368⟩,⟨Z2071,(R Z5616 u127 127),Z2071,Z2071⟩,⟨(R u124 Z3080 124),(R Z7203 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z932,Z4351,Z932,Z932⟩,⟨(R u29 Z1505 29),Z5090,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6146,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z7583,(R u65 Z233 65)⟩,⟨Z1091,Z4568,Z1091,Z1091⟩,⟨Z1761,Z5346,Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z391,Z3923,(R Z7814 u64 64),Z391⟩,⟨(R Z1250 u120 120),Z4806,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1951,(R Z5498 u127 127),Z1951,Z1951⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7022,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4120 u127 127),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1403,Z4946,Z1403,Z1403⟩,⟨(R Z2157 u44 44),(R Z5662 u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7268,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,(R (R Z7451 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z979,Z4422,Z979,Z979⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5118,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R Z6326 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩⟩,⟨⟨Z281,Z3737,(R (R Z7651 u24 24) u64 64),Z281⟩,⟨Z1128,Z4655,Z1128,Z1128⟩,⟨Z1822,Z5383,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6812,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4004,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z4831,Z1307,Z1307⟩,⟨Z1976,Z5532,Z1976,Z1976⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7080 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u108 Z606 108),Z4148,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1425,Z4970,Z1425,Z1425⟩,⟨Z2205,Z5711,Z2205,Z2205⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7320 u24 24),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨Z147,Z3581,(R (R Z7475 u16 16) u80 80),Z147⟩,⟨Z1005,Z4470,Z1005,Z1005⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5147 u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6406,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z299,Z3793,Z7691,Z299⟩,⟨Z1161,Z4738,Z1161,Z1161⟩,⟨(R u108 Z1853 108),Z5426,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2713 113),(R Z6847 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R Z4047 u127 127),Z499,Z499⟩,⟨Z1341,Z4859,Z1341,Z1341⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5580 u127 127),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u126 Z2991 126),(R (R Z7173 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z720 u80 80),Z4256,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1451,Z4996,Z1451,Z1451⟩,⟨(R u108 Z2275 108),(R Z5782 u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3339,Z7371,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R (R Z7398 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4265,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1456,Z5005,Z1456,Z1456⟩,⟨(R u108 Z2281 108),(R Z5806 u127 127),(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z160,Z3594,(R (R Z7481 u16 16) u80 80),Z160⟩,⟨Z1019,Z4495,Z1019,Z1019⟩,⟨Z1643,Z5158,Z1643,Z1643⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3823,Z7718,(R u39 (R u15 Z309 15) 39)⟩,⟨Z1175,Z4744,Z1175,Z1175⟩,⟨(R u108 Z1861 108),Z5434,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2746 56),Z6858,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z506,Z4062,Z506,Z506⟩,⟨Z1349,(R Z4875 u127 127),Z1349,Z1349⟩,⟨Z2041,Z5593,Z2041,Z2041⟩,⟨(R Z3022 u60 60),(R (R Z7189 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R (R Z7421 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z907,Z4321,Z907,Z907⟩,⟨(R u93 Z1489 93),Z5073,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z191,Z3644,Z7518,Z191⟩,⟨Z1038,Z4535,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5322,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,Z3861,Z7771,Z360⟩,⟨Z1229,Z4789,Z1229,Z1229⟩,⟨Z1930,(R Z5463 u127 127),Z1930,Z1930⟩,⟨(R u39 Z2807 39),(R (R Z6935 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u15 Z531 15),Z4084,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,Z4915,Z1376,Z1376⟩,⟨(R (R Z2081 u103 103) u120 120),Z5632,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3085 124),(R (R Z7237 u24 24) u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,(R (R Z7439 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z957,Z4374,Z957,Z957⟩,⟨(R u93 Z1529 93),Z5102,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6234 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z261,Z3708,Z7618,Z261⟩,⟨Z1113,Z4594,Z1113,Z1113⟩,⟨(R u39 Z1783 39),Z5357,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2576 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3980,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1255 29),Z4814,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5512,Z1961,Z1961⟩,⟨(R u49 Z2895 49),Z7060,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z573,Z4134,Z573,Z573⟩,⟨Z1410,Z4954,Z1410,Z1410⟩,⟨(R Z2162 u44 44),Z5674,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3202 126),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R (R Z7457 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z986,Z4434,Z986,Z986⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5127,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u108 Z2467 108),(R (R Z6338 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z287,Z3758,(R (R Z7666 u24 24) u64 64),Z287⟩,⟨Z1135,Z4675,Z1135,Z1135⟩,⟨Z1831,(R Z5402 u127 127),Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,Z4011,Z471,Z471⟩,⟨Z1316,Z4839,Z1316,Z1316⟩,⟨(R u39 Z1996 39),(R Z5541 u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7107 u24 24),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4156,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,Z4979,Z1440,Z1440⟩,⟨(R u108 Z2217 108),Z5720,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3319,Z7344,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R (R Z7403 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4275,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5014,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2286 108),(R Z5846 u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z165,Z3614,(R (R (R Z7485 u16 16) u64 64) u80 80),Z165⟩,⟨Z1023,(R Z4512 u127 127),Z1023,Z1023⟩,⟨Z1654,Z5172,Z1654,Z1654⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3831,Z7733,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1181,Z4752,Z1181,Z1181⟩,⟨Z1867,(R Z5442 u127 127),Z1867,Z1867⟩,⟨(R u126 Z2777 126),Z6872,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z510,Z4066,Z510,Z510⟩,⟨Z1355,Z4889,Z1355,Z1355⟩,⟨Z2045,Z5601,Z2045,Z2045⟩,⟨(R u124 Z3029 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u1 Z39 1)⟩,⟨Z924,Z4332,Z924,Z924⟩,⟨(R u93 Z1494 93),Z5079,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6062,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R Z7563 u64 64),(R u1 Z195 1)⟩,⟨Z1042,(R Z4551 u127 127),Z1042,Z1042⟩,⟨Z1730,Z5333,Z1730,Z1730⟩,⟨(R u49 Z2532 49),Z6773,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3880,(R Z7790 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1235,(R Z4798 u127 127),Z1235,Z1235⟩,⟨Z1940,Z5475,Z1940,Z1940⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6943 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z548,Z4095,Z548,Z548⟩,⟨Z1383,Z4938,Z1383,Z1383⟩,⟨(R u109 Z2116 109),(R Z5642 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7248,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z962,Z4394,Z962,Z962⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5108,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z267,Z3718,(R Z7635 u24 24),Z267⟩,⟨(R Z1118 u24 24),Z4603,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1813 u103 103),Z5364,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6794 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,⟨Z1278,Z4819,Z1278,Z1278⟩,⟨Z1968,(R Z5520 u127 127),Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4141,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1414,Z4960,Z1414,Z1414⟩,⟨(R u108 Z2177 108),Z5688,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7299 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R (R Z7462 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z992,Z4443,Z992,Z992⟩,⟨(R u93 Z1581 93),Z5133,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),(R (R (R Z6347 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z291,Z3762,(R Z7678 u24 24),Z291⟩,⟨Z1143,(R Z4706 u127 127),Z1143,Z1143⟩,⟨Z1845,Z5418,Z1845,Z1845⟩,⟨(R u56 Z2647 56),Z6833,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z478,Z4016,Z478,Z478⟩,⟨Z1327,(R Z4848 u127 127),Z1327,Z1327⟩,⟨(R (R u39 Z2002 39) u47 47),Z5553,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7127 u64 64),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4170,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1444,Z4985,Z1444,Z1444⟩,⟨(R u108 Z2224 108),(R Z5737 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3325,(R Z7352 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4295,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1474 29),Z5024,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z181,Z3618,(R Z7489 u24 24),Z181⟩,⟨Z1028,Z4519,Z1028,Z1028⟩,⟨(R Z1658 u80 80),(R Z5182 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2519 113),Z6750,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3845,Z7743,(R (R Z348 u79 79) u103 103)⟩,⟨Z1193,Z4756,Z1193,Z1193⟩,⟨(R u45 Z1880 45),Z5448,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2783 u120 120),(R (R Z6886 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z516,Z4073,Z516,Z516⟩,⟨Z1359,Z4906,Z1359,Z1359⟩,⟨(R u56 Z2050 56),Z5608,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3045,(R (R Z7198 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u1 Z43 1)⟩,⟨Z929,Z4343,Z929,Z929⟩,⟨(R u29 Z1501 29),(R Z5087 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6126,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R Z7576 u24 24),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),Z4564,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1750,Z5342,Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z385,Z3884,Z7806,Z385⟩,⟨Z1244,Z4802,Z1244,Z1244⟩,⟨Z1947,Z5489,Z1947,Z1947⟩,⟨(R u56 Z2843 56),(R Z6971 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4104,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1395,Z4942,Z1395,Z1395⟩,⟨Z2144,Z5656,Z2144,Z2144⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7259,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,(R (R Z7448 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z970,(R Z4418 u127 127),Z970,Z970⟩,⟨Z1553,Z5115,Z1553,Z1553⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R Z6314 u16 16) u80 80),(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩⟩,⟨⟨Z275,Z3724,(R Z7640 u24 24),Z275⟩,⟨Z1124,Z4650,Z1124,Z1124⟩,⟨Z1818,(R Z5372 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z6805 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3999,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z4827,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z5526,Z1973,Z1973⟩,⟨Z2946,(R (R Z7077 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z595 108),Z4145,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1419,Z4967,Z1419,Z1419⟩,⟨Z2189,(R Z5701 u127 127),Z2189,Z2189⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7304 u16 16) u80 80),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R (R Z7466 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z999,Z4452,Z999,Z999⟩,⟨(R (R Z1627 u16 16) u24 24),Z5141,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2502 49),Z6378,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z296,Z3771,(R (R Z7687 u24 24) u64 64),Z296⟩,⟨Z1147,Z4735,Z1147,Z1147⟩,⟨Z1850,Z5422,Z1850,Z1850⟩,⟨(R Z2677 u120 120),Z6840,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z495,Z4031,Z495,Z495⟩,⟨Z1332,Z4853,Z1332,Z1332⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5571 u127 127),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2988 124),Z7159,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z715,(R Z4187 u127 127),Z715,Z715⟩,⟨(R u124 Z1448 124),Z4992,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5760 u127 127),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3333,(R Z7361 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3427,(R (R Z7414 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z883,Z4314,Z883,Z883⟩,⟨(R u93 Z1484 93),(R Z5041 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2309 45),Z5998,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z187,Z3635,(R Z7500 u64 64),Z187⟩,⟨Z1034,Z4529,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5315,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6756,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3850,Z7757,(R (R Z352 u79 79) u103 103)⟩,⟨Z1198,Z4762,Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z5455,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6913,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,⟨Z1369,Z4910,Z1369,Z1369⟩,⟨Z2074,Z5618,Z2074,Z2074⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7211,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R (R Z7434 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z933,Z4352,Z933,Z933⟩,⟨(R u29 Z1506 29),Z5095,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6154,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z244,Z3684,Z7584,Z244⟩,⟨Z1095,Z4572,Z1095,Z1095⟩,⟨Z1762,Z5347,Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z392,Z3974,Z7833,Z392⟩,⟨(R Z1251 u120 120),Z4807,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1953,(R Z5502 u127 127),Z1953,Z1953⟩,⟨(R u56 (R Z2863 u24 24) 56),(R (R Z7038 u16 16) u80 80),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R Z564 u79 79),Z4126,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1404,Z4947,Z1404,Z1404⟩,⟨(R Z2158 u44 44),Z5666,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7271 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3533,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z980,Z4426,Z980,Z980⟩,⟨(R u29 Z1557 29),Z5120,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R Z6330 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z282,Z3738,(R (R Z7659 u24 24) u64 64),Z282⟩,⟨Z1131,Z4656,Z1131,Z1131⟩,⟨Z1824,Z5385,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6813,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1309,Z4832,Z1309,Z1309⟩,⟨(R u39 Z1983 39),Z5533,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u108 Z611 108),Z4150,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1427,Z4972,Z1427,Z1427⟩,⟨Z2209,Z5712,Z2209,Z2209⟩,⟨(R u126 Z3306 126),(R Z7332 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z148,Z3582,(R (R Z7476 u16 16) u80 80),Z148⟩,⟨Z1009,Z4472,Z1009,Z1009⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5150,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3794,Z7697,Z300⟩,⟨Z1167,Z4739,Z1167,Z1167⟩,⟨Z1854,(R Z5430 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z6848,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z501,(R Z4048 u127 127),Z501,Z501⟩,⟨Z1343,Z4863,Z1343,Z1343⟩,⟨(R u39 Z2037 39),Z5588,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2999,Z7179,Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),Z4258,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1452 124),Z4997,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5796,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3351,Z7372,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32731 ok32731)
