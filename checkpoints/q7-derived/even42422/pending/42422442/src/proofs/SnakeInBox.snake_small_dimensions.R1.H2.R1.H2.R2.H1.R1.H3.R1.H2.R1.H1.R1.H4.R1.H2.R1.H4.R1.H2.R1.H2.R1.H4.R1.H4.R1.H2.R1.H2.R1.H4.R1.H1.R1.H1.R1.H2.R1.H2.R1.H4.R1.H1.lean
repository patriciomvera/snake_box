import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s38065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 92368640737296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 9371954888128416448552) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 7231952413996934955016) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 8855355968876922372112) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710789) (lf 7527136373262611120182) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 1098960780235767830) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 3359103) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 117659824472116) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 1130522263121756172) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303419363565) (lf 1098986069003206724) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488007) (lf 963857187447791646) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542185) (lf 7822194193255813709854) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126021967398977738) (lf 972878680487821339) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 7852597305))) (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 6420178585559972954128) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276964864197) (lf 8265060173910305767468) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676901) (lf 140746615816200) (lf 15906676901) (lf 15906676901))) (node (node (lf 900799099506311300) (lf 3375457) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 112160789856286) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097464460) (lf 963875881695756352) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 1062939679261327396) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 900799095143424016) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 116561118134336) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 1130534357884059662) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 140753058463824) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399830) (lf 900814488306475052) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516123) (lf 900806795214782494) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 138003205521488) (lf 8523620447) (lf 8523620447)) (lf 14020088513050138345532))) (node (node (node (lf 2483200005) (lf 3244337) (lf 2483200005) (lf 2483200005)) (node (lf 7046897705) (lf 756683910557270032) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 8560262104693537964044) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 3228009) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 123156577386536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750363153) (lf 954875279510765644) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332567834670) (lf 1071947978161913894) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3422740499) (lf 11677319203) (lf 3422740499) (lf 3422740499)) (node (lf 31339772698647) (lf 131955086458956) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 1130522263792844822) (lf 5973401685) (lf 5973401685)) (node (lf 1103514964915290292) (lf 1153056759033544792) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15101075601) (lf 819754092724666420) (lf 15101075601) (lf 15101075601)) (node (lf 1564735) (lf 6641611585233067819048) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1130538761970434152) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904001))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 6715425569931664982032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 1080959576402952238) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 140747018469390) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758505101) (lf 3391859) (lf 13758505101) (lf 13758505101)) (node (lf 4362444817) (lf 98967723868206) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 1130504670667014152) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 8560262128882793775160) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147925125) (lf 14362001475) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418967) (lf 139654083887216) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866671304) (lf 1130534359360454692) (lf 123159866671304) (lf 123159866671304)) (lf 140204310323383)) (node (node (lf 95119098552453) (lf 105564056027200) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 7896026211044618059816) (lf 12819292319) (lf 12819292319)) (node (lf 876579) (lf 7969624018563054534664) (lf 876579) (lf 876579)) (lf 3375365)))) (node (node (node (node (lf 90119) (lf 3277077) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 100065222246416) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 8707691939896383438856) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 8855391997673941401616) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 8855337975369133785142) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 9076861016248450646038) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 139650057355316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 1130537656284774412) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837160) (lf 1153040265016705092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 819742003734659206) (lf 783718705078321192) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719541) (lf 7084333437505344225310) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 1130534360702631992) (lf 8389402717) (lf 8389402717)) (lf 1693418338862694456))) (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 7526983229984559317008) (lf 2751782921) (lf 2751782921)) (node (lf 1026937276964839556) (lf 963864886579478572) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041038983332) (lf 8781695088973470040072) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900812294115631236) (lf 3490145) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7449600047) (lf 131951999451166) (lf 7449600047) (lf 7449600047)) (node (lf 1663119) (lf 1144019866925105216) (lf 1663119) (lf 1663119)) (node (lf 132507057627309) (lf 140748494864420) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 963849490866397200) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 12885917760) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415315) (lf 1130493676355878932) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 140753326932048) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 1080958479508570156) (lf 12819095695) (lf 12819095695)) (node (lf 1564843) (lf 9371909846634584522782) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 138005084799056) (lf 8523603999) (lf 8523603999)) (lf 14093884496544902529086))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 7084324422609508073488) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 7822320302841473335342) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023655) (lf 9076861010750892507148) (lf 2023655) (lf 2023655))) (node (node (lf 9887797121270128132100) (lf 3391851) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362461229) (lf 95669054717996) (lf 4362461229) (lf 4362461229)) (node (lf 12396716473473078755344) (lf 1008918475039309900) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13503584176538450182190) (lf 1153040263003439142) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 123159530176596) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 1130537656955863062) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800691) (lf 1153056760107286632) (lf 8523800691) (lf 8523800691))) (node (node (lf 352291) (lf 954862082686738484) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 7527055300772736909352) (lf 8523358271) (lf 8523358271)) (node (lf 15101321433) (lf 1108015258624950299) (lf 15101321433) (lf 15101321433)) (lf 141304291786944))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 7379517363785671557136) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 7527136372163099492404) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855486620552901755048) (lf 9003056021156922195982) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834153) (lf 112161863598126) (lf 7583834153) (lf 7583834153)) (node (lf 51132995510293) (lf 1130531058946473992) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974385) (lf 1153040264211398712) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 16107462768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 6641584558137745408030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1130504672680280102) (lf 680011) (lf 680011)) (lf 1144050111280365750)) (node (node (lf 99517413499013) (lf 1080976068271767619) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 7527172394363048755240) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1152999579059339272) (lf 1925349) (lf 1925349)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 3277079) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 116557896908816) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 7379508371979579588652) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 7969876220142187741192) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454791) (lf 3424599) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119165653132) (lf 1143993478646038544) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886871749) (lf 7527172407557188288576) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930661) (lf 7969741127546529169444) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96217938911371) (lf 711647910458277904) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 116560447045686) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 1130493675953225742) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663525096) (lf 1071975465952673872) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 963870386419851398) (lf 918826693899681832) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532897460) (lf 7379517371482252951582) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305045) (lf 138001863278660) (lf 15101305045) (lf 15101305045)) (lf 1040507))) (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 9371657637358869921808) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909065) (lf 7084360467899201519662) (lf 15503909065) (lf 15503909065)) (node (lf 7047274535) (lf 639588118269378572) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 96218744414351) (lf 95668786282536) (lf 96218744414351) (lf 96218744414351)) (node (lf 1958031) (lf 9371864833728054919240) (lf 1958031) (lf 1958031)) (node (lf 1080994218401956012) (lf 1153056755543883812) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5435957257) (lf 89619862355984) (lf 5435957257) (lf 5435957257)) (node (lf 134702322458773) (lf 117661166649416) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 1130533258775068692) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 9003056061838852423768) (lf 8389566517) (lf 8389566517))) (node (node (lf 1581215) (lf 810743594935025710) (lf 1581215) (lf 1581215)) (node (lf 2056363) (lf 6641602578033813061672) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 1130533263338471512) (lf 1827031) (lf 1827031)) (lf 141304358953183))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 9371720687753653223440) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745161) (lf 7822338317239982850094) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 1153012773601722382) (lf 7584161865) (lf 7584161865))) (node (node (lf 112709673787531) (lf 3309933) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154452497) (lf 109962706092076) (lf 3154452497) (lf 3154452497)) (node (lf 102158438002440724053245970) (lf 1080980467123880020) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192058031) (lf 1153029269094957112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 945853788350218387) (lf 12885450816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015777091751) (lf 123159664394326) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 1130504672546062372) (lf 123709622509781) (lf 123709622509781)) (lf 69826975260759)) (node (node (lf 1400995) (lf 918834390481076278) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 783718702461075496) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 1130537662861443182) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141303352131776))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 8855301925681393827856) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 9371810779537410097204) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1925227) (lf 140747421122580) (lf 1925227) (lf 1925227))) (node (node (lf 17043571204107) (lf 3219847) (lf 17043571204107) (lf 17043571204107)) (node (lf 11216124825265393434640) (lf 131953073193006) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102762974726248130400632852) (lf 1130538755527983112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 9076861034940148318264) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447049751) (lf 17046986878) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7895963155152276619294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1130531060959739942) (lf 1810635) (lf 1810635)) (lf 9372058511608756486326)) (node (node (lf 8412526040113556504708) (lf 116556554731587) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 8265060171711282511912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887)) (lf 3260681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 9664692240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111478853765) (lf 7822320301741961707564) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1044909887320621064) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 3440987) (lf 110510650499205) (lf 110510650499205)) (node (lf 129753983254668) (lf 98966650126366) (lf 129753983254668) (lf 129753983254668)) (node (lf 130305886822541) (lf 918839885421969472) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 9076626836764408348708) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 810727102260609040) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 12214829110) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 137998239399950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395719213236274) (lf 1062977062656868432) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1810573) (lf 810742501865848876) (lf 1810573) (lf 1810573)) (node (lf 516157) (lf 7527136360068471586846) (lf 516157) (lf 516157)) (node (lf 1810645) (lf 1130534361507938372) (lf 1810645) (lf 1810645)) (lf 2056427))) (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 7379454313390888255504) (lf 31338833158153) (lf 31338833158153)) (node (lf 1892487) (lf 7527091332868290822190) (lf 1892487) (lf 1892487)) (node (lf 13208400242012188368934) (lf 8707691942095406694412) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 13624270987) (lf 3457381) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 109962437656616) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 1080973870054113352) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 9076626837863919976486) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731940489) (lf 11275624488) (lf 9731940489) (lf 9731940489)) (node (lf 1098977826827436180) (lf 139651399532616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16577650839) (lf 1130493676490096662) (lf 16577650839) (lf 16577650839)) (node (lf 134705544077493) (lf 9076861052532334362712) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15101075615) (lf 963865983540813870) (lf 15101075615) (lf 15101075615)) (node (lf 8389140541) (lf 7822194198753371848744) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 140754334449752) (lf 1826975) (lf 1826975)) (lf 9445881521099733975230))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160329) (lf 7895990169053459496976) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495625) (lf 954858786836348974) (lf 13490495625) (lf 13490495625)) (node (lf 132506789404873) (lf 1153029266276384782) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731940485) (lf 3285391) (lf 9731940485) (lf 9731940485)) (node (lf 7583686673) (lf 123156845821996) (lf 7583686673) (lf 7583686673)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 17114718443) (lf 1071957873766563896) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981059645083369476) (lf 13691543628) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638600) (lf 137999715794980) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 140204310421719)) (node (node (lf 88253503491431971867082756) (lf 900825489529700416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 7822230227550390878248) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 140754334679156) (lf 827459) (lf 827459)) (lf 3219847))) (node (node (node (lf 1171591) (lf 3457357) (lf 1171591) (lf 1171591)) (node (lf 8633859947400709554314) (lf 7822320286348798918672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 8265096207105371308084) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 738672807629848598) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961376916589078724614) (lf 3441021) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1130494775330652172) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194665) (lf 972885277557784644) (lf 7584194665) (lf 7584194665))) (node (node (lf 84023517546408279781031942) (lf 819741998096760862) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825655861) (lf 6420241643651337650206) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (lf 7986815065)) (node (node (lf 30239724199943) (lf 123156242071648) (lf 30239724199943) (lf 30239724199943)) (node (lf 140750441922744) (lf 8265096200508301541416) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 7969741112153366380552) (lf 1990819) (lf 1990819)) (lf 3195149))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 94567664025616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 1144006672785571880) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 828737103596027912) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926016521) (lf 3342673) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234829) (lf 918813497142902800) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 7822284278442500816950) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 140747555340310) (lf 15772246187) (lf 15772246187))) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1130531059214909452) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363561) (lf 140750642348100) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532423) (lf 1008895937332641822) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 7895981169550786134046) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1130522266074546232) (lf 1810525) (lf 1810525)) (lf 7852466233))) (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 6641539514444890226704) (lf 22542605918217) (lf 22542605918217)) (node (lf 954875284611965060) (lf 8855355984270085161004) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443547845) (lf 8560262102494514708488) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154436111) (lf 116558836432926) (lf 3154436111) (lf 3154436111)) (node (lf 8707854107422429315212) (lf 9371909865326282195008) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 1071946878650286116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 918823943845543952) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 117660629778496) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856315822162) (lf 1130537656418992142) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577880243) (lf 1071986461069115472) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 918828892922937388) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1007679) (lf 9371846796239801221150) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 138004279394384) (lf 6510338079) (lf 6510338079)) (lf 114852565098911132447113276))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 7046766601) (lf 9371702673355143708688) (lf 7046766601) (lf 7046766601)) (node (lf 44535120437257) (lf 864786794288775214) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 9002983962463372509196) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797105876965343236) (lf 3260777) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260750) (lf 131952670539816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843385361) (lf 8265105227498765598796) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 1098969576328790054) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5570224147) (lf 11678277678) (lf 5570224147) (lf 5570224147)) (node (lf 65424767508519) (lf 13691224140) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 1130531059885998102) (lf 53332287348809) (lf 53332287348809)) (node (lf 1103514964915290292) (lf 8781713156148537688168) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 123158188507280) (lf 918833290969448500) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362592311) (lf 6715398561528040243240) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 140754334580840) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358772929))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962468488) (lf 7822230214356251344912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502109321) (lf 1144009971320455214) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 8560262105793049591822) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583834157) (lf 100067235512366) (lf 7583834157) (lf 7583834157)) (node (lf 64327403610181) (lf 1130511267736879112) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040911023) (lf 8781623057767711047736) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 15033720928) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 17046683772) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 1130537657895387172) (lf 778333) (lf 778333)) (lf 140204310192311)) (node (node (lf 125905692598437) (lf 918844286085726280) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 819747499480105000) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 1152998479547695112) (lf 942147) (lf 942147)) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 3162391) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 105562780467216) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 8855220876281263800364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 9076626821371245559816) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152082650513412) (lf 3424597) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739125925) (lf 954842294161932304) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 900819989354315830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 1153052356557783062) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1130538755796418572) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990184) (lf 9076861041537218084932) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963857191810515078) (lf 810740302842593320) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107974313) (lf 7895990176750040891422) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820749) (lf 1130537659237564472) (lf 6241820749) (lf 6241820749)) (lf 1693418338057388088))) (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 7822131135164449013776) (lf 7046766631) (lf 7046766631)) (node (lf 1761481) (lf 9371909854331165917228) (lf 1761481) (lf 1761481)) (node (lf 1892455) (lf 1153049057083326472) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 7449468943) (lf 10604216350) (lf 7449468943) (lf 7449468943)) (node (lf 16040681615) (lf 7822338331533634011208) (lf 16040681615) (lf 16040681615)) (node (lf 130307497500845) (lf 8707908128071660404772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435957263) (lf 1008895936393117712) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 139650862661696) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967054551) (lf 1130494775867523092) (lf 14967054551) (lf 14967054551)) (node (lf 7852679253) (lf 1099009158747635792) (lf 7852679253) (lf 7852679253))) (node (node (lf 14966579343) (lf 94568939749420) (lf 14966579343) (lf 14966579343)) (node (lf 2056383) (lf 9371954882630858309662) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 138005219033168) (lf 15101321431) (lf 15101321431)) (lf 14093884496544902398014))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 7379472327789397770256) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333810761) (lf 8855337970971087274030) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 738668409583337486) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270329483268) (lf 3178861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3154485265) (lf 98967589650476) (lf 3154485265) (lf 3154485265)) (node (lf 12396716473473078722576) (lf 9371954907919625748556) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194347) (lf 9076861025044543668262) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 131955623329876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 1130538756467507222) (lf 6510288981) (lf 6510288981)) (node (lf 8523800663) (lf 9076870070726705397868) (lf 8523800663) (lf 8523800663))) (node (node (lf 417827) (lf 963869282075697204) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 7822203205952626606120) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474265) (lf 1108015258960576620) (lf 141302345474265) (lf 141302345474265)) (lf 141304291655872))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 7527091316375616405520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7822284277342989189172) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 9076861011850404134926) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758734477) (lf 3506553) (lf 13758734477) (lf 13758734477)) (node (lf 7583637521) (lf 116559910174766) (lf 7583637521) (lf 7583637521)) (node (lf 64327135043605) (lf 1130533257969762312) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 9003056044246666379320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 6715371534432717832222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 1130511269750145062) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1144050111280234678)) (node (node (lf 125906229502117) (lf 112161125793868) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7822320299542938452008) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 738665111048454152) (lf 1990885) (lf 1990885)) (lf 3178761)))) (node (node (node (node (lf 286731) (lf 3326231) (lf 286731) (lf 286731)) (node (lf 127005338427527) (lf 117657408552976) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 7896071249239915102252) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304034852) (lf 8560172030501967134728) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 110510650499207) (lf 3490135) (lf 110510650499207) (lf 110510650499207)) (node (lf 129753983303844) (lf 92369580261406) (lf 129753983303844) (lf 129753983303844)) (node (lf 112713566560397) (lf 7822320312737077985344) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 9002758795676143108132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480971) (lf 756694357259911184) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412501) (lf 117659958689846) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 1130494775464869902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 1098997064119550032) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 1080956277062172707) (lf 253979) (lf 253979)) (node (lf 101717040857256) (lf 7527091324072197799966) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101305037) (lf 1130522266879852612) (lf 15101305037) (lf 15101305037)) (lf 1007723))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 3825541157) (lf 6346436645261274316816) (lf 3825541157) (lf 3825541157)) (node (lf 14430052487) (lf 7527082325669036064814) (lf 14430052487) (lf 14430052487)) (node (lf 7986864231) (lf 1152999579327774732) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 98967321215016) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528078) (lf 8855392028460266979400) (lf 130856783528078) (lf 130856783528078)) (node (lf 1067481769849749676) (lf 828753596270444582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 79173159247888) (lf 79724190736521) (lf 79724190736521)) (node (lf 828761849185206420) (lf 123158724870216) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577650899) (lf 1130534358286712852) (lf 16577650899) (lf 16577650899)) (node (lf 7852433461) (lf 9076843038133824847960) (lf 7852433461) (lf 7852433461))) (node (node (lf 1843359) (lf 819750800632234030) (lf 1843359) (lf 1843359)) (node (lf 137451705614506) (lf 7084324435803647606824) (lf 137451705614506) (lf 137451705614506)) (node (lf 17114587351) (lf 1130534362850115672) (lf 17114587351) (lf 17114587351)) (lf 141304358953151))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 6641611572038928285712) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532535098593321028) (lf 8855355985369596788782) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7584161833) (lf 828740402130911246) (lf 7584161833) (lf 7584161833))) (node (node (lf 11610988683) (lf 3162479) (lf 11610988683) (lf 11610988683)) (node (lf 7583686697) (lf 112161729380396) (lf 7583686697) (lf 7583686697)) (node (lf 14430150867) (lf 9371954913417183887446) (lf 14430150867) (lf 14430150867)) (node (lf 17114734831) (lf 972878680488017976) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 13423108168) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 131955757547606) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764553) (lf 1130511269615927332) (lf 119311441764553) (lf 119311441764553)) (lf 69826975162455)) (node (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 9371729708147047514152) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1130538762373087342) (lf 843877) (lf 843877)) (lf 3162371))) (node (node (node (lf 1122439) (lf 3293515) (lf 1122439) (lf 1122439)) (node (lf 11745452171) (lf 864770301614358544) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 7527172400960118521908) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 1153040261795479572) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 3375485) (lf 25840603766799) (lf 25840603766799)) (node (lf 11216124835161132302352) (lf 11677958190) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 102762974726248130400518164) (lf 140754333794312) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211049) (lf 9076897063737167347768) (lf 7584211049) (lf 7584211049))) (node (node (lf 10256632915856606773254) (lf 17046683715) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 8264898036627138740254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1130533259983028262) (lf 2056413) (lf 2056413)) (lf 7986913385)) (node (node (lf 1368103) (lf 1008923970718318659) (lf 1368103) (lf 1368103)) (node (lf 12953575609) (lf 8855355982071061905448) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 1153011673687425032) (lf 1892515) (lf 1892515)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 139647641436176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907571875973) (lf 8855337969871575646252) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 1062924286098538504) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 3490139) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 100066161770526) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 7896161332227578953792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824881924623630630956) (lf 882795692287361060) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 139650191573046) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1130522263255973902) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 1071984262045827152) (lf 16577896691) (lf 16577896691))) (node (node (lf 14765162636) (lf 819749701120606252) (lf 14765162636) (lf 14765162636)) (node (lf 499763) (lf 7822284265248361283614) (lf 499763) (lf 499763)) (node (lf 1810637) (lf 1130537660042870852) (lf 1810637) (lf 1810637)) (lf 14020088513050675347548))) (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 7527028265980833103888) (lf 57728185999397) (lf 57728185999397)) (node (lf 126458200129670) (lf 9371765740242601426990) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040927463) (lf 972854491232206860) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3424615) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 112161460944936) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 9372026963314640552008) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574823) (lf 882796791798988838) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 79724123619464) (lf 11274838056) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098979476296204436) (lf 116561923440716) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 1130504671606538262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615636) (lf 1153052360986968152) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1581201) (lf 1008901984982138926) (lf 1581201) (lf 1581201)) (node (lf 4094074925) (lf 8264916056523206393896) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 1130533264412213352) (lf 17114587295) (lf 17114587295)) (lf 9445881521099197104318))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 828755251310133384) (lf 8855220860888101011472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638143177) (lf 9371900848231422787630) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 972855590743834638) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362444841) (lf 131952938975276) (lf 4362444841) (lf 4362444841)) (node (lf 14430134419) (lf 1130481580922486792) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 1098979471933440056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147925139) (lf 13690830915) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 15033401440) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687700) (lf 1130522264732368932) (lf 123159866687700) (lf 123159866687700)) (lf 140204310421687)) (node (node (lf 88255274378863047984037892) (lf 918839888039215168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 8264952085320225423400) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 140754334695542) (lf 827427) (lf 827427)) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3490125) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 8855337954478412857360) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 9371900851529957670964) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 6789149499130388987926) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 92487031301390908245950482) (lf 109963242962996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 1130504670935449612) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584194641) (lf 1044942872669454404) (lf 7584194641) (lf 7584194641))) (node (node (lf 100615985488019) (lf 864777994370547742) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558569) (lf 6715389548831227346974) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 140754334040102) (lf 1728715) (lf 1728715)) (lf 7986815033)) (node (node (lf 88858040197222780681601030) (lf 131949717749827) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 963862687556223016) (lf 565315) (lf 565315)) (node (lf 1089999768121016482) (lf 8560036922513145774088) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3244301))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 95667175669776) (lf 100617059377319) (lf 100617059377319)) (node (lf 55530505150469) (lf 7084333445201925619756) (lf 55530505150469) (lf 55530505150469)) (node (lf 7047258149) (lf 7969822176946659196936) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740061023700435124228) (lf 3342675) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 9371864802941729341456) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 864791192335286326) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1153040261929697302) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 131953475846196) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1130533258238197772) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 8560262135479863541828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782210711) (lf 1080950779504255006) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 774706005648179230) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (lf 7047159865))) (node (node (node (lf 1204359) (lf 3260709) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 6715326490739862650896) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026932878649892996) (lf 8265096202707324796972) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547813) (lf 8781623031379431981064) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 3440993) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468967) (lf 117658348077086) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097415308) (lf 8855446067257749012544) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057823949) (lf 1098968476817162276) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973581) (lf 918813493921603600) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 123158187999296) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1130538755930636302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1099008059235991632) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671546511) (lf 963864884029186092) (lf 10671546511) (lf 10671546511)) (node (lf 94905178124558540946620442) (lf 8855401012569777553438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 138004547862608) (lf 8523604055) (lf 8523604055)) (lf 2089087))) (node (node (node (lf 4630814725) (lf 3326257) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 6420241635954756255760) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 9371810776238875213870) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958119) (lf 1153040261258608652) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 11275305000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 963882478765523020) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573166) (lf 140748629082150) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 139651667968076) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 1130533258909286422) (lf 6510288983) (lf 6510288983)) (node (lf 134705476960436) (lf 9076861061328427384936) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 303139) (lf 918833285130903604) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 7084333443002902364200) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 1130534364192292972) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141303419248833))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962452104) (lf 810727106085814288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595131529) (lf 7084369478396991160372) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 9002983963562884136974) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988677) (lf 3277175) (lf 11610988677) (lf 11610988677)) (node (lf 7583670289) (lf 105564793733166) (lf 7583670289) (lf 7583670289)) (node (lf 48933972254741) (lf 137997836746760) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 9002983986652628320312) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295670933) (lf 15033172035) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322663) (lf 6346436652957855711262) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 1130538757407031332) (lf 761939) (lf 761939)) (lf 135805189939383)) (node (node (lf 99517145063557) (lf 954873083104755784) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 7379562412976084877352) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 639585919246123016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 3211543) (lf 286727) (lf 286727)) (node (lf 127005875314855) (lf 109960827043856) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 783720901484331052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1153022668803866632) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083120300038) (lf 3359063) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739125901) (lf 8855401004873196158992) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 8265105215404137693238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 1153056754604359702) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671497359) (lf 10939924496) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579237) (lf 109963377180726) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 140754333827084) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753663541484) (lf 1044953867785797712) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 963870386419851410) (lf 819747502097350696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719529) (lf 783713204902936606) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369941) (lf 1130538758749208632) (lf 8389369941) (lf 8389369941)) (lf 1693417238545760312))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 7895918111459421437968) (lf 31338833174537) (lf 31338833174537)) (node (lf 1892553) (lf 8855446056262632734764) (lf 1892553) (lf 1892553)) (node (lf 7449944167) (lf 9076861008551869251592) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 139648580960286) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958111) (lf 8855355999663247949896) (lf 1958111) (lf 1958111)) (node (lf 1080994218402152652) (lf 1153049058962374692) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1140957193) (lf 1080953530431176720) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 112163608428616) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577667287) (lf 1130504671472320532) (lf 16577667287) (lf 16577667287)) (node (lf 68727329415221) (lf 1108019656671526992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 999903581552427150) (lf 1144008874291871788) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1466539) (lf 1080950780309930014) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 17181925456) (lf 1843423) (lf 1843423)) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335497) (lf 7527046280379342618640) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852041) (lf 900815591307804718) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892519) (lf 6789149494732342476814) (lf 1892519) (lf 1892519))) (node (node (lf 9731940491) (lf 3195245) (lf 9731940491) (lf 9731940491)) (node (lf 7583686701) (lf 100067101294636) (lf 7583686701) (lf 7583686701)) (node (lf 101553901350691461164236816) (lf 963886876812034132) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192090799) (lf 882806687403638840) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 14228095060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 140754333909014) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 9076897092324469669996) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 8264925063722461151272) (lf 4228309023) (lf 4228309023)) (node (lf 15101305049) (lf 1130538762238869612) (lf 15101305049) (lf 15101305049)) (lf 1157564758318907584))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 819734305340571664) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 8855301945472603127860) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110232232) (lf 738671708118220820) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583834129) (lf 117659421818926) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632900) (lf 1130534357481406472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 9076843020541638803512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47830836371475) (lf 1335420) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 7084306415907579953182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 137999850012710) (lf 1827037) (lf 1827037)) (lf 1112522164304265398)) (node (node (lf 8412490009117514285188) (lf 1144026466477916236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592313) (lf 8855337967672552390696) (lf 4362592313) (lf 4362592313)) (node (lf 1876131) (lf 7969732104954111623176) (lf 1876131) (lf 1876131)) (lf 3211529)))) (node (node (node (node (lf 286739) (lf 3359007) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 123154966773776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 8265006130714777223212) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 129753983303820) (lf 94568603549726) (lf 129753983303820) (lf 129753983303820)) (node (lf 130306960629957) (lf 8855337980866691924032) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 828752496758816804) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 774708755769425936) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 123157516910646) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 1130504671069667342) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 1108004263508508752) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220749) (lf 1144006675268616232) (lf 1220749) (lf 1220749)) (node (lf 105565532897448) (lf 8264961087021922041886) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843421) (lf 1130531062973005892) (lf 1843421) (lf 1843421)) (lf 2089211))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 6715371526736136437776) (lf 2751766537) (lf 2751766537)) (node (lf 1892567) (lf 7084369475098456277038) (lf 1892567) (lf 1892567)) (node (lf 7449927719) (lf 8707538819708075819020) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 100066832859176) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 954873080487510088) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994217999302828) (lf 7969822193439333613606) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731956877) (lf 10940039198) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319140) (lf 131954818023496) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430134423) (lf 1130537656821645332) (lf 14430134423) (lf 14430134423)) (node (lf 68727329169461) (lf 1153049062452035672) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12953313425) (lf 900815593925050414) (lf 12953313425) (lf 12953313425)) (node (lf 4362575925) (lf 7379472340983537303592) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1130537661385048152) (lf 14967038111) (lf 14967038111)) (lf 9445881521099734106334))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160357) (lf 6715398548333900709904) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270277) (lf 918829989817319470) (lf 14564270277) (lf 14564270277)) (node (lf 7047028777) (lf 7969822180245194080270) (lf 7047028777) (lf 7047028777))) (node (node (lf 13758472331) (lf 3211631) (lf 13758472331) (lf 13758472331)) (node (lf 4362461201) (lf 116559775957036) (lf 4362461201) (lf 4362461201)) (node (lf 16309199059) (lf 1080981566635507798) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735727) (lf 1044936275599687736) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243022085866012676) (lf 13422362691) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135802505339063) (lf 14362312790) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 90165322481691) (lf 123709622509769) (lf 123709622509769)) (lf 69826975031351)) (node (node (lf 1351717) (lf 1080963973643788342) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 6715425583125804515368) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 140754334629998) (lf 876645) (lf 876645)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 9371810759746200797200) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 7822320306140008218676) (lf 15772262603) (lf 15772262603)) (node (lf 7449960523) (lf 9076861015148939018260) (lf 7449960523) (lf 7449960523))) (node (node (lf 25840603750411) (lf 3391869) (lf 25840603750411) (lf 25840603750411)) (node (lf 11216124835160998084624) (lf 139649654702126) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 119311307530437) (lf 1130484879725854732) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211025) (lf 1153055657374416952) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777044238822162438) (lf 810734798842003486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515577) (lf 756691607138664478) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 1130534359494672422) (lf 1827027) (lf 1827027)) (lf 7986913369)) (node (node (lf 30239724216359) (lf 1080981565829988419) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559295) (lf 918826691282436136) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 6789149491433807593480) (lf 1990891) (lf 1990891)) (lf 3326217)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 6198817656675055681552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 900814491796176940) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1071931485487497224) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261177481) (lf 3539291) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154468903) (lf 105563719991326) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 954868682440998976) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016382146554406048989228) (lf 972867685371740196) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 864780748316999696) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 109964048269376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 1130531059349127182) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662547) (lf 1099005860212703312) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 864785697394393132) (lf 1302559) (lf 1302559)) (node (lf 499739) (lf 7896071241543333707806) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 1130538759554515012) (lf 1826911) (lf 1826911)) (lf 14020088513050675347516))) (node (node (node (lf 2483134469) (lf 3178801) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 7822176171160722800656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 7527136368864564609070) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1044912086343876620) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820592747806859) (lf 3178857) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 855780147877691534) (lf 116559507521576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418129) (lf 1144024264971616328) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574767) (lf 972868784883367974) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1130511268676403222) (lf 1777753) (lf 1777753)) (node (lf 134706416615604) (lf 9076897081329353392216) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1843345) (lf 95668451377198) (lf 1843345) (lf 1843345)) (node (lf 8389107765) (lf 8855211866882985787432) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1130534363923857512) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962468516) (lf 783705508321542160) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270217) (lf 963865986091106350) (lf 14564270217) (lf 14564270217)) (node (lf 132506789388489) (lf 1044913185855504398) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020234769) (lf 11543740460) (lf 3020234769) (lf 3020234769)) (node (lf 16309182611) (lf 1130493675550572552) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 1107986671322398776) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408787) (lf 14228414548) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 139653010145376) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647496) (lf 1130531060825522212) (lf 119311374647496) (lf 119311374647496)) (lf 135805995245751)) (node (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 810740300225347624) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 5239505895649074839560) (lf 876647) (lf 876647)) (lf 3326211))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (node (lf 4094009381) (lf 9371846788543219826704) (lf 4094009381) (lf 4094009381)) (node (lf 15772246155) (lf 1008905280899776564) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 828744800177422358) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879765196810) (lf 3506557) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12282405043) (lf 112162266251316) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319253) (lf 1130511268005314572) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584161873) (lf 1062957271447371844) (lf 7584161873) (lf 7584161873))) (node (node (lf 118208171532435) (lf 918821190502998046) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 7084324430306089467934) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 1130511270958104632) (lf 2056403) (lf 2056403)) (lf 7986683961)) (node (node (lf 88859811120685952419553314) (lf 139648916504700) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 8855446054063609479208) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 9002758780282980319240) (lf 1876069) (lf 1876069)) (lf 3326221))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 98965710602256) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943860034904130) (lf 7379481350381815316524) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 8560117987306438590472) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205138888510980100) (lf 3375445) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 7896161305839299887120) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 9371810780636921724982) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1153049058022850582) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 12080611380) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1130534357749841932) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 9002983993249698086980) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782145159) (lf 774711505823563816) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543145) (lf 6715398556030482104350) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 1130533261190987832) (lf 6510321741) (lf 6510321741)) (lf 1693418338862825560))) (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 7084261372214724771856) (lf 3825541159) (lf 3825541159)) (node (lf 1026937276696404100) (lf 954857687324721196) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369543845) (lf 1153040260990173192) (lf 15369543845) (lf 15369543845))) (node (node (lf 900812294115631238) (lf 3473761) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4228243471) (lf 123155906297886) (lf 4228243471) (lf 4228243471)) (node (lf 1958091) (lf 1080969472007602240) (lf 1958091) (lf 1958091)) (node (lf 132507057823917) (lf 1107975676206120996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973577) (lf 954842291477438480) (lf 1140973577) (lf 1140973577)) (node (lf 134702322573477) (lf 131954281152576) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384979) (lf 140754333843470) (lf 14564384979) (lf 14564384979)) (node (lf 9224480056519836713138) (lf 1108015258624950352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579351) (lf 1008900885470511148) (lf 14966579351) (lf 14966579351)) (node (lf 1564851) (lf 963857189998084126) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 138004682096720) (lf 6376054815) (lf 6376054815)) (lf 69826975227967))) (node (node (node (lf 78582687194285503361908741) (lf 3195187) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101716168335525) (lf 6715389541134645952528) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 7527172397661583638574) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 9003056020057410568204) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270329483274) (lf 3342697) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3154485289) (lf 139649252048936) (lf 3154485289) (lf 3154485289)) (node (lf 12396716465226405969936) (lf 8855446073854818779212) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503584177088541540398) (lf 8781623047872106397734) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 117661971955796) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401673) (lf 1130534358420930582) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 9076897090125446414440) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 954862087988478004) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 7379481348182792060968) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098192) (lf 1130537662727225452) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304291786976))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 7822239241346715402292) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461608) (lf 1153040261392826382) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472325) (lf 3424633) (lf 13758472325) (lf 13758472325)) (node (lf 4362412049) (lf 109962840309806) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610133) (lf 1130522262853320712) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372026984762366017710) (lf 9076770962947600744504) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136283269) (lf 16107044899) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 6420223629252828135454) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 140754334023716) (lf 778315) (lf 778315)) (lf 1144050111280365782)) (node (node (lf 125906229469349) (lf 1008918477656555596) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 8265006128515753967656) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 7969633025762309292040) (lf 1892581) (lf 1892581)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3227927) (lf 548871) (lf 548871)) (node (lf 100617059360903) (lf 112159850332176) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 9371729710346070769708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 882780299124572168) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152083120300036) (lf 3408215) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 130303739076749) (lf 963849493416689680) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 9371954895824997842998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564993069) (lf 747687703466000420) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11745239183) (lf 9664225296) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 112162400469046) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 1130485979371716622) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753663541480) (lf 1062968266563715152) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 963870385950048390) (lf 900812295390167080) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288703145) (lf 7084369466302363254814) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 140754334187576) (lf 8389369933) (lf 8389369933)) (lf 1024123))) (node (node (node (lf 729663413244969092) (lf 3227943) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 57728185999399) (lf 711647914283483152) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646727) (lf 1008900882853265452) (lf 1646727) (lf 1646727)) (node (lf 7986815079) (lf 1153056753664835592) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 94569274638376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1826959) (lf 918844283468480584) (lf 1826959) (lf 1826959)) (node (lf 1080994218402152620) (lf 9076861023945032040484) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5435957261) (lf 1080943082922860560) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025301) (lf 116561655005256) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384919) (lf 1130531059751780372) (lf 14564384919) (lf 14564384919)) (node (lf 8389566549) (lf 8781695132953935151192) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302673) (lf 810743601377476654) (lf 1302673) (lf 1302673)) (node (lf 2056371) (lf 6420241649148895789096) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1130531064315183192) (lf 17114603743) (lf 17114603743)) (lf 141304358953199))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160359) (lf 8855211853688846254096) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 9371846805035894243374) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 747675608838094862) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3244397) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362461225) (lf 105564659515436) (lf 4362461225) (lf 4362461225)) (node (lf 5839167571) (lf 1008922873085821012) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 8560172056890246201400) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 12886237248) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 139652204838996) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 1130494776941264932) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 1153056760375722092) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 8855220874082240544808) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 140754334613612) (lf 17248821465) (lf 17248821465)) (lf 1157564758318907584))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 7527136352371890192400) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 864790092823658548) (lf 5167996939) (lf 5167996939)) (node (lf 1080992018976014504) (lf 828743700665794580) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 11215908652483279650832) (lf 123156980039726) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 102762089264516544363790356) (lf 1130537656016338952) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211053) (lf 1153049060304551992) (lf 7584211053) (lf 7584211053))) (node (node (lf 47830836371463) (lf 1015875) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 7527028273677414498334) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 1130522264866586662) (lf 1810643) (lf 1810643)) (lf 1144050110474928310)) (node (node (lf 8412526037914533249156) (lf 1080980466318344259) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575929) (lf 900812292772921384) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351)) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3408159) (lf 548883) (lf 548883)) (node (lf 8486322024707362447522) (lf 131951059927056) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377215173) (lf 7527172396562072010796) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 972852292208951304) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 3391835) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062944631225090188) (lf 95668115193886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 8265060184905422045248) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 8707691955289546227748) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 783715955024183312) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 131953610063926) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 1130511268139532302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896979) (lf 140751984590928) (lf 7986896979) (lf 7986896979))) (node (node (lf 1810581) (lf 783720904101576748) (lf 1810581) (lf 1810581)) (node (lf 105565532881064) (lf 7379562407478526738462) (lf 105565532881064) (lf 105565532881064)) (node (lf 14832804045) (lf 1130533261996294212) (lf 14832804045) (lf 14832804045)) (lf 2056435))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 7084306408210998558736) (lf 7046766629) (lf 7046766629)) (node (lf 1761415) (lf 7379517380278345973806) (lf 1761415) (lf 1761415)) (node (lf 7986798631) (lf 738667310071709708) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 105564391079976) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388905489) (lf 963880279742267464) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 8560118003799113007142) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 10603749406) (lf 9731956873) (lf 9731956873)) (node (lf 1098979476296319124) (lf 13422788680) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16577716439) (lf 140754333892628) (lf 16577716439) (lf 16577716439)) (node (lf 134706483601589) (lf 9003074076237361938520) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15100797073) (lf 918829992434565166) (lf 15100797073) (lf 15100797073)) (node (lf 4362575917) (lf 7527046293573482151976) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 1130538760896692312) (lf 2089183) (lf 2089183)) (lf 9445881521099734106302))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 7084333429808762830864) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012101) (lf 8855392014166615818286) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 882783597659455502) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835723) (lf 3244399) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583834159) (lf 117659287601196) (lf 7583834159) (lf 7583834159)) (node (lf 14295916691) (lf 1080987064193646688) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 1062950674377605176) (lf 16175194287) (lf 16175194287))) (node (node (lf 1243039678052057092) (lf 13690830883) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107859607) (lf 139652339056726) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 90168208523300) (lf 123709622493385) (lf 123709622493385)) (lf 113039213249465437307715638)) (node (node (lf 55528894275589) (lf 1144014371850010678) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953575607) (lf 7379508369780556333096) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 1130538762775740532) (lf 942181) (lf 942181)) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 7527172381168909221904) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133265261412394) (lf 1153055654958497812) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 25840603750407) (lf 3416479) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 1130493675819008012) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695761) (lf 1153056756886061112) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777044239291965446) (lf 819744752982736926) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953558581) (lf 9371702681051725103134) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (lf 7986913337)) (node (node (lf 56628003282983) (lf 1144031961552699459) (lf 56628003282983) (lf 56628003282983)) (node (lf 17248559289) (lf 9371864816135868874792) (lf 17248559289) (lf 17248559289)) (node (lf 1925283) (lf 747672310303211528) (lf 1925283) (lf 1925283)) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 6346391609265000529936) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 9371846803936382615596) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1098953083654373384) (lf 15906676933) (lf 15906676933))) (node (node (lf 756683911430455428) (lf 3318163) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154468879) (lf 109961766567966) (lf 3154468879) (lf 3154468879)) (node (lf 1062962225558880396) (lf 8855401031261475225664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 1044925280483409956) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6420178585566483398790) (lf 864770297789153296) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 112163071557696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1130533258372415502) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1108013059601662032) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 900814494413422636) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516147) (lf 9371810767442782191646) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 140754334285892) (lf 6510338135) (lf 6510338135)) (lf 14020088513050675216444))) (node (node (node (lf 4630618117) (lf 3211569) (lf 4630618117) (lf 4630618117)) (node (lf 3825541129) (lf 8855193839290336739344) (lf 3825541129) (lf 3825541129)) (node (lf 48933703852101) (lf 7822284274044454305838) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908967) (lf 140746884251660) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 117659019165736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 8855392030659290234956) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573222) (lf 1044926379995037734) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 123158993305676) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 137998776270870) (lf 53332287348821) (lf 53332287348821)) (node (lf 134706416484532) (lf 1153055659521900632) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1843393) (lf 1144009973803499566) (lf 1843393) (lf 1843393)) (node (lf 8389107757) (lf 9371720700947792756776) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 1130537662458789992) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358904033))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 9371729694952907980816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012041) (lf 8855446057362144362542) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388457) (lf 1071934784022380558) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11611021453) (lf 3482023) (lf 11611021453) (lf 11611021453)) (node (lf 7583670313) (lf 139649520484396) (lf 7583670313) (lf 7583670313)) (node (lf 1089988771796639890) (lf 1130494775062216712) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 17114718439) (lf 140749837041720) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 16107143280) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 1130533259848810532) (lf 123159866687688) (lf 123159866687688)) (lf 140204310323415)) (node (node (lf 99517413531813) (lf 1080969474624847936) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 7379517376979811090472) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 630578719991365640) (lf 843843) (lf 843843)) (lf 3350935))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (node (lf 3020201997) (lf 7822338300747308433424) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 1144013269855338548) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 972859988790345750) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448981879765196806) (lf 3539325) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 137998105182220) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192107241) (lf 1071964470836330564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145171) (lf 954849988058832926) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 7527046288075924013086) (lf 3825655849) (lf 3825655849)) (node (lf 2056395) (lf 138001057972280) (lf 2056395) (lf 2056395)) (lf 7852597337)) (node (node (lf 88859811084653856798556166) (lf 86871082516496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 1008898683830009896) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1153012773199069192) (lf 7315726437) (lf 7315726437)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p38065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18cc35f90e98e921792871c05921c5439e3208ffaa18b431475150e5806200e401a8e6d1d36141c30c90e388c2109a870c7031d51437e15181fea1bb04fc0b950db84c22ae286cd0d50abd435e09f8e6ca1ab173c75450d38bea1b9a868c0390815433e46e86c2a19b065485550cb8bc21774864c2a503fd10262fa873a85df0fec17982ef0dde09ec75086af0d6217d423f873b09c21022863c3fb0c1a138c20650c58f5e3aa2861c7690db617ea815c459205543060878e4aa17f1c6c31185faa17b12c475150bb89ca103285cc5cb216f1584215855aa05b188c282902ca16b018c0ba8005011542ce01c808aa16339b4857c1951c6d42b61a4909aa15700dc0198e36a153227c3f950a780de02921b8c64900e610ea1b7c36f074e0dc2852c04902664182851c6170cd5428603380ad003140560e29014a13f01cc322852b0875427639d83010d69426e0e39082a133013484bc073014942560c7818d003e04340505093905e42464718802a11f14bc21d508d803e006c0c4508b8036062a844c1c7045a421e0ff9085a086022a841c63100d60802840c1c7027e0d04100817520ff20c446c8810a0fb096483dc467014d3e5e03f8f969f4f16dc36987b483230f9c7d3418d832200940c6474587021cfe1c38af88d6b1d142f5873e8d631ad42f486b0a0f3164c252483b91f6237c41d4c9d8e621ccc64e50778c4e07c283ac4fb0b0141ce38d873ca0e31c6c837c6230e7941b60bd814b06720e42834c62703e2056c0b2802f01aa10a278ec3df06d139968348e651e3a3c32835c145031539a62f385e90dcd39968348ed49cc7398c3c287811cc9398e73187831cd13c763c18f1c9c8f13742c04e4390aa231a720c61f1f090a161428e430f023902142c7850f06391a0edc1c5007a0a140ed5069a0d23c4c3c08ed2a0d31e143bf8edaa0cf05140b4506582ca0cda831c0b3023d418605980eca0bf1e543e5476f8e361d023b5c76b0be21dba82ec1cf20b7192c10e505987b23eba82bc5910b2610a282ac90b10a70e944308852909b23a442650538e9e1d2c58d50518c861ebc3b4504f8bd61374214859902ba145a826c4d50e4d412e0e8826f005d3cf61a182009de7009c2fd4ee79de61e043bf8ee69de73bcc3c28f3ca0930bf41d950478eee1dd47705045839e191c2fd504390be1faa820c24d0c8e01c410c503f80da404a532d03f14ca1cbc531503f8e621ccc54548218112208481ec8f10fd921064718840a077195c0ff903990be22f281bc8ef107940d647787eaa06709b415e4d359b160c5469a50318e5e2f62817c4ed11f2222e474888aa05b118c815c04f084d40a62fd87970e42160247ac63b0ccd1f8e47a87e311461702473c8f90f121f963f288e6a04f0ee43ce50258b121e6a811c3fb08152f7e1a18bdea04307140ed479d8f1e1e7280fc06f0141407611f8a008f371e3c3cd50178f2e405a80dc3fb0c06110420550199f42208a80bc71d0b01405618a860500820772809c26d016e047a808c5bb07d21eea807c59708221272806c7950b661d8c3dc500b877e1a643d05009915222ac42e500787ba1eea292c5251f222062054c1cd009a1894196825303dd029e054801b014d401602c84228fb300643ec87d6a007170c3d69001920222827ffc3e70f793ff630c84208cd3186c12586689ff7073c1ab824f04353fe630281da9fef14b421d44f989f2142c2c04ff5816e0ac408f4ff38b2a070a7f8c30507653fbe2cb84a09fdb0bf41b54feb834a3fac08f4f1f80b205a276ecf1f1da63b543bc8edc9e3f3fb4786877d1e3d3fb63c2877b1e293fae014818a9fd3173c0e14fe7828a063a3dec7950f793f960e6805b005d3f8e30f849508513f862cb85809fbf09b41484fdd91e2201a469c8ef11a53f6e69085809fb33f4445f4fd78c4e016c2124fd5913e21aa7e9c1a5031200a408f4fd191e220827e7c71b0ed93f360a383b29053015c19881688fbf1f7c4144f939f12103240acf9310293f2e2c98faa9f930c9c312871f0e853ede7db88149f8f1adc16147e9902a1fa47e2c8a10b853f0e3ca821d0c8e192c3de4fc1839e08727dfc14b03113ef60a281889f7706cc54e4fb9823a0b0a7dbc90311413ed60b1815d005d3ece3728fb1823a3ebe13682c29f5b165c28a4fab88e612727d4cf950b853e9e3ca85b70dca1eea7d2c1cf0c9a08727d1c8671f43238c3fd4f9f91b22022467c8e3119d3e7638d873a9f37164c24e4f9991e221927cbc64d043520e647b88389f2b3d6c451488d911a3e4e48188f2912722ac4494f918fca22427c7caad1f1b06c45954f8b90d6227c41347b78f2a1eda7c4c86511e222fa7c3c731077a1e7a7c2c6790d5d3e0e42488e911f13e0613682be9eff18f43324f7d84da1aac0f182928cdf179c3b4466d8cda179c3374f7b8c861da27bcc90111e53dde3988afa9eeb07440e983b29ee709b414a4f679ece29ec1708c1a9ee33d941f84f6f83be0a427b6c4cf0a493dae17e8f6984da0eca7b3c2e305da292a7b2cf5b10b13d8e30b86649ec3188c21348af903e217e477882a8fcf1f9c42f47d58faa22bc2f24f5f828a00ba7aec4d30a2d3d6e47b88f49eb3215c7abc90310293d56484881b9156206a480c90312013d4e480890310ad3d460c985a3078e06822e3c475093517162e385630b89) (ReplayFast.packedGroup 6 0x1602833c2ef1d3a43ec74780651d424444833808aa23f06940c651119d1e0194040825b2236022c8888e9aa23b16c42c0511789d63a9287dcea10c7a073c1778e9d21f6086c88d83671d3639e401c8063011644463f688f121fb219487b50fb85de3a740e7863d02423564093812d1c9638dc0d58e9b007243dc4358865113e23c446d87ed0116018c73c83670a720874258876b05363a8c3d286730dde1b1287bc03907f604b471b840d09ca3fde0ca8e6c8357186422b81aa85df18f422d8ff6835702cc0e78055084a109c01784970926135c2c085b10356418c2db82050ed505de74f817705de432c177821f0bfa190438cc6670cd6115c74d8609207a3a82287c60d1d490bbe2ed85d30e3217f428790f71d3a18fc17790f9220e3a52177c5d30bb60bbc38cce8f00ca4442177c50f220a40f43f9889f10861fb44788865039e17f428790f71d3a18fc6ac866508ae3a6c01c860d1d4a1c6c2fd86790cf619f4751835f1f4a1c643b4829b0a6614dc1f382ef0f7616041f58f9d0b221f421afc35f06ca0eca87bc63f08b643f2287c5fd0bb6174c75086070c123a9474d911b0a1e3a7487b8ea721f6019488b8e8ea1f702343f9889f1066445c87d8e8ea22f093c3be8e94a1ef18fc22b843b0b6219947508d590e3614e42998e7900c602343fa87f310aa227c46e883321ea3a3c100833d21ee1da287ac71b039e42fc23c85810a161cea287c4570a0a109c7fe805508e612842c9856082ef3a7c0bb850f21ea1904865511591e222c42f250f58c2a087c87a4921839e086a287d0cb12424454753821f22363a6c74e863f1d42073c10d8219047e0cf41ef8e951ff60d3c73c851f0a1d445610f911b1d3600e474e91151d1e01941168e95222e0aa288ac63f043e073c88a821aa23718fc22b91198c3219aa287c0631ab20fec01c80870fda1fac47888ef10ca202c205840d02ea1224272813d1c6e143c736511586b2445288bc671010d445611f8e94924318fc750821f08b610ec335866d214614bc29685ed0c323a9473c8ea71d361c4c03183fb1242086486549218dd20a6c36b8ea30ce618cc36188d511ba23c442a88b1100a17940098921218303ec8605113800603ea865c2291d1d05de74f90cb02ed44062158ab8a19718fc8658ea722023a5487c8e8f038e019431b9111811a443e3f9889f106643ea886cea30962392a87cc61521f13cf631b8f3ca203440474e90cb220f1df47535105811a000404750cba2023a7431f8615220e3a3c032808d0fda1fd43f988f110aa227c43288dd1066441474a82a91d36115c33286e90dfe3a8c31a90cb054a1b0a885c4570cc9441e31f81cf220e3a54127910986b2086a883d1011d3a441c0008063011e39e43f6853906ce23c44328718a20f440474e808d0fda23c443291058c7e18543c18ea91d4a1c147ce866509c2115c74d910387f600e420651018c7e116c87fc61521fb40f433250f9849e43d681e8666a1df1024356503d8e0a3aa20bbce9f1d4243bc74e81771d1e019481e8e95011a419e3f9889f10661fb4478886521ea43e422b8e9b07f600e4206840b218e139415484e109123a947368ea71c6e0cbc1a4805120ce39e287cc065038e18fc87c8ea70c6e43ee0ff90f1a1e20a9475150f980ca071c1548e9b0c32199475487031d4618d486450f78dd21e943698ea30ce60a9436242a987f60aa287ac065038e1fcc44f883321e708040fd863521e23a8a154c039081a431c27282a91d4a0cbc73650f1896243a61518e4aa07b43bc74e8065011a1fb447888650fe6227c41980650efa1e0c7548ea71d4a1c6c30b868f067a0d0438c88e18a7239e2347c1c70c7e080431a8ea30e061ebc332868388561d9a0bbcea121de3a7431f81cf02ee3a547fd824f1cf2086c10c8063067a0d6414d808d1d4e1fb43fa87f30fd6147c4788855113e23bc458886511ba210c4058175002e0054002824f0c7e1dd47528ea90c2e428c33384570dd21c0c74d82f11d46102c347863321d21b020bbc1cf1d4205dc3418fa48edf09d41d947198c7e10ec3b684570e363a6c27e8ea48d073a848778e9d0c7e35643be87831d523a9c75286170e3641442fd827508f21a12338d03d10c9143e028802f016a0eca27ec039218d0aa601c840d218e138475286170edd05de19e90ef1d3a073c31f877d0f063aa47538ea506ce0d7c1b286170e3639e42fd8063011a1fb43fa87eb11e2215447788b110ca237440581770bbe0aa40ba851b21e610ec01c90f085531c6c6ac813d027e39b428782a90a6614dc2c0868307650aa638d87670f6211e42c084fd09bd05de3388ea71d4a1c6c30b8ea90c7e356487a851b0a6614dc0bb8175002a04fc0a181411cda143c2c0867f1d46005c3778d570bca1c6447088f7120a1b0c35f82a90b521eaa287c50f0e7543d63b387a50f5e3a8c37786bea1e718fc28d854108761034878c4571d3543be31f845b087614bc2968e791d4e018c04687ed0fea1fcc3f588f110aa227c47788b111ba20cc40590eb1d1e43b60e3863706920802875c63f08b610ec2968ea70a5e39e40e790eb067a0d147cb824f1d2943ae31f845b087614b4753852f1cf2146c0e790eb1d2a093c10c866d05361ba436b8ea30ce618cc36150eb80c61ddc0ba8ea51d52005c00a86170cca1ba43818ea30ce6)) (q (ReplayFast.packedGroup 6 0x3a9a10ece951bd608746f58e9d220e3a7474f800b088e3a6c21e8d590c7e01fc21d85b10a66448c30c90f4843b3a7c03f8e9505de3a9c10e861722a50876005843d1d3e18fc3328e95047e01fc8478e7900c60bbc7538345211210ec28d821d1c96049c04287eb11de1ffc4058175002203ec1558718843b002c21e8e9f0c7e3a5403f908f05de3a9c21d85270b623564254858122a6073c6ac9151043a0adc1588501213a0eca8a9c7771d4945462808ea90b9642741b683d707c61f2a88bc7030e0a445a466c8f11199453e2398580a29b013c052514b81f6452647787fea28f238c46b486b8506182424488089027002c21e8e9f0cda1ba433585fd0c2a3a841418489102621ac44f88d10d3a19cc38c5145a06e0bc28a1c137038543de0e390f6a283012c052513f8a0a157289ec83510aa2372427c619109d204e30c8e9b0bfa204c021840ea27706940c55131854607fc41788e3100644cc07d80ad226144e60248e36a26f04dc8955135826e0282887ce6d225604848875133824a44c281ec6e9001610f474f903d05e23a841419131a0ce38da897c04f0141438e10c90e1821e029a427c50721c50aa6481884f074900562f2801502e9023621e80a480173a7c005912f00f2392c0398deb00fa39e403f8e8f00be023474e8229024e44a488283490fda1fcc75388f1113e219441990df0ba618d41548ea31d364384885408d88b6071c31f8229024e0a8c04687f3113e20cc86f81fb0c6e18d419e8ea71d4614b43b5876d0da617ac332512f80fe01e472580731bd601f402f8e8f1d2a08b473c83412251442e31f910aa253071c09382a3220a410c0fd51179d4619cc75050df838e08a486f50ff8b5a1742840c71b0ecd204e30c8617222e3a6a3fdc8551025002e74f800b1bd61fec090845f2102096405350818c7e117c21d8e9521fe3a5431f845f0876146c0908e79225e3a74894821f04a23a3c050895511c201ac027804b1d3639b40d585d3210144a63358617225144be74a863f08be10ec28d82ef1d4e44ac73680a7225b087c1288e8f00d618dc840512b80960282894ce9522471e0c75247fb801637ac3fd8e9ea233073c7cb510f838e04e409b8e371c9602b415180690406424c07d47fb8c7e117c21d87fb211e14e474e8ea7221e3a5412c90a30eea3a92887c63f08be10ec3fd90ff8a723a9c847877d1d391fee31f845f21fe0964851911b0cda19ac7528e9b0dd217f430a83fb1d420294018804b009239b471b84eb091210344358867113e238c46887fb05061a740628673015a443287fc63f08be356474a910f1d3a254c3c1877d1d4a3a9c75486170e3643fc33285fb04a21c1438184791d1e3a8c34282a504ea2b9a887c63f08be0bbc88c80a52146012c88751199cf23a54753834504a20dbc58650cf906a3a8c42a8635054a433a888c04b013d443e7368e951d4a0cec18c8afaa1ff3a5433586411d1e089c55c50f9809204e404f50f783fe0bcc81bd0371055419e024813901411c668708ea28bb719041288465223106ae02184e5027e10340ba886302ef23bc405400b9d3e05dc0d5863f001617f42ed821f0e31176e84485db0ba6201c7478065221e022a403c63f049e446c74d860921f23a820d5ce95047e419c00590f71d3a06ac73c90ff220d055e478880702ad43fe844863f0bb6174c29c843b08ae3a6c3068ea50e361db419e83671d1e019489441ab801643dc74e908900c6022c3f687f311e2227c403883321fe3a3c0d59106a1ff176c2e990fd868208020d5c1271c9642240908d5903563a6c0ca8e6d09ca04fc0ab50f7a11218fc2fe845b05de423c21d866b1d4e39e428d821f00c60d1404587eb11de202c87f81751d421ddc09f86091d4a39b474d850921c543ae02a91228a1f141c284850f1d351d0619785090e81432e1ad8394a17b11cc2594f3d838e3cf2844d0fd215523861a1834111c23a9a843c0650c6e4222833c12d1c6d2026339869c8017002c40490ca90d304fc0ba48098c82073c005821f043608641ef8d59047e049c74a8e4b069e0ac41d9400b9ab2419c032806300c204b47478e791c9638dc0e7908f01663a7425484af224a3a6c87b886911b220240058e6d210b01447af400b801600042728156a0cf419c753812121d63a3c8438e372156048c725912b1cf2421431b81c703fe42f41005087a22243f48338ea721d63a3c31b81c7024244b473c81a520c60a6c843508f8c7e423a896d0fd225718dc0e383492253421410051278b9a140c2b050eb825a38dc87590fd8c7e35640188039006a3a6c736861908ae10942138497092610ec27d911ca1d743ac888508f88b6423a875c12d1c6e073c6ac80b3095212bc8928e9b01161fb487588f121fa3a72892c61900aa115c2128427092e00bc88fc4d70b0144460938e4aa1d71fac477880b0fea215446e87ed11e222c431f845b21d643fc75050bd867a0a6c7e95067a0ce049c0968e4b1c6e3fdc1778e9d223e3a3c88881c700ca43c48928e9b055221ac44f883303fe18d485e51258c2a015422b91238932109288fc2ef1d3a3fdc0968e37024e392c0908d5903563a6c87b886511e21fb488f8e7900c6022a88fc3670a72447a0d5c1ab22353fde0968ff71c6d448624b84930b01442e30c910aa0cf04b471b90671fef00d47fb50fb8a66) (q (ReplayFast.packedGroup 6 0x3e9421d818d0536047421e8455033a392c74d8061024e00e407f8089206a1ffa7c9c039000a090c462889f0fe6102c044450f80fe1934721843d0a1e3a9c7c990d5216d3e4e0028e9f8a12210a287c1cf000a090c1ac876b20b61b940c88ea30b9e18b4379850f0ab5390e00282431ab2449c21d85b10a5a149c75385810c5e129c75186f31d52173c2b085070a1e112474d450f800a1384283850f1d36195c1fd80391f25102e09690ae801737ac03180050c9e099412f8243001610f403f84551d360fec301803901161fb43fa88f110aa219446388dd081611fc4588ea70a5a172a458c00508aa3a6c301843d0c5e195c3b986e90df21bcc7528ea11d4618743f8c6790d59172e0e7800506b2416c3b5829b0dca1e94751862d0de61b1a005cdeb000a193c132825f00160cf403f864d1f4a10ec2d8852d0a4e3a9c36487f108923a6c4588561000a35643b98ea91d4a172c311858108e61082458c0050a0a210e3b98ea49027390c3fa47f18e9a2ce2364c6e51ffd17363f5821d81163fdc882400d8df2195a005c063000a090c6ac800b1cda00d409f807f0c9a10ec2d8851b0a4e05d440888d90fe2022c0428449024e3a6c72584a90b0213fc2e6400b80fe19340028d59087616c429685271d4e002c2248e9b0a0e40142b08593229d002e0028b0d07161dcc75285090d690016005843d043a00146f580731d3e09648a08e6d22363a6c1fd863f102644e40524005801a08a40068065038e3a7c31f800b087a001473c807d218210ec844908f1d4e16c429a8e9d0c6e111c74d90d7218a235c0ff4005800a0cf400680651d3e18fc005843d1ab20d2475388b11d3a111c74d861922161ba4872801b00f2109c2128e4b0b2e049c15188430d9242ae29b90fa8d931db47e7876b0e42145c2db86c89087124c2488e3721563a8404282830fe60bc444f8842a1cb3a7c0058005001a0d2475388b11d3a111c74d910b0c320cf403281c70c7e10f46ac843b211216c429986c91cda04fc86b90c5010a1fb43f988f1113e1f5c41981ff0bbe18d400c8ea3015612c436984a71c961da485085f921e9431674f8619001610f46ac90c4a1af43c400648b1800a0cf40068065038e3a7c31f800b087a0bbc29680790eda1dac72585eb0cca1b4c4588ea3054618d40ff50cf906a179442a88b6900701f484740059d3e001430c8e9b0072003403281c7100601e47258127054607ec46bc82b11de203e3f580849007002c74f80050c323a6c2238e9d001a01940e382ef11ad00160068065038e3a7c31f800b087a35644018ea70c6e080441588ef0fd6203c74e84471d36001473c807d087642242d88535010a4316093812d1c9638dc25480550b0242c624b8424800b002c2238e9b001a071c0328637040220c446c8811105623bc3f5843d1ab2147c0ba8005027e02147368127025a01647258e37084e1094249850d09f63fee2578580901f00340e3806510063a9c31b8201105623bc3f58e9f21ca203c00681c700ca200c46bcea70c6e235c10045cd8b9a158246bce9f211e39e431f800b087a10ec28d90e510622364408882b11de1fac0068065010a05d4096813f2161200e005843d1d3e18fc0068065038e430473c90c51d3a111c74d88d700f2392c15181fb105620bc41888ef11c623643f5880310223fea46bc00b087a3a7c31f90c11cf200340e388d71022236441890f2a18b003403281c71d3e0bbc458807921d207ea860c07d0a7210ea7fdc00b088e3a6c006806511ae01e472581270546444c04248d79d3e18fc005843d1ab210ec28d85b10a6605d436490d6916320ac47787eb001a019474f82ef21ca203e03c8e4b100f049c042400d801a3a3a00ac6c30bca235447888b0801b00546f5821d1d3e18fc005843d049e428c752807f039e086c1ac8ea70e26086414d85db0cda19ac4038e9b0dd21b5c30a83fb1d463a8431986730d86235446e88f110aa22c440285e5001a004c3ba8e9d20fa0484860401580fe3a7c31f821d1ff639e4031800b087a093c8518ea5039e086c1ac8ea70e260cf410c829b0876146c88d866d0cd6201c74d86e90dae18541fd8ea31d4218cc33986c311aa235c47888e31162203c00a503d8b2e145a10ed03d1d3a3a5410e912291c30a94886468f80d6071c15181fb105e20c447188d9100620440ba9133055f004407d421da07a3a7474a91071d3e185c38d8ea9043a3a3c74f863f001610f41578073087614e473c806b0cd61994374821f1d2a23843478703222e433a81ece9f055e01cc1778ea71d2a454c10e8e8f1d3e0abc039908f1cf201ac1778ea70c7e002c21e843b0a363a5430b90a30cca087c8968f3d1cda20ac89588ef024220f481e813721d11c6619d831915ed1b2602c8427084a14348a742af9d2a37ac74f915100fa01e489286171d4a1c640058e9f0c323a6c2238e9d0c2a3a842f58e951cf2087474783411c9608b4032863f0a5a1d9c3d290c5038e18d41578673040244f43645125843a3a7c31f800b087a44928a8c21d1d2a37ac74f800b22a23a943bb8ea705de3a742238e9b04b6446a8a8c00b087a3a7c31f821d0c2e449612d866aa007168480150f5a24a38da10ec00b087a3a7c31f807f1d2a0874128866b0c2e3a9487a87831d3943d674f800b087a18fc33586171d4a3a5417787198eee) (ReplayFast.packedGroup 6 0x237485085e10d863a8c32a86d7132508be00581791d3a00ec1268071039e39e40338e4b0c9a117487141798076002c7218558807739e4747822f00763a7403580050c62002c0bc843d08b23a6c30188e11d4619143bc877f1d4e3a94754871b0f5e1a0a29bc06b038e21a483f908282f300ec74e800b00d6001431881c71ab205e41a48ea706e214dc299822b0d1e392c25484b10b023a8c37982a503fe20d442a88c711ba1b0c2ea86730cae3a84222877f1d363a94027850b1fc51a3e002822b001601ac0398631038e44c20bcc06b00763a7482d800b00e600140bc821f213620c446c881110d205d4736813d009602843478e4b096204140878ea3005e0a944a14179a0b6002c039800522820294736804f1d360fec3018445035500ee005806b00e6001422e90391d4e0d24115909b106a20c442a88d911ba20448448ea90076392c0bc91371cd905e6005813f02f2067409b83f71fd100ee005800520723a9c318834900e61174115909b108620b447887d7221e002c22e8073038e04fc833803b1c6d210e005800507f63a6c8168842a113001400590391d4e117403986310a3610ec3228ea30de60a943a586c6845f002c73c8e8f00d60014844843d045e3a742228e9b009e427a82dd05b0015427e002800b00e6193c12e80a4845f39e4005903906de3a3c74a8341000a08bc327825d1569422674f840b1d39416e28d851f06e23a9a820c0ad01f520ae021882a9d3f002c0028d591d3e40e4753862f20821dcc7548ea520ea3a8c82d8e8f11c308ac470507588ba01cc322909f0876149c25385810a0242e282dd03908ba01cc0e7824d0c9a10ec10c852b0d92173c1fb87caa0833a54002800b2077435481cc45d0a5a0dc27cbc19d03853e4e30f90ea807700ec8504f6b87be3daa6f5c1451bd5086e005824d00e2073c0028d590de63a8c820864705660ae41a7821a9d3f002c00286010c063a948168e9a9c8701c412687b0801b09040064741845e1d026f5c367031d0d3e1a783b29aaf0fdc0e14d5588e61282360c6430d8123860e382a50de640ea458d0390cad22460278463214d22261ac83948f63073c3d8486591ee2222415c3fb0c0642ea405c50d20e910361fd840c8fe7129c2c04201838e08023a0c1c70c6243f2360c7af0ecd172e0918088843b01ec0e7836720b5023e30e8f9c801737ac005808f043a00141218451220108763a08deb0016023c002864f04be087473c85390ab31fcc002421d800a11441218063043a00143f9807f000a090c22887f510aa15647d2829b11ba231c32680050efe3a94754871b20a21da475187a50c5a1bcc36085d50cad156600283590fe5102e2ac8004811f00146f5800b08a2090c3a0808f1122102c73c807d0b9a3a3c2e5882b11de1fac4058e6d1fce0d6c3f945cd839e4392205c891000a1144121840b1d1e172c41588ef0b99172e0028631038e090c0ff90d711c1102e0e78f9706b23a9c28f8abe811f1d040028deb00161144121864f04be01fc2058e7906ae172c42a87f51fce39b401a8865011d202e01a808a8b97172c002440b80fe001422888b11cda202c20548b180c600142288243006a022c405c7f510aa172e2e587f38ef23a9a2e5c8dd0b951d06002800b0ab31e1474a450f822a00ba205c0050486102c88240b1838e4322005ce9d1bd60014005843d08923a6c058852d1d4e00143b98ea91d4a173c282856081633a74005843d21b1002e74e800b1bd60014121850f1cda00d40588e951122156428d852d0a5e3a9c73c813f01161fcc3f58741113e23bc4c78833101642b40ba8e8f067a3e5a2accdeb1d3a002c2878e6d01623a5401a85589123019487481cf1d1d219603e8d59024e04b47258e37034a062c0a687ff895212bc0cc85808e831fb43a087f48ab33a740058deb000a090c49c8ab921d2022c2ac87ed0fea3a9c3a0c8f110aa219446387408ab30014121808b0c92422474781cf06b23e5a058c0351d3a001412187810ef63a94753871b0a5a19243b680b11cf20d9c7478065011619248448e8f09d3073c1b38f968163001486a8035000a090c031808b0fd623bc40587ff0fea215446387ed11e2219409f8e9d1aae35543a38649211242bc7478e4b039e3e5c2ac807f0432049c19e8455053605d40b98e9b0b4e0fec301840d01f6133c27480b10a4615ac44888e91131143e74e800b218a3a54287852d1d4e00143b98ea51d520cbc1fb83968a1f3a748628e951bd60014121850f1cf201f40a2818f067a0d5c1ad8e8f1d4e071c3188065040220b441a88f110aa219446387411d3e15723a0c005048611544588e9b08fe0fec30190d08a1f0014031850f1d1e390c2f885e70c921d044218ea69c87001412190cd211202240938e4b00f242bc7218f9308aa3a6a844c0050c62090c3fa87f310aa227c4638833215e4222874c06500c63a3c73c90e586ae3e5a86bc63121bd431674e8005218a14b486ac77b1d4d431674e80050f023a9475485090b9e156a857c079000a10ec22a84b11d363a8c847c6030c5a1bcc32b5089a1be392a81ac12d01111ec632591088ab3073c002864f1ab21e043bd8ea51d4e3aa438d864b0ece1ec43d78ea30de62fb438587bf0c3a15642fd84f70a023fde33d858080170014327826504be37ac121800b1cf201ec1ab864d0a5e)))) (q (q (ReplayFast.packedGroup 6 0x29a87dc43d00da116422f8f0b1e8a3c9c11590faa24b01240504fd38c763f4a87ec2a521f9431679c90c51cd64494897513d809a0282897c06d227a44bc785513d814e01b405f9131227a09fc757825304ae44e4778513d81422b440268298a2731e147a251378c2240847c5840ca26310fc7935125a18a39ac03680bf224a44c422c845f1e163d14793849f0dfa12145408a3b0e1608ac4778ecaa24b4494898c12f1e4d449610f843d1d12449476591311de2094c12c8eaf1e8a00f413f86050c62225c7e888bf0cae44ce37e8f26a2630dd41a0836f1411449605f8249224944b6320861b224f248410c81ef1ed607b2862d127024a4312894c62703dd431605f84591e163c9c24f90c4a24f049405f807301420134892ceaf053209fc5015123940a282c88bc2c91405443e31381eca21b116487a510b8b6242f2884c84f1e153e7e026809e904b3e7c4124be186ea0dbc1a08be0a20f01143028657117e3e647e89023204211fc13d90a4a1fb12c47a550fb8c6243f487d91018266027a87ec04921f7392437e8e9ca1eb3c9c785822b1cd6411e3189046a1e710f422a8f0b1e4e1bc472550f18c6208c40ff50eb887a113c4728f44894b193c793803b22320a6c341821f02f204c437e82f309960fac2de87ce893f127c2b884a4a1cb1aa438550e3839e193487190e51f8143a615d90e78c8e3f02080c145020241aa477c2bb11dd4396017817b023d438e102811d03193a7674e8d58a1c3137439181509d3f121474f8d58a15f0a3433e90aea1bf0f5c1fc50c38b8220dc45145d58baa430a86cc2fd0665435e3258218a1ab065419d50d184ea17ea866c2c3075a09cc01781511f2f15d42bd84b281ff0bcc07e83eb1f2d03f607f800901f943261558a04a18b121450750c385561b0a860c511085142ee2dc81aca1731a04857c0b504f142862a28b52a13f1824056803f05063e8e0628fa3204542562898168a12718ec30a86ff0ccd4226241901aa1073d8426350778b2e41b6239849aa0d30f8c1d9505b892e10a2827c06f013d1d060358740a09b151450950478c061bf432b88bd10be39b281dc3450a3e2c4a807c473201d405636b870ca023057c0a84d59807e3562306c60d081940362838426a01716e41f081aca00f0a8c0ff4ff9809e186421248f1854623c27fac63d0cd53fae17f81509fd33f744064fd38e0619927e1c25100e2028a7ddc63d21013e9e0e78647124200bc7d2c30302a13e1e2758caa9ec321d44334eab8c3e3552754c5111ec13a9e03988e49d4b16ec0d64ea388ee02f23edc7db10653a8624290229d3f219c43a86fd098d3a767c48e4a9d37392c3018043117e3e642064e958a8a2cc2747c47f098d39e623d84b29cdb01a4151863103fd392e30186569c6f191421d4deb8c2a19926acc4852035264e30f842492071bf437d8eaa91ef033401748f181f6424c0ff48ef8c8e0862474c64d0875239631f843a91c703d43ec48e1828a41b246fc643218523661149128919301d484a48c7839a41a245dc63111c100362ff800c917311848a648b7803e413a45ac0751fa522ce03a8fea9157073c7e148a98f32160244fc07b1bd5227603090d690d71bbc435489b80ca437a3a2c3eb0e8922663b99046912f07147fc48958f1e402a442c1bf1f75068e0c981a28f471e3c3d141d9838a07620eec1c503b9101e1fd8406881f0fec20741a1832606820cfc193033d080e0e3820283f7071c0fd41ff838e07fa0fec1c703f91ea63c887a88f571e443d548618f1e3e1a3cfc78f0f3d1e863c787a08f5b1e443d6482b888a20aa40ec8611039211e455884690f722ac4544855915621ea3eec8550fb9211642a8844900b215440247fd90aa1ff23fac8550fe91f4e44f87d28fb7227c3ed461391be184a43cc8df10f121be46f886e8c7323a431c484991d2212233bc8f70ced20de47b8836874b23dc1d2487791ee21da428c90310a1212e481884a9103236447247e191c61f8243ac8e311010bee47882fa84d723c413547f991e21fe200cc8ef003119de46486768c7322ec31c46139172184a2f2c8b70bc921ce45a85e490e322cc2f2456b913a15aa434c8990ad5214644a856a908f226c2b54837912e15aa268c88509a111c643a84708fc321c423847d390e611c21d2c85107490bee42382fa84d720dc13540478fc2011a00cc7d300311f6e3ed80188fbb1f7400c48438bea1aba41ac1cd20ed20c63cb904c83b7182c0ed48118f2a3e9a3ebc23b20291eee3ca90068cd3190433447b980ee3fd2393c7970e4d09e60e882788f6b1e543da46c98f2a1ee2347c7950f7508660e78218842f073c10b41f1839a07c20f7c1cd03dd07b60e681ec842b073c10a46858f321a12184c1d306111a0e2db86c88cab192486045e180f6439a2e6c3e3201915663ca9010807701fc7d2400b875a0ea41b540058076002c0028e9d0a5e4362080c101005d002e005845d000a3a72205c24d0b99001601d80050f0a1de43bf8e951d4e3a9429c8649045f0d6c7e7403b80763a540058005045e40ec74e422f8076102a10dc571096505e636b870a8077002c01d8071039e39e40028e43049a3a9c31781791d3a08bc74f864d08ba08648a080a5014e0a6c8708e6d0062013c02481211c96086c09f8e9b1c6e02b41fd80fb1002201447888550fae) (q (ReplayFast.packedGroup 6 0x39ac03082ab024e17748a480fb015a39240ca8e6b00223bc40468e2d1e96177442f80af1d96093c8a48061024e0aac07d80ad1c9244641a8833d0c8201fc10c85e11d12073c0bb85d7010e39d409f80850fda3e640ba851b11ca10f422b845b219a3c2c79c8053221a184475745dd80223bc42eb808d1c5a049c0308087101d175e0468e2d006200dc01a8eaf1cea0fb612a861b01fb0cac0f74011811a38b409380871e9600440018039006a3c2c73a884f1e7203f43f59105061b113479340fd811a38b409382ab00c2452a057c6351135004e18b904280233d2c6e58dc9010e0aac0468e2d024e2f6c03090c50fda1fac46987ef1082452407e80fb00260044057830d0dea3c9a186cfd105e20bcc2ee83b707da16a43d58905121220e41d2881b050e0c340d081dd067e175c17d45dd8d8a17743634bdb811a38b40938f4b055601840438033015a2f6c862c08d010a38b283dc6112045410e30781dc9d431844750447588ea1a12415c2fd06d92096412815888cf0224231d04303fd021e7a5808d1c5a118c4158f4520f6021c724805308cd41ee21e821f011a38b411482351d963abc320861b0cd5021e4158f45006202347168229047e08d40968ecb1de23abc2f0805b1d123c2c03180870fde21d47938fc3811a38b409686f5090a131a74fc63f08b619aa5edd14b0fd52aee03d912c9123115c212482b811a090c71645db8c9a0862231c08d1c5a118c233c2351d5d118e0468e2d08c608a47654463843e02347168dcd04863d1403f912c811b0234231807308ba419a231c463043e176c778824d1d96119c744806b04b23d1431882531d5e392401e827f112e207c42f900722bd118e2318f268fef11740524463811a1fdc0278463212d1fde724812f08ce3a2478583fb007e121487d87191cd602b4033807308ce3a247249141014a39d4026813f1d5e071413f80190fee031238cc137014d119e724808d0e322244785882b087a119c7938f45025e3a7a415ce49011a1c644488f0b214e01347578299105609fc7938485093e2eda38cc5db1de2087c1298259049a3abc7a28ecb0c0a09fc8b4881f1046217c4208e6d1cd63c9c37e812f21fa0bc22edc08d218a2aec2ed88031d11176e0b58f270e32392409785db218a0dd412b82511d5e0a64765836f04fe0d0452347198bb60234862846706ea01247e18ecb1576095c80f8e8906de0d045ed8f0b205a213c7a687191ce92f6e86280491576095c75786110bb602342338fc31d96456c5ed9161105a3f448b29150957741ec2edd1310bb604e455d45dba2b643141ba808d0bb62244765836f1d120d0455a4abb9c92456c7938f0b093e121455d5131a18a094476591570242456c5ed806911e202b4898515ba18a373411982271d5e456c765507b811a41ec862cf45218a3c9a7c4d0231f12195a862c08d08ba090404687811e9a40b47858bdb08821bf474e8e49218a3b2c0389066a18b090404687811e9a40b47858bdb08821bf474e8e490092411c735806d20eb04cc0504bdb811a37345ed8f450f0218b47a68f4f20ea3d2a5edc62b011a119c7938bdb043e08cc335861b1d5d2f6e04690c517b63b2c31a8f4b100612c47448e6b00d60d048b5c2a303f52f6e04684670c56174c1ba8dcd00e2176c128915b1e1645048518eaf008a39d419d8f4d22ca0c542758bd7104e2f647ea840f11d212d42a88bdaa18b023423385d31b9a20b44178fd12122431476580710bb609448ad8f0b22823abc8b28e74a18b023423386351e9601cc40184b11d1239ac03582a3025603ec83390c4a2d300f413f9020a2cf0654724516580860c540ee516180d60d04100515f83fe43f473551538c4a07ba87dc45d011902a622e9140811b373479c80a91d5e0134039915322be3d140468ecb2232458432682191ed643ec0f65161a2be3d148a980a91d5e013479c81ef21f7189487ac77f1e9902368b0845922be3d14046915321f643d28b1c56d0a754586039915301523abc02680a4a2bf454c03980a91d5e013422f80a4811b454c03980a91d5e0134046515381523abc12b8f451e72094c8a9515d80e202928adc257009a01c489651598c3607b28abc1371cd544e67e888bf0cad4476385844b18353e8e269911c815302a409c8fa303aa3ce4724829904fe44e422c8fa2a2733c9c568844b1e8a18647fc902b226f165c6aa4fa39e16011430880a902423ce409b81391cd63c9c724843f04fe12140568fa2a26304e4724512f90da1f7c0ee510d89ca1032415c237044208cc7a28ecb0bc23bc2054cf39015200c4027804d009601247858eaf1cea3924272827f105644bc13f9131226d20ae21e845f226e08dc7a240a981523ce48868e6b1056087c827482b80de44e4765901f087a116422f8f0b1e8a3c9c30186310dfa195c74e88bf1c923e64059910710563abc73a81cd1ebd44e603780a108163bc422f9138a21b02a479c80ef203e117c7a2910d1d96102c8a9515580d20a8c31890f6a18b02b472440a9a18a3924024807301523d148a6c45f014102a679c90c51c92012403980a90c623b2c8a691538f0a3bc28a6c24d013d02a68628e491e72453421e84591e163c9c37e91531c96090411b877f1de23abc0548f4ca2a722fc7cc882b22a3065473a510d887a44328a6c073218a4494724512f843e) (ReplayFast.packedGroup 6 0x8a412a861b006a018404287ed0fd6217c8a490070bbe3a7c79c82af02b117568868f0a82b33f740468e2d006a055c76581c71cd601843ec80ad1c92014c0f7830b065a05642738f4c82af02347168e6b00c2004409385d502ae3d147f28ef10bae093c7fd8f4d201a39d44698eaf0c3623d2469c2350c1e0c6c469500d82ae3d147f28ef1011a38b48218eaf046a4032821c05707d940360ab8f451fca3bc412785d70baa02347168e6b024e018480688272152022421e866ca01b00442ea81571e8a3f947788ffb1e9a183c8424fe582ae3d142ea808d1c5a39ac09380110c8e018411f90431d5e00dc86287ed1fa240347f28f0b062a184473a9085a2d2459a821c1571e8a1754008861b049623d2806c6191fca0c5418b8e751e9a144402c8457084d3fee30b824f11e93f960468e2d047e00dc0938061010a1fb47e880131e9a07743088f0b08ae3d8a7e1c62700b6449a747c2191ed624820abc157011a38b412185d522662b0a6e5c07b06ae2482469c1dd09ff209c8548084894b015c312833103dd055e469808d1c5a39ac0308243024e055c785803901123c9c37e86030fda3e6420684e10fde21d426585bd0a9642dc79c4157802201fc46985d5011a38b4735812700c2373489981571e7211544748a7b094e14ac09d849709fe0154211415791a6023471682431b96022489987ef10ea21043f68fd10f0a1dfc7788f4d1e9e091c7578f4b1c923c9c7e18e751d1e13840ab88d3011a12947164e8f80aa188c7474fc380aa188c2888e8f9d1e10a26e5c08d1c5a00c401b80351d5e39d412386271de23f0c407c455201917560468e2d1cd6049c03085d5101e372c0088dcd00fe3f9472480551ff6410c79c845511d2108c25384ff1f45410e7fd8dcb1fca392402a88d3011a38b484287ed0fde210443a87850efe3d3c7788f4d048e188c7578429006e13842888e7502ae129609f8e8906ae12927fdcfe51c92234c6e5821f08fe124c24b8f271ff6104c22a90431e71421610f905b811a441471650438022373425686cb0b02411438e90f49ff701fc3748011011a38b46e688e9095a1b5c28d84c70b0200ec43e88830a6a0cf40bb87f5216a3a227f2c8d31b96087c374808d1c5a00cc0448fe50fde11fc43a84c71e4d3f960468e2d0066087c04487ed1fa23d2c75782471fae3bc422a8fc38f0a3ce27a5c60522d13a86313805b0851372e10f808d1c5a3c2c22480390c0602243f68f991fa210347938dcb1ab239226e5c0111e16180c6e58eaf048e3bc43c08f4d0c4a12b436584a7208a066480b4dcb89c202347168f0b0072087c0ee830b0e661ad47a64a8da16e11a2407c0111e8a1c0c7a745d58022191c03f86d70431021e13c83b280233d2c04380111e8a17547248a8d101e3abc6e4c6050c5a1bcc89c91688b9700cc03085ca901f3d2c0088f450de6203c79c8dc9215223145468f4b00223d1431680871c96195c78585fd0c02016c7a6850521e6109a407cdc90fd6217c7a58087011a38b44078ecb00ca02ba407c80f1b9242a44628a8d1e9600447a2862d010e392c32b8f0b0bfa18043c2805b1e9a3bc4196824703dd372654685d51c92021c0468e2d025a44125edc05b084d2a360088f4511a702344128e2c8a5714ac29385808bab00447a2808d1c5a1754412c44f1e4d178641281dc8bab3d2c0088f450c5a021c0468e2d0baa3abc30286f30cae231485485e1220917565ed8087011a38b45468e6b00c2022c5468e6b1e9600447a2862d010e1fac85488d3118a1bcc2ea8656951b04d402980b317b63d2c0088f451e4e1bc403c862d010e023471681310e1628fc53d842b151a372479c90f3118a42a4044806300ca3a248718eca9b9304c437891050fde21d42a284ca97b702347168dcd000200c40018037007200d47578f0b1cea3c9c5ed8dc91cd63d2c043808d1c5a0aac07d90910fde44126e4c627016601e47f28149095212bc058880b20b52f6e04681311c5920e646290a92209203e0088f450de63d2a008c08d1c5a00442f0c1311e4d142e02c8ea8802300440438f4b011a38b46e680791e4e1bd42f0800100c601947448ecb10063ce422691050fda1fbc2858f991fa221d4785880f1d5e1b140298fc31c91203e793808d1c5a200c79c844d039e01e4750880f1c9239d405990848bc33d2c0088f270dea01e431f8087011a38b46e685e11cea00d404287eb0fde217c0bb8841015e3b2c41c843d21d61134221851b1e723c2c40185270c323a24058813f02ea13fc19e84271f82015402d829b1c923abc13f82f090733d2c043808d1c5a178473a8035010a1fac42f80af1d961fbc43a87ed1fa23e640088f270dea01e46e6850b1e163f0c724880f1d5e014c362480f811a38b401a863f0c220774886916506363ce47788f4d08b6093c851450b8fde21d43f68fd11e4e01e46e6861908ae239425484c708fe3ff47eb88911f463abc02a850b1c923d3430791688bc300447938079011a38b46e686c70bc200c401b803900663abc7858e490c36115c2138fd711ca14342498fa28d8f0234716844d0886442479c45e19e963c9c37a8087011a38b404487ed0fde3e6443a91670bc2015c02c8eaf1d423c2a2f0c5e1098d1b16125912c8bc311fc2428f0b0bbb186444840b189523fea057c635016100467a5808d1c5a))) (q (ReplayFast.packedGroup 6 0xfc289cc2372272225a7e1c64d00fe3f0a8d8c69f0d4a17ea8d7c61f0c3a144a8d6c5891ee21e828d5c84d10b519fe3cc867f0b0146a60e881cf0579469e0be8183005d0b1619882c4a34b09cc16151a38b4223d480085c0a343081478e8263075a1c0c15f48f5879e23d28cfc47309364676311850b084e466e073819aa33315ec2bb853aa32f068c7dbcfb70b812e7e2d085a3173d465610282c0a3271acc3855191a13a0cca162c62503e10b0616283a90581463e08786d70585463603c843a912b161c7a28894a31708141b751898f7e461636a91849f07002c15f4e498f5639241c18f82a30f193c3c3518587ce1a3a8c1c7310e6632d210bc64b042d46062c48860a2ff136c0a8517d80ee08528bdc65511d20daa8bcc3d50b521eb28bbc47b0179434e2f890d2a2eb163c3d050558f221d3417c90550f5545ce103820f072545c639084de9f8f03bc7e3516f8b6e1eea3d4c6bd0f5145b63d7836aa2d716142a585bea2cf054c27848f58b4223d23d1c6990b1e1e8a8b2c58f1129457e39a831ea2b71b5c08784b28f1315043978788a2af11ec08280bca2a3083c78e514b8d6a3cfa899c75b0ec244c635386a10bf540362d2900ca25b0f243d55127877a1cd43cf48eb90f623aa87ac1df05fe0cca06dc0db21e94426136810f0dca4422886c26d22130f9c16150fd83be0cca87dc6bd0f5943d6067802ea1e7077c12d50eb85fa0cda874c61f084d438e3a3816b06dd4376105836890ab16a45ed448b90aa122a862c1f306950c7e1de831f0f3d20664268818a16b191c10b50b18daa0f9c15f80770585421648087aca0b70c0c821c4d702a123b63f388eca01b1d2c3d54ffb8c4207ba7f2c6870f413f760ef83349f071ccc3c44f5f886a17ea7a7c1f506953d3603b802e9e8b23f443d85be9e732f6c39789051eb64092793c6a901c60a52785c5450b893bc61ea87ab1eaa068a18fcf83063d3b2e4828eaf9eb62182754c3391d4f0eb41494e8987520a4a73ac58d0e5e1e7a735cf790f3d39263f289069117222c2764e2d89ee16026e6c7550f552f6e1e788f58e9a1eaa477c2f90551224e449890890ab215447e48e391f21f943c648d991f621e424748d38522227613886ac913701644c948918c3a1cf42fa86ac904b05ac3a3836c900f081415e47d78c2245a2363c45f1d4d183603088068bab01140098f8b218d143603a8f5e87db04c488242af828e0c22116c0eb03e1023603b90e880230234258801082ef18c430281598dfa195a0abc8c50cad048e275860c81f301dc477408d811a38b40ab8ecb02b203e4111817700ae3aba07cc22d011a38b4735806102463c2c01c82af01121fac42f81571d96401c07c822d011a38b4735806102463c2c01c82af01121fb47e8815902ae3b2c2e986311e8a410c8428eae81f308b40468e2d1cd601840918f0b00720abc04487eb10be055c76580f9067a45aa07cc22d011a38b4735806102463c2c01c82af01121fac8a481590a1a0fb40ce81951c9202b407c450d9de208b40468e2d1cd601840ab8ecb1d120d0446c43ed82b2051403e8188855f0fb4735422d82463c2c0468e2d08863c9a091c15902ae3b2c0468e2d1cd6018402c817702463ce44278f45045a3abc01b82af0baa0fb604681271c590abe3f5885f113908b60ac805902ee048c79c8627101d05de0ac81571d9602347168223045a08c47578ef107da3d12091c1591cd6023471681771e8a3c9c09486c7024505de0468e2d1cd611440938123a0b6055c765808d1c5a39ac3f5885f024622747a24123824639240ac80590022373430c84571122109c24984ad1015048e0ac805902ee3d141578ea91e9a048c3bf8f38824705dc7a2815900b20abc0ab8ecb011a38b41188e6b024602b401980610a0e108c23f850d0fda175641280888a1b023471680330ff2030a157c43d02ae3b2c0468e2d1cd605dc7a286310462172c3f5885f113505de30c815900b2224423981590c32016422b84270a1a224405f84a082b3055c765808d1c5a39ac03080111b9a39d401a81591de208b42ea8121010a1fb40bb8f991d120abc2e986311e8a01f44018f390fae3c2c30c84571c6e12b425385350b0204ec02a90b08faf00d4223910c855f39ac0468e2d00c2055c7658e75006a0564778822d055d175e02981ec8bab39d40468e2d02b23bc40ab8ecb045a00d473580611e4e04a404287eb10be401c735808d1c5a01840ab8ecb1cea00d40ac8ef1045a3c9c094808502ee3a243f68f990ba618c47a288031e7211342eb85d482ef1fac0bb885f0fda071c8b08341027e177c0fd88e321b9175e2eb8f45011a38b47358f270252115c50645d7811a38b473a803502ae3b2c0ac8ef1045a39ac0308f27025202143f68fd10fae3abc313805b0f021e147a68f390a0a115421342af9e4e04a404287eb10be401a0acce7502b20abc7a2430d8c4e2f6a157c1571d9602347168231006a39ac030812711ae39b20acc1571d96023471681591d5e088c01a8e6b00c2201c0ab8ecb011a38b40ac8eaf044600d473580610fda1fac3f78f991fa2217c42081270546401c46981fb0ba63d3419e81dd0c2e0c2c2eb8f39061a0aba2ebc0110c76116c33286e905e60fac1c842af811a38b401a8011221a3c2c22b8fd31e9d056673581571d960a8c0468e2d024e) (q (ReplayFast.packedGroup 6 0x4c3e2db868ea61b1ca47ee52dd82324b72985c06d04b548e685e8473023248e2984c3d103454c1e7ad87a08a1f046c287530585fe3da2088c11702214c0e3b1836ca1c30bfc0ad8151066e438426b873aa33705848cd527d81e60f4493e5301a0c6006c83052ff8a2e4bf6394879ea5f70a2492d52f98d4e07ac14b52f780f6086297ac65d08d14bce39d8336a5e3056c0b0802ea5df16dc239859b25694bb61be8b14a5d70eb415f52978b2e4a5a974c411093d4b9e32e870aa5cb1ca483252e3870e2b02970c67905254b7e1d6832505214b76089802ea5b7087445580771d49317e16a82ed18bd023604688ab00f606b296cc59b1aa94b5e1768b58a5ab0f8c2db86c8a5a70eb486852d196a205c455352cf875a0cd2088c111005d4b3619a833700ae07b2610c69518413ec61f38fb0a59711e434252c984da3e041618f730526073c059807703d23da4963c2ff005d4b167b48f75060217ea961c597082249bc28952c19eae068a95fc59b03354a1e3b09286a57b081c08b82c0a5770afc95882c2a5730bf495952b78c921db295ac7951ffe160432487210a661db2959c3e70f2a1d843ad90d19eea43441d940bba17209e405d84a0a56301dc49052af9ff20ce2899c6d30b6e0f8c89987bca55b065414c52aba026418c7b752a986020eca953c0f303454a962f585e70ed9497e92f8338a54716640cd52a182ca49c294fc05508514a76014818ea5371c842fd529980da3a9294bc41109354a5605b8278a5270a4c948c32107654a3e2dd83e90f794a360b2819aa5171b842fd528985ce0bb45fe52878eb617ea93ac59724e94a161388474a5070f0c7b852818fce0fc293fc6630e1549f62d381a2a4f703ac14a527987c20eca93bc1df24320cca93ac41120d949ce0b885a7034149c60ef9219067149be2bd849aa4db0594075819aa2eb1a4c8ba526b83ce0992934c273100d499e0ef9250a4cb3fe40f6804d08d1498e0f385faa4c30bf47ee525f875a0a5a92ec67d0765496e0ca8332a4b31b2c36785faa4af077c13252558b6212ca929c1eb24a309b414951f98d9a1b442fd50038f22400a46bc22911ad477631891dca35b0ee48d64f398b423ce20bbc23702ed455611591549577092c55d4e9d88823a72823c441208d231e02c88c6a33b188c8ce50fb87a643ea755c4731d553db62cf8f6ca277183c8fc4a5b85aa296a84fc125213d118630c84609b9308dc6e4500780ea44ea74ac54f1d291e4e034900689a30ffc26846778f2619da17dc1cb05f509ae0e4826a8fc30ff43f0447187fa11c23e9c3fd0fa51eae2d487aa9b9b0f3c6e6524f8b5a42f2926c5ad2449492e2c98d54a0f7011483d51278b1a449a27ec44709f9048e0218122a47701bc83547a3877e1e8a407c059101d39b61158e6c9dcf3b9c3b9877b0ef23b92887c5b92475430631190c09ff3016c887446588ca3fe2474c07f11d120d602d8834a4930f547ab89010b521eac0d0874702d614ea923c3e70dc208247c052458b0e12e42e1524382c6066a920c5a911e63d5c48081a3247f0aac8bc47ab87aa1eaa78ec2051e3937362d28dcca33b10842cd919ca47b16a47ab890103420d143d5523b87ca04740d652398b0248de3248533087548d62d085c09d573aac24e5233a45e17ec3cb83011ed148c617f8f4ca45f08243688f808f771f043dd522d8b6e0fa408687bd0caa3a92915c7d1032148a606f8f6b0ae6066a913cd010b01402e0c2900aa44b164c2e845258a4a0682911c4b30ae21742910c5c1243f40043d54f6d8a7e3db2403c3df100d48762dd83e90d91486e3698558a4330eb490bc1df05253d3615f82c301663d3290acea70669484e1dc8e74a0bb01dc82e521187ba2c72907d2070965483602c880b21d1482e2de81c2a4131fa40d1520780f2418a3dbc3e70daa1eda902c15b20953a961f48ea48923124424a8580a407091c3d852018c3a472a878c06521e1430602c90c0917301c412888b8a3ff0114308840ca3fb165c2398fa29fcf01bc7f351fb8a5a1daa877c61d21dd47e618d81dca3ef13ac5ecc31b17b122c645881fe9f1718447c551f580e602828f9c611008a47ca7c5c0451f1547ce091831b225d47c6022861120413e2e8118f8b204147be25882bca3db1fd488251eb826a12ca8f4c24f1d3d22be4578896a3cf0734029802ea3cb019445d48399072423a8f1c60320453ea67d487a0a3c3014c8f051d58c2a47528f0c621051e07b22f0c60f06361782410c611008a20848104245848a4412111c2230111477e2d481a29ec33d8481151dd8bfe08c432b4f599eb20fc22edc07f0bb5476e7a591bda37a0bc28ebc2a3175d45161529145015d1f5e022861123ae1f5a8ecc0ad11e301a447851d79f16408a8eac7050ccd474e36b82bea3a312c415f51cf862e2ec2062c7f901894736087813a9de30a443584a718b523bc246bc06511ae02ba522ca4514b629241668a7094b70b2416b8a4e948b291452d82e314ad0b1602b82c49e9708dc7a551cb8cf241128e4c1e90521471e2f786b28bcb1f7c2f24bd586862f52230c4610cd5471615580faa38702b409280c4a38312c409d509f8912427a8dfc8d11faa408a8decfd1107d46ee2d19196a373190410c5037854a18d403282f1206e07fa8dbc52d06d93f6e1528fdaa36b073401751b3878e) (ReplayFast.packedGroup 6 0x104428942a99202424c3c883cd03263d5c48091df068e03bc1548267058505ee0c0817b005d4fce16091a5041e00ba1a3c3cf0b521eac1a381a0a7e30b945ac52a98f2e4aa29f7c05100a60cea9f6d3ed17760b945fe53ed85ba0bac616492185860af43238920a7d70fa42dd93e98f7a14e475253e79d4a238421593cca7cb4a64050519b8b36466a91cd28f0b761e5491c53e38cc61c3a9f0c151273919be38d866f0e754c0e1f4818526054f7e26985190a2e154c7c953dd9126148a9edc4db0b014cd60b093348f0f1d1c3c353d9832a0cdc9e890170e754f5e0e681d306693d7e25984791ebd279e4f3802ea7ab4f442eb8332904b16a41ea8824a78b4f1457753d391e639d2412cf57120220929e8c3330c4a0cda9e7c4790d654f3603e818ea76311cc25986cb276143761f090dca4f30bf493c526382ca419419d830124c54f2e19a862125994f261df8e74a78f097413280711f814f165ae8b15154e1d340798a70a78718847c253c180ea06229dfc5b503594ef63668aef05962b629ddc59709354ee63248768a76f1b3456c53b587ba4c3a9d9c64b0ed14eae1ee87c107f102e61ee93aa810f15fc05c8479010d4ec625986cf0bf646c49d7c62309354eb62be85730a294eae3e0930ea72b18ec9ca52898e9e133c292c5a70a4932969448be705d632929d4c18102f6412a9d3c06d00e20af29d1c3ad064e0a4a9c8c2990662066a971d2e316494e3e147819aa6fb0b0c8e582bca6db2d649b5c2d915dd3a2674483f88f530f2c3d4536786420a2a9afc1e926ad4d660f4937aa6ab191c37353278b6e1a3c36486d9250d08560118214a64b16a41ea82fd06d64de4715c74702d64c9a366c6cd1c560f641f29360a593034c05e4eb7847e090c1148eb6a1271adc8bc4ef78e9a3bda7d9c74b14e138ae9be86cd07e61b341d483a71c564e427a4d1311d1f4b2c2fd4e2b83be4d9a646c3d50b524c948bc4b9586021da2366d37d26aa09b40909359172a0e3c9af8e8f0d9a179c2f78647042619049b68ac10e1e1ab464692c88d9b0e3c1c481cf04da4aec36681910dba2b047d985eb03d61da4149909316b22c543298f490e9a2d726f9ce2b046e37ca747c3f71729323667982431b852e569ac81cf26aa09b45ca81df1ede081c9b44b95a6aa0fe49ac81cf172a08447b587950f8e494c9b54bab8e9632325cad35502423a3c9ac938f07f209b496287c70dae416495d80ef0c9619045ca8b1516ba0f348ef881b121221525cacb9517554dae7b58e0b8f2e1e642fd4b9596e62e541bf874d1c16090c77652c58dca1a0c32592baa46706541484fb3a58a4112747d35507f24d640e7826d1d1e077c14992331f661f1a747d35507f24d649b5826d0f2a4b6c7b58e8f256201ec7525359a6b24e9c1c493551f021b949d153a7a6aa0fe47c086e50dae1f1a9d1d3a316b93d561ea8f54a7472c5455383cd1ea94de617e8368a6b34d541369378a6ab4d649aa8b24a53301bc94c5271832a49c29aad3a326a94e9680983b2a7470e3c9c8428b85160eca9d0c049013d4d569ac935516494e7696e90baa6ab4d549ce81df00760bf4105833326fe06540ad904b1edd4e7e670824119d14e762ed9354a7371cec19a538f80e24e3a9aac3f92722077c12d825d26aa077c9ce8fdd0666185c0ca816502b63dbc14c873b03a209bc38285f127354e769aa81d3075a0bfc90c8f6f0c2a1c1407580d30d5a17bc9cdc02f012a19929ccc65b0bf54e5e0938e02a72b18f43de5393a026418c14a539195de0b44560538fa22243e404f81e906660eb4148535583be012c0249354a68b1cec19c4dffa68a37fa936c59924d94d969b28aa6a71b18f43b4538b803a047a9c4c4df0b014e1e2d383d51b9a05c4992538587a24d929c1c3d320194e0619283b2a6ff07a40b08332a6d303949b4537da6b22c929bdc04905214db69b6809ea6f3047415e4f5584da0af47c080ef0d6e3d548ef53778c820afa9bac1eb24294dce037904f26e3007c0c7536f84220afa9b6d0f923914dae1368fb90f8d1b3692986cd0da247e4962c79725894da60ca80d3258e0cca9b3c333032a3dba919d2530d4248ca873c07121cd4d9635e92a71eab3d548bc50dd830243729acc3eb26b24b5a041c08319e54d8e2d290faa6c304840e1535fa57e03ac1958290a6bb09b47dc535b87ca3da2929c6a724a54d66090935104da070c7dcc3e51f714d5e0728290a6ab3dbc9a9c3ad06654d4616a8aeea69f03ac99c528d8b324a329a6c5b107c61d8c99d534ba09645da9a4c01b04294d1e07592d8a68b37cc1128e2aa68716ec1f4808ca6830eb419c533f87721e7a99ec7630f794cee36987bc9f731b5c7dc532d8d6e4cb23d4c74d0f514ce60ef8298a66f1aa414c427584ea4b2a99ac1e506654cce0f2833aa5b70f9c37082bf0c964a3a046d2db011a4a3a998d11b093d4c3e369930ea65f16dc85e532d81de42f2995c5b70da6483a994d281121548c61d383ad24614c9e3d593259eaa0682412c7ab104a0682990c5b90dae4c82991c30d0ade15ec2515321823a42f298fc1d3258d4c7636a855897e32ff48ba8bf0a63708447c0531187924c427e3d1791f8e477a7d8c6e51f614c661d38332a62f1e6413883b2a62b1adc989c0ef22154a9e2d492a6a62323cc47f923da47a4a0295fc0eb257d))))) (q (q (q (ReplayFast.packedGroup 6 0x3bd631081f0998f2ffc9e04ca583c24d5a5ffc029004a047a5b9d29b0b010c263918308869b0de477a4267879a0d32101cb5d04ce50520b9c17320fe080a133c26716e632925f8c59901ca490a5b9cb5927da099c663826d07b206c41758bff16e61cc41de943511e62fc43ce868724f5331e0d88b5915de0f4c66352a787a64a9a9f6c26727d950861ef942098f31cbc63c52d780ae0a42133d2d704cd51960c2910ea19f071c86781fca8c70ee43d05461890632b2a2fc05520c1517626c8580a78b16647d150298c9240a2133cb25050e4f14581942703620f645538b5d16b62c541de8266a8b709a41dd83a4a78b509c0d893c4a8b31aa493d54578bce18849e354558776099a9b2c01d005205a2715c0e50335335e1ef820507aa16a478e8e2b06d5331e5ae936515dd30b67c28679285d30866108cc9185e1a5c66b4c21985a1a4c6104c2d998e30b28d5c2f90786506c8d5834aa8930784a245453829a1602a28c1e304b94e6632f9398a89f1884356544d8056009c08f4ccf8e66333a477c3cb11dd512e38f873ca89303a414847258e4a136c184544786ee506aa22c30506d5510e10283df1ea9510610283df1f012fe61e48bf8a87f1374393543da87204bc0988de2a87739840938e20a87338fc0968e20a86f1e5c18383b2a86b3d5c4808fc689e70ed4a1544038a9a100c2795433877a45d2a18c1cd039e0972a17c5e70dcd50b63188200a8570f24a14c38307e1431642b89012019099e3a68266a0ab198c3884267879e0de417c81930b521eac5389055120e03bc133884d218a0af299ec3e32679509e1eb838d07f14bae31f85faa317081440382c1058b0eb41624f8387be08141c6918b103624243d591790e8e1adc7c1518b871a0f542d491df034203bc0b59427100d067e0cf816b23163c743d792eaa84f0eb478e54258dae46520f7c0530c3607baa11c7c1032150867ab8901104a0eb47e3541f8c360a62a0ed10f09d24ef2a0dc3c307e144a61ec91289f8f0f547e3512984da44a2939c3cd24e550662f3873ca82f23cc4305129a58a1b947c0481980b644a21a6c1710b4e0d3440c81a0a82b0a1c58151538c2e1cf2669c3d907f1323e029915280a3014c02883329757334c5d58c8e99a71d343a78cd2a5171b6c9455371a8164dc4076541387ca3ee49de820925a5504632182c0a81f06548f0833aa81b06549ea540b8046006c07654098b520f540d051df87aa477aa03d27f009a0ccaa02cb490a9a2cca976d2ed16494bbe37292eea8031b5c85e52af82ca4abc28c4cc78d32331a9ffc5bb023a4fde23986e509654fd613980d51d451b3630d861706750a1e14386cca77b04749de53f3823a4fc636b93b6a7a7056c8bf53338d6e03bc1604287a6660a1a9dec6d705814ede88c82c0a6670e3ca0252b98bea17bc3b6523b8aa6134c7d6c4111f5945b60c091509c7318743574c018c961db2143c2870d9b1b3456c82e116492fe699487ac858b1ebc9fa428796b64ef41ec82c505fa0fe41438337066a05840ad81cd17f21f1c3ca83b304e600bc107916d1c692fe617e8335039a0cdc0ad816120ca4ef41ec83f903624eac9db8c010e062fe41028f1d03ce0dac13191f90eba48ea5fcc3bf17f1300617e8335039a20ea143c2c505fa4ef41ec83f9050e4fdc9de83d9058a0a1c60082fd0ede0fe40d886cd27561c0c71c91f90e7641140e6825d065138e69db93bd0c4a1ce471c820504b938e61df82fd17f30b745fc4c0185fa1c6c9fa92a897f32fe460093d2850f0b149de83d907f21b3414387c726160bf434192b927a21ce40b08e38850f4ef41ec8287261707440e782be850f4ef416283d90e524edc1df93bd05fa1dbc366930b251a059439c8737065202fc19993ff27f607543438286a6170bf49de86cd1c7205849e883330e76014c38d92a903360dac158856d8ada086a600cc01104a2dca71cc2fd1076056c9e8927f0e76081438d836a9c6b083c8a88075058120ee28793f2858b2d6c9db82c527e10d162d987bc86534a340b293d4858b4ef416286d70d9a2b649de83d90652074c180933328050ca69de83d90ede0cdc19a816102b60734a0281e727f609cc01782070a1e0b02162d3bd0dae06c49d586cd15b24ef41ec83f9058a074c1d6830105fe0ca419382c3057e500403b8fbf280608243b4883b26164a3484e861d1c7238d41a28010a6173d3402482650e0a197c13a93fe90770eb416182bf00ee0bfc0e986870d322cfc2cd919b08ea48c4a0342c58d9a2b649de83d9280a4cd441d816502b6065c0ca82c526165024a0585f90bda1ceaa05c76f005e09cc1d993fb0c3a341413f8d5ea8131a1c34c8d55167d501e017827308ee4fec31184a2a617081c98582c0a80b1b3456c940385ba2b0293fc33327a207b241dc6cd15b2500419981d5039a4f449de83d90ede1ca41df93fb24fe0a1e133879d10760a1aa00c0bf0182066c2cd8b3ea4ff4ef41ec876f27a20ccc0e693fb04e64cd43668ad902421a1c34c8b3f0b36066c9ff8737033203b493f919ea7ff17ec9fec65b0e154fee95482bf041217ea1a2c34516294cce9fd83ad05fe0b0c287816126654fee99a876f066e0cd40ad81e70a1e17ec9fcc20905811dbe3cc876ea7ef1f1c3ca87af07664fd6159836a8dbb1b7437185faa127134c2a983478b2e) (ReplayFast.packedGroup 6 0x1ef43ad8761045e4a34191835b262e432a1adc5b70da612cc2db87950b320f8c17e83b3251a02d436987bd1eea15ec23c928704f21ce48ca92ae864704d40e1422f8646106c2db86d307c61ef411787610eb61e547ba82fd076602343e0835b02b620ec4548279250e44c40f592ac91530c8c11783e30b6e1b4c3e0808d06b6056c3de875b269a137c23c88a886b7106c2db86d30b7a0f8c3de87610eb61e547ba82fd076623841c5835905820d6c98b9131250e07ac14c878981be070a20dc47b08350d6e13c85e90f110c8e3ca83e305fa0ecc117808d0f8216f41ad832303860424902435b8f2a0f8c17e83b3016e16f436985b70f7a1d6c7ba88e1116e0d6c0e18b7981be04245b3c19b005e15bc0a84323811a1f042de83230da616dc1f187bd0eb64d342de87c1011a1e5417e83b3045e22dc0ad84df016e09e404388a9832e22a245bc2fd11c20e2c3c485e906464a523c4c1ed268908be04687c10b7a0584117841b0ae2066c06c81c288371b4c2db84b2845f1b4c2db83e30f7a1d843ad87951eea08bc89881e901ca0a62117c08d0f8216f48a1934d0b7a1b4c2db83e30f7a0bf40b088e10ab60e2c3b0875b0f2a1f041178e950f12223439090d108364bd2446c54b16411e262a28ad68e430b6c1648ab0845f4d342de86d30b6e0f8c3de82fd02c223841c5875b003e137c3ca83b3011a1f0419180ef003a09e404388a90b06086c5918ae5045e2a72191c10f038508be2d383d1232d086e047821b16ce0b245b2421b859e0b6c5bc408f8b460f1c8cb408d8da616dc3ca85bd07d24a3c7ba8323111a1e2404681650b324afc3908ea50a72023c32a859902ca10b4259876d0af64f3439b88b70a29023e2af842d09661db42bd84550e6e1462046c323111a1e2404787c1045e0234369928f0f2a0fa47ba8ea50a7206bc9b992990436077c9b4408d8b6e0fa47d8808d21e61b4c9478fb1035e1d1c73c8ab714160b445724e79a40651ba470c3370e3623aa117c323111a1e2404783e90da64a3c3ca8f75034a4f4c95290e125b9023e2db83e90da64a3c3ca8f751f6202340d787c1072a023c0ef81650e423a9429c88e104be4f949f3842d045d1c860d292dd05fe410a047c5b707d23ec404686d3251e06bc3e0839503be1c8475288e104be4f949f3808f0e15238633186548e43077c3ca83e91eea1b4c94787c10b6e39e412f93950e0a51c490c872125ba056c38d88e102a139e63ca83e91eea1b4c94782590e164b7404782ff29011e2644683230f2a0fa47ba86d3251e0bf43ad87611cf20ecc98b811921961e2490288eba7a24bca3c4d34d0f2a0fa47ba832305fa1b4c947875b0ec20ecc98b90cb111a39e408c8fb10e8e06bc3e083750716481495f941314162ca458f8b23164212ec2a288eb0f11504e9018a0527c30b3c500520385aa0b9c55850cb82ca4a3414483390e7217ea44fc87b0b89223619186d3251e05840f48bf101ca0a441d68339011e0a62191c79507d23dd4369928f0f820c8c08e910f111a14e473c92a521961b4c08e910f251e0fa43ca93bd283a0b0c44f9413075a1c6c19b50cba21e432ca0993bd257a0c0438d9203113e0ce2446c6d30646443c947947505fa1d6c1ad9466864722343ca83e91eea1b4c947832305fa0ecca3f8e79290651dc9f04e798da616dc73c548382264a542f492dd02f643829f0c79507d20bf41d9875b1eea06bc1ad8ea5252a41842f4928d27c24e7439d948182b60ce2a3fc2fd0da64a3c3ad81af28ce0e2ca36547b85c20b541738baea8db51e4a368a0486471b4c94783e90b6e1e54191919b0b3642f4a3d842b247151f61be8a0886472234369928f0e8e06bc1918ea50a724a749b8947c86472234369928f0e8e06bc191906128fb4a34a3e547b9eea4ae494a83b305fe4b729e9d2dd05fe4f4aa38c79507d23dd496e815b26814f867ba83210656066c0d2856f27c10c8e1f4888d0da64a3c3a387951eea06bc191947b0ebe1d64a38946f28f22232a3dc6d30b6e4a9495c86b3252a4aa43b693950e150c8e3ca83e90da64a3ca3d8323035e1d1c446947da8f251ba9a0c6d30cbe1c142fd873b08f24d043424ffd8cc63ff2a3dc3e90da64a3c95c929525524adaa3cc2d505c22b22a39c4c109762cb2446c79507d23dd4369928f111a0bf43ad83b328e6443c139835b28ce05ea73cce791d4951de3ca83e905fa0ecc369928f0ec21d6c7ba85b70b3642f491c92952362171c22b870a9cf339e40bd546782c24cd49e8833706521cea7b6c59f0a452236369928f0e8e1e541f48f75035e1f04a3993ff221e51d429c929d26e24a34a33888d1ed951d688786d3251e007c00d8539031d51ce0d787c128d151c6946859927de3e8c39c84790bf50c8e0b0928d0b32134c02a8fa30a320c8c04348eb91d6171294ec0232539086e36985b71fce086c0cd546f9412286450892130e5e152c1be88e6a8db0b241678a329edb05ac59091a71eda2c8aa35c2d1058e2922a34cacf15ca0b2c5055467959e2ca48b28b1e9f8f24047ab826d07be3f1aa0ac599033605745f8934b1f694fb623980e31fdd4f060dd8a14a71706ec1018a14a6db3de43d053578e622c0a101c20303224db2968d2d11629333e312873c98f331e46678c7c98f31cc463c529b8f720d7a921d44d0bf541fe036938b0141)) (q (ReplayFast.packedGroup 6 0x4d0606e802ea663471c21d501185fe404297ed2fd0d6600bc39c815f0a314bf62f685f70d65471e2f391c6a5eb13a416052f3805a17ea418c73710614b1e03b925e950716242c38a82a56f151455f52af9ff214541988512a55b11a420884170d6538b600e801b023d14062808e2c992312ec648529fa6621c2a4f2c54f0a96279294cc1cf04b52dbe3318b6f08d200ec750838b04c9497e2db803b21ae0f8c3de51b58c3e10828c9c61f253d43861ba83f096db2db41c3837d16d543361f1875b2889432e039804d01453ede2d18fb7034141a62a2854b168d3ffe3ca82fd20d13ef62cf85c09e9f2ad41be8ab69cf306940a84a3b898212d451d4caf8a9e2ae264cc6230e7530d602a805924bd2e5e316865697030e5419a49d98a8a152c64d45dd887617c426f43238bf64c2c921422f8bf61cec0e6833a843714cc05840cd80ea01dc9bc408d8b6e086c2cc928d02ca08bc04687c10da616f419190bd1e9e036409c80df019a12cc2bd84790bba27644f0855f086e14b42978b810f79278622a845b172d276636985dd0a7a16dc2de8375072a30d42af84370a5a14bc7ff87bd00760e9c1e08151005e073449a825f0b46193c64c89d907e2276e1db83b9135527664ce89db13c2276425a88949933073442d87e51cf130d622a8663172f146438587390d65177628a85170bba188c8c94b858b124cfa5c0c3a7066605448da483ba8da20ea191c21b251a02343e085bd06452dee2c485871931295e2bd847328be14523d9c4c1195d086e10d85b70da63d3c259857108f61f0411790cb14ae16f485b8479217a0d6c04687b306ea0c84870819b186a04e401d827916de098c32d865f0bf60c0495483c117020dd419b872911c20d6c5bd8b7f1d2a168c8cc816b0342205c7ab8f5b10ae4cfc5c28adc96f70d6c5bd85a3172e170476388a31eb64cfc5794a5781be066c7b781d121c11ece36987c1045e086c7a790cb0b7a16dc25990b708f611e485e808d0f2a295c87080270bda3dd47de86b30f661c2c8cc866311c9295e36987c1045e086c7a790cb0b6e12cc2b8808d0336036452b83e70d064c2c1608207219a14e40c64a578da616dc10d8f4f096615c40cd813901b21f0411790cb0b7a42dc85e835b011a00ec5b78a571703223454e8b971d8e2b9252bc5b7096611e423d8279007616f485b835b0f2a295c5bf88ab1d2a168c1e38b99074e1ecc8cc816b0342205c7ab8f5b10ae0fc45c28b8097333dd496383b294af0d6c5bd85a3172e0f1c2e08ec7115a1f9c1f883b714ad2dee5cc8b7aa1970e542db84b308f615c419090e10336037c86550e1a5e201cc0ca813aa19716dc0cd93d501b20e9c17f83010f7a00bc32484370ed930d61f38683186a0b0a82ec87b0b852a1e5439043885630162a5854f14f12a1e2a2854b150d2f1685e84b30ae211ec0cd8c4d01d92ece093812b1c2d295e1dc8c0c9077295ca35883b1765295e6028bc505ba295a763c2ab05463b1a73cc78d0f161ca43a38339074e1ef2626c05127de427430e86170e15311e2f885e70e7522ae21784371d290c860e681d30641086e10d88ab171b1aa49a34b7f8a962a8a5bcd2a91e9122ae10d808d0f8216f44559109038522ae1ad821b01de08bc04687c10da616dc7a780df0212041409b88ab072a311c1d383a907824dfc14a82910d0e07349788b79066e05ac0c6872908562dfc4468b8d0b461c840d088171eb61e6c62682cf1589313662a84b518992dfe2de86d30b6e086c3e0822f11560e5462383a9216e0a5434383c122fa0d6c077808d172e2dfc5c6ca93070e0b3c8d68b8c988f1e547ba87bd25e223841d682ff26be00ba455c1df26723dbc38283a91156097a61ac3ad11c12e5e5cb91ba97330f1473c4b97811e2e261e883cd18690c862fc85ed2735086e19083e707820e9c077822f011a1f0436985b70f2a3d3c09a8109020a04dc10d919b08e6166c250849d0b02066c874815b25e210ac2fc84de8437086c4468b8925e207342fc85ed0e760cd41ba8b7b0b46068c7ab885707e20edc5c04b8986b62dec2d181a3102e3d5c7ad8857170a2e041f8837515ba4bf419b4b85876e0b241f88375066e1ca43cf8af297030ee456e421b86b646ec2de803b216e086c5bd8b89172e2e6425a8ebd054a3c425bdcc4717022e145bd8f71a4260ee47b84c4785922a5a10dcb6f072a086c5bfd04317112dbe331825f1d4211a250fca1f09762dfa51bc2d5188d1c862d183c72411160e2fa92952551106e5b784bb14390c8636985b70f7a1e547ba822f0f823d3c08781350212041409b905d25e2066c2c190cb0c920c8447082ff060200bc51b888d21c2106c3908ac8a2873d640d1441b85920b3c20d50cb8da616dc3de822f20ba1e547ba80ef011a1f042de8649216e0c8447082ff005e432c870c1e504b5432e10d8ae5208733045b68b8f87a246ea5b6cb6d06fe2e3a190c6d30b6e1ef482e87951eea1f041ca904306020c849a0825ea0870ecc94a85f50bd219f439d870b04aa0ce27a7c08d0f82482a75aca2705962df25bdc37d16f539e61e18b8699833ad41528ee2988f130425d8c469927153c2a58c92946f10ac95b48b789762fa2454c3cb1e9d20ee16382cb146d106e5da854d17710d6e2c485870b0a3302117c08d0f821b4c2db87950b7a0bf41f183b31eea) (q (ReplayFast.packedGroup 6 0xdb26f3d19724152e468cb8b909bc32a4490a833703d6378261acc351d420a4c9028ea897672ecc99881311bcd4da661a84229e9317ec1388f48a68b0cac9c753319766396a980d39b0a314bf62f3843aa5a70ec496949e18af615c428b4167a17a12cc2bd857108f211ec22d842f08aa2784385816725f9487e7ba9344a0bb41744845207a43e170a842d085114140462d0912c9ffb06646fc940c9bc30c0492c4bf58076402c4744ba38052007c0764b918b7a355a5b5d1790f5a28841e58a24952307347fe4031896200c251ec3c9200509d65b591a316ed00c60188a3d0b7a09d404687cb1522046c1ec930b04da0afc929928d25522e44147936897231c2c3208f4894af2e448d18ba2864716242c38bf484eb465c51e8031011a16f413a8a91251a045408d870b0f960fd49858a571bc21a9434f8323233611cc21684af23622de43cb85009bc3471c830805100a609949cf4a57a51a16640b28a5724863e4c9d685151f46135c017919b26612a460189197240e4a3213ac5bd011a00c48cb8a3d0e0a1f2c1fa827508e6165c6aa93bb0166107c548811b263e2de49e98328952312bc9074a8f9bc216245178a8f14da4e1c5484de1a7aa404213ac5bd011a00c438287cb07ea28f498082752616059494686cd1bc2418439b80510bf60eb49bb539f875a0bf495d53018062465c980928ca64b00ec13152f9839a074414852ab854a2b8a808ca25234628c2191c55f23fa1e5c21a83229df3113c6e44a7d8a9e2832534c4d7202120c61808830819b29a40668a8494d329f48d18a6894a3112477c4895941e286c5068a190b4212d444a8a02948f29448d18a46a48711a495684190f3219f45cc4087a73e08fc1218d848063021c5c6919714520fdc1fa808700f2404c954803126be0454929873b16f100c62de8a2907ea021c8cb803107ee01e480992a90ac20c849c992ab20c64be438291310e76468421a8e94a3432a3445b8e64a32f06c45144ffd83a20a4a79cca3b1809313e61b91a3189d3b8631086b29c0b0c3424f4a85950a12d453e4de1a7de41825b3d2f1263e2d9a655c2630e16471c7e04c4d8c9a46c253fc5870b0a29fa50ed325143928ee26084bb0a9632aa45bca3b116e28e2475c4dd11d52a36546823f0482388a546ce0504863b82535c2fd26f20db41258f9d0669106e6f08e17025a38ea066c4b5234629aa043c031019a3a5451e8f39253216f404687cb07ea06c4043919b08e6166c546870b04c610d48d887b92551021e06685bd011a1f2c0d88b7f0b460fd40188c051e7228f4077947306b6170c45088a31eae3d6c8ef81a316c60e641e687a10d0e021c58d40cd947a3ce494c85bd00620234066919b08e6166c546870b04c61a9434f90e900ee1f2c7d583f50362418c3dc93fa83cb196c7e040cd9e7216f451e808d0f960fd40d880cd0e0a471c131826500ee1ee40f281e70d661e641d98b9905fa04547e040cd8b7a02343e581b107ea28f46268f3900621584077870b1ffa021c20d8e171df238ec7878489050604b452640878e16197c32d82fd019a021c8d082050b0719541b540878b06490c043811f016e1a1279cca3d006203bc0468e911e723014a3985bd0f960d6c0d88b7f0b46170c45088a31eae3d6c8ef81a316c60e641e687a10d0e1c2c9f382fd16353a468cd84730b362a3438586a521d23a440ca8faa9e7316f451e80310ac2023407785bd0f9606c46268f390e0a471c20493cb05fa0c0420d87691db9102630e84090d653ce638593e705fa3ce2626cc4d20c13ce620d8ed31e1e385c71d823f050604b4519441b86b6378420d8f390b46465c25a83cd14d54f9e84e866b259a17c439d509d8c2e186c19a4de1826204bc6f04f3994d229e453b8a7d0b16468a520cc9328f22a1a51ec3f7145128d651e8a43146a3ce45204a8d8e0a126c30c8426806302342de80310cc62a340ef909ca7131624965c58516994a567ca879ea443294452f82c914e92a3601886630e1616f42168a29071e4a641318a8d0d3e46c48c892a905624a528c8c3d707b200ea546c38f04ca3a845465159811a1f2a84ec265071e1f2a61ac05b1869401e5e98b8f16ed3f8e52191a314693ade2d092209d2307b48034df59d6e3a4411582411be93a4675b8dfb044e381a6fcc2ff075e0c049c440318b7a42dc0184b79a63e0cdc19a81cd25e100c6018842d0b7a2de438584691fc6187c21490e50d3e12640cd815b1bf206c41fb83f506460c8428785829bf3070c08e883a96f300c42168079011a16f432e8b790f9537b67488df9044237b2748c23504523a42843c59b09352de638281b107ee0fd4190908720262de2843c32122b2401c0ad92f10a1e02dc2c192caa00f49fc84e833a806316f485b919b02c200c438584691d42187c51483f723220cea514c08d143f16f43e5441b943e28ac5128a31145228bc34c8f38806316f404687050f9606c41fb8031189a3dcc71640318856007c80390690cba1c148cd8161006210b421e80ef011a06c41fb83f506b638b414d8275045e0c0495488e105620db49ea841b1c2e3b4c78a90871d794f568dd8a2d87aa0f3458d441b8836287c16e8a2d144a28c42d283cf0eaa4882130c1cd039e09829e9c7370e0a196c32f827506454a660e69298a7373f5c19d52cba5960c8a9a2c7370bf5) (ReplayFast.packedGroup 6 0x16849034be38b2e144a5f0c4bf098a29da5e2c3a907f12ece2ca819a975316442a88f5c974346bc35687991fed2e461dc92351d6e228c4568f5b0fce239e99f877707e113b6473933e8903152c397858f0f1e133c2cf916b1142228c4328f5b09da1e7c3cd839d090221425c7c3010dba48c25bbd0010b892dbe1ea900c96d70ed4a144a8f8b3e15142e04a8d80ee46e2535c3d31d6d297e9b3857326892966115904694af010489d4307860e50fa523c0370009290e9858f4c946b05ac5f0410180ea04020d5c3fb035528c62c48fa8945301f48bd4a1d879239224f2d2f1263e0ce220cc41914d200ba455c61726e922561e2924090fb168484285c090df14bc117484587920f141e18c3a8ff3468c57a410d8b72043485e4023804628a22e5c1cf1899167670884411c45114e2a28aa486470efc3cf40238376008a13ac5a10b462dda066d31122c902ae1dc9306806316842d1859f1751008e8cb85bd038600c436586cf0dae1c0c38080ab232e02342de802308e6466c8439347216e0594282841d1aae4f5c19d926303d9008e1fb853d0b7a008c17e90b702ca419406693d10e6e2a442fd40cd82ca0ca483293d104c61cdc82240238d6e008c541827480471adc1fa80cd216a3f0493580231de64aa492b8278819b37d41318323019909d613085c1114224045b58a1a819b09d42d185c1114224048bc80cd200d0c9e0798b8e84c316842d18a3082cf03cc98440cd81e62f4a018c5bd232e02ac6ab80cd0062070c1fa816704c2099493582630ada3e5c38580bb216e19349468165064e4f7c28c84550abd0c9e39b832724ba17ea0b3d1970b7a070c1fa80ab1aae0334018870b017642dc7ba928d02ca4784a0783330e52187439b83ad05fa0b0c01d8df502ce0a142af41678d0e14f4046842d0aa644c48d88167064616742e088a31eb640945f18b7518064e1c5fd441ba53219aa066c0ab0062116c31f91970b7a0332204c127024a04ac6ef40cd9aae02ec7cb856d0ac2157c0e1925523fa05941fa84790d9a487c98040bb8af215fc25940ab817602ac8cb8031011a379c20487010dae106c1fb925707ea4d1c2ed8df5195e0c8c066441b8156102438080bb1bce0fdc234842f0d961b3c9a3841b1bc2059461a441b95224e8c311937f0bf61cdc21444098156379c1fb80bb21ca106c92b803120b2176c6fa83230e160fd48cb808d081232bc0664409885a11a42178408883707340e9925b25f11026353913106024aa49bf828d282a10a205dc0ab232e00c42de87030e0a15b4548863f03860fdc1fa84090836065405d441ba6720a640f5866a81771b340cd8f4901764bec95444098b7a465c05580310e0615b431f81c307ea0fdc3828a91085e19747a480bb08124aa220bc131025e3772204c26f26fe4bec9c88b78850b16c47af422f80fa10ea066cdf50199086632685fa8177074c74740ab972202342de80ab01761f2c36b87030e020fd42cc8165251a42e4954822f043211cc843841d24b209de0e681d30665086610c940b09a638da117c4690822106420b80ed0056496210cc5170a2a1ce407fc055084902ee05d80ab251a05942cc80311f2e145c28a87391f260154212870b08e603fc92a8e9481ff00c405d91970b7a070c055928d02ca16641fa808d1722193c382863f0d9a19ac94c8e8f20ca0ccc0288737049617ec160879908f21a1413b8fa3096603b47dd859d27760dac20080ff151e3b1c5108a5f14b24e1c52a40ff81fe162410c84c1266108665d08cb7197a4e1c64540ff8b82229c43780ff0982114a07fca57189e03cc9ea40bba32e16f40e180ab251a0fd40468b91006210b4215842f01761c2c9218469255a126405a91a50f320ecc17e8cab007603fc6fa92b681ff2a3419180cd9766033205dc1650e0a1b3422b8663275a0ca47ba8e8e815702ac36586cf0dae1c0c38086b71722465c018808d0b7a070c1fa80bb04320d6c07f8b7f06623ce41ea9002843311cc2cd919f0936355418690d481ff0d6c54684ad094e086485c819501fe4aa411782fd24d622dc9988fe28433106c44a40bb9722465c2de81c306420fd405586cb0d9e1b5c3818701011a10bc23484ad094e10ac8348a8d0432166c05d84132552496210cc35b16de08647fe841b019902ae5c8828501550cc62a78b38850b00c483485b124aa22ac215847b13ca4bc45e240ff83324f62066cfe3143a290a061d255087502ae6f380cd00622e448cb808d0dd20fd438580ab0186098c93588e90b62495485e93ce81871c2c5c88e9108124682055c6870b7a2a34190856d087a10ac21784690c3e291c0cd841b02c24bc421480ab08fe28d413283310186131c73240c3951a21fc43e88830ff245243fa80ff1cc60a1406185cb0002471471240ff9106211443e91491caa3b8c15580fe946b3aa451a4a478932464a066c0310c7e1c142b68b91232e02342de81c307ea0c847ce8ded0cbe3a3c99a8a6b019a065419b8bc5233e16c4a0588e4819b355420d835b019a291c78782831c7529ae1908a6b00fa45ec0bf802f08f649526f6c63f172202349f38e910cd60bf41ad86cd0c3644640ca841b1bd93e76190863f0ada10ac217865d0cc63aa488c8e8f259a503494f819b08360d6c1988ded9bda3f8a747c3ad06023a3a754c2fd259a50347ce819b20d6)))) (q (q (ReplayFast.packedGroup 6 0x398c681828f1b76368c37781312289398e79c86451b7a09ec032812d228a1bd46d14e37839a186c705c7990f2e4baa6a5c7990afe15e42b990291b393526019803519e9351e31387971a1d350679c86270f3215fc2bc8573039a40a4322877b1ba61bac0084d3f8c7e098a69ec7731e9a362c2828c469a77019446290a90fb5343e282873a98af191479c47db889242ca3a0c00104c618fc0e6800104c6186c70541238f2a173c3e3403f8f2e1e549c640018002048c01f90390c923ce445945398a121cea01fc539000210f402685790afa01cc01f853b1c6e44d405d403f8a72048c00082530492087c039843d009a0ec42bf83af0afa073483380a1024204dc05e802f027a054461c803f1b3a35ac67e8d170c5e476201fc3fb088234fc6b68d7f19fe34640358741038e00fc05687da9873189c40748c99b1e1dec6ed4539800210f4129824907560ebc037865506d614e429788c91c6e02ea459c8b31b2611046d048b3888a112c6c8453984a6000421e8655024614e46c1877b1b6d14e6000843d04a61954091825708963b720ffc7790f0a36320fec6011b51048e12b82491ae2000412981fd024601cc21e804d226a35c46c28d4306820ebc1d5836907620af405d87990f2e15cc0e686451e7217ec6d18d950c4241b46dd8483187107f60398257049235c4000843d009a07f4417909103fe14e468e80690142048409c90411a0514e61248253000210f432a83af07560dac1d88f6083ff095c1248d7102470a9409141fd84ae09246b882531b0a000421e86551b820d0c31b821f0f2607f468e82a503f312c46de400184a6092412b821f07560ebc754885f000236146b881f91a8607fc81c845d1b820dac74b886e83ff000412b821f1d52217c1298d85049235c40fc8d430f2e1e540ff8d1d054601a43c981fb1e7a18ac19e85391b8107fe12b824904a60004748821f1d52217c6c28d710f320ec42bf8579075615cc0e684b1057e36f431a82a503fa07fc1a190291b8107fe6de8d951b5e15cc2be86210c4a36ec6df851309c61bbc3858c5683f301ac1a080af03f6048e7718dbc80033aa442f82530492087c73188bf1f3200040fc86311cda048c0ff806b22c202bc68a84b11b1107fe69d8d0f1a8207fc6a587990afe15e42b981cd0c9240a479c86210c4a34f46a28d491d8e34fa091ce6d0c62048c69d8d0f2072352c0ffc34303fa0a942588d46824718c48b090ad20723632000c21f0492094c73188bf1f32000431586310245000610f8ea910be1e5c3ca800103f239b40ff820105360cf445986490a7314e43b848b3867a094c4598c371a2922ce10f8ea910be3cf461b8d2483f309241298d69043e398c45f8f9903f23d72091c3af0756092412981f906d601343cc87970ae615f40e68f390bf635ac31281e71aee048c6958fe7028a14bc84a41f98f3215fc2bc8573039a192481c90291e7235bc31086251ad635b46b98ec71aed000610f824904a63aa473188bf1f32217c3cc857f0f2e15e42b98795039a00040fc8649207214e432a90291e721dc404e8625067a22cc6b78d6b218e35da459ce6d03fa0a6c4598d1b1a2e431c6914f9d8a621d9a0fcc3af07560924129836b076207e47b0c4b1057e30de09b88b483f330dc12482531d52217c1d883ab057a07e47b08e6d1a4a0d0c68a4f619a2635b40958ae7013a28120fcc1f91ebd30de12482531d52217c61b8f5f1cda34943bd8d149ebf35a47aec77b1af130de1d783ab0492094c1b583b11ebe47447ae8c369ebf09247af8d79054a12c46e94f5f875e0eac124825306d623247a64f5d813a22d27a6c77b0ef2360a464c45d0a5e2322754c8bd10c6094c124821f1cc63aa279cc7990f2e073431385fa9d8f181c2718483080d3aa612b824904a61e642bf85790ae607347488d951d52370481490390bfa18843128daf1b7636fc27184070906368a754c2570492094c7488d9507f635c46c2821f0f321e5c1d583af039a1d1c31b834306d63a5c2fd85fd0c4218946dd8dbf0e263aa46de8ec71dc70a8c2588d1c9d8f35c41a183b1075612c415e8ae29d530a9433990ce9d2f35c41a183b10756191415f92ab1b793a466b88d850f320ec42bf87970af20eac2b983af039a189c22c90290bf637041b5864506860afc6de82a5186d398e3cc857f0af215cc0e68e550c4e40a473187810f0a1dec6db902d1bad398e6c68e630ee6360c8168d8a9cab3a446b48d7d0c6239547254e918f3215fc3cb85790ae6073474890290bf6191474b877b1b393a5e847877b1ba53a463108625001a18c43c08d76801b0034747c7811b8d398e3bc8d8c9cab1bf46bf4e499ade39b468d4e258c0618046cd44cd890618247b084cc814701c412680a29c470a0481048b180d208ac15188b0864b12e43498a30855f0c9415748b18c6222c2708d00928352e461e485891721382635e90029bdb13140798dec9bdf0efc34a8a309bdb168c2c492089bcf0df4a0d4de188e63f82647c32d191d3776070849e9aaf049473348d78066235a65ec033045240d2111c037044532de0328229011132ae244803f237e21aa645c31b1cdd313e994912c989b168482e912c9877168c2e190010f552a0661d8a7b096a2a0261dc4c1097632b261acb4b16b2152459a4c03980608fc11a8e96980737bc1198e0897f7) (q (ReplayFast.packedGroup 6 0x33a437686b70d0e220c00083b1075632dc3858c5317e6234415f808700f21ec414e887319e102a682086ed0d6e1a1c44186010002013403990470bfe1c2c34e8483195632b422e88d1220202a468086250efe3422468cbf30d6e0ec41d582c30bb6314c1558fe68d3b17fc03986ed0d6e0ec41d5869d22020b0c68b85db116235aa34ec68707620a5467e84870506308a054c1cd015207b67488d4a8153013400081ed04f615e40e685730f3215fc81485ff00e64104241869d11a23f546ac90891a16010c3bc8f61015233d2823d0410dda1a1c6ca84831b2a1adc44186010ae615f43858cad08ba36bc82386251b7e144c82ec4e3197d411e3008883195a1adc00083ab039a08649328d711f020a946294d458efe1e146c54cb785360a942ed8cde8ce319c465b4467845204b403284668ba7174c6a250419c6e368c8038e371b461e642bf85790ae607343129029053a40d66d5877b1afd3b863cc8ee0a00f36a47fec7730efe36ac69d8da09fef1e6437f86ac9fcf34741158d129fc71e64a274fe1919a20227ddc3d30b123ada7d4c0010f321e5c0e691e10c42340c2fd86590d59129631284a49ef708ac1208d688c971e5c3ca864b06b21da207ec05701f93d863b984a51b693a5e3b98dd8894b00043cb84a5275a1cea731c2a5178d220e000857f0ae612748f0849a8c0310f4300874111052f3e1528bce8e83000484c46018e8238dc3008d951a7b38dc0e68627043235c40008ff90452398a300c741089e11443008f391d2e1dec3b98d3d053a36a274bc579039a15cc3cc857f0c4e40a46d546018f2e1e546c98e910c023672748c77b0ee635f414e8d9a9d1f1e642bf85790ae607346cc8627061a40a428286eb9ba61dcc6e8469d8ce61bac34e4883839a1d0467186270af215cc3cc857f205233c471b8ce919ca10f4186844b19ce1414439c77319dd071e6768cdf07620eac15f822b038d1f6e379822b00d245123a0c7410882112421e8001213233923a0c0011c6e3a44674843d2131071e1528bc2801b44648db88e8800300040e3824b001a193479c87410fb63a4467447db889221ca3a0cce31b2a113c6c845d380c61f6a0abc6f91b4900360e681c70432189400682470496368c6bf87811b5100360e381cd001a189410c400d8e82071c12581cd0ba600343268f39043217f410f81310df6220c2639105090642a40ab8d94910747b4441424580724222006ce8f0ba61d040e382471d2e18846c3800d0262091274bc1c7039a08663cc879704313a3e0e3824b0f321e5c0e68dbb0c9a3a3a2e9c741038e091c12587990f2e07343158f390ba63a5c7478dba9d2f071c12582470e8218ac79c81cd0ba61e643cb8e251d1f18842fd4e259d1e361a2e9c6fb0ba61dc66be8d950f02366a122c8c5215209122e9c5d30072120c811886710ea04c42634741838e091c12580010f321e5c0e68ce919c219342fd86250f0233ba1b3c5310f2e1e5432583670ee107e63cb87950c961d9a0e3c74103f2071c667cccf1ade0a746bb8d3b0ee635e269dc7970f2a1802667c7990afe15e42b981cd0ef235e481486250efe35da65ec579039a189c2b987990afe40a46bc829d0ee635da63fc7970f2a4ee262bc79523f507f6672844b19cd071e00081c703f207f4619c7a919dd21ce2208ce48f531dfc67387970f2a1dcc67886018c9214b43b341fd853a1d020e3c1c710be22f441990a903f218c43a0821f0f2e07f43d48e9702b3189c3cc857f0af215cc0e681590c0236d481487791bad1ea614e80650fb61cae6cd877f1b2507f60e3885f117a20cc85481f90c621d0410f81cd053a1cac313815900ca17fc30081fd1b8e113c65e84551f2634220acc7a9089e05623d4c7990afe15e42b98da920521dcc6d5472b8e820a740e3885f117a20cc854882d1f3207e410f8e250e56113c2248d908e5718c432b872b0dfa3642395c6310cae019401c91e3011212f445d81270655071e03281f9043e071c22786779cda02bc195cda70962346214ec7971d2d071e3a087971d2e087c3a081f90656071c69d8065043e07e419580af1cda36642588d16838f389410f8065015e18c4100833d1866195c37e8da90ee61cac01c83fb21e20b6416b829d043e019405786310402071c65b87ed21523e648f1867722051cae3cb87951b3a3dec6cc46778f2a1ccc397872b10e611b433b89050f5232a41c78c7e865701940fc86310e82087c0578c571b4e1bf40988ccf065a0cac6e88d330c0200d4409c657102632da667c065015e189c3cc857f0af215cc0e68ccf2052374a667c065015e1e5c3b98ccf1ba13a5e1968cce98671be48ee425587ee417a0fcce970e8209540008ce91ae2019410f8da3026230cc0fc87950c6a0a9405786f521ee20bc1f58875099616f43e58dc298671d0412a8d711b461e641d88797075615cc0e682bd1a3a02ec15186451e7217ec6ca86210c4a079c6dd906d1b7e120c62a873118653a5e3a08255000233a474b8ea99d22365274bc43d1d523a5a771c6ef22893aa67eb830d1e721d0412a8d71000233a410f85730afa398c3228835065a0e2c19585170a5e06342af81a5249d3a5e79c86270e8209546b88799076215fc2bc83ab0ae60ebc0e68d43205219141b98dc1057e36f41a492aa9d23110c6d14e6384f63ce403286451b7a) (ReplayFast.packedGroup 6 0x37c2444d2191fb9220e17e8389066d21ce1e9887c90330f2475b4813914620167ad91268fef12ec2e145bfa00216fa3f7c4e51ced1f5e7bc92128f630f6481947a988fe103a3b8c8dd100a03ea3a0c60b1c451bc62d585d08ddb0a048f8467187c6462a312c89f11f9183e2d985808c0338442e241cb85fa43f20e4c1c903960e922e9c3d11bd90d461e483f0869f0d441a744858cf219f4161440d80e245021f6c0610252113c04443678c0a195a1a1c3bf0d2a16243d041db84fe00f424381db2032470a179c4850fad0a76385829918350956307827f237a45a2118c679285e1ab20acc0450819027e32490be806b3f0c000c159006a368404f8f390002206412a8d7f065a36a43bf8775046109563be8785046336ac31e8da283ff363c3c28dc283db1e046a28db482b300d40f681591b5107b66a3809e82b3056404f800110320ebc3948c39066d056612280351b5902067a681ff1b6d00d601a809f08b21d0201ac09f046234f40e6809f0c4e08640f68cbd013e3ce432286fd0002206411881cd0c4e090c09885790ae61e642bf902903da0cb4040862b1ff209ec200860100ca00d404490a9118a056422a91451d1d08c6000809f103207b41968cef1c6e1ea467441ed813e3ce431380010f3215fc2bc83ab0ae60ebc0e681ed19c238dc10c90290c8a33a466f836b038f33c41a181c683db027c79c864d013e34f409880810002193c043825523c2193c098809f1e7218ac0008ff904f6189c30087990afe15e42b981cd2052191437e823103da0a746c483671ad10a767ae80650ef645146e942558002027c7fc827b1e72361c6b986451a8201948a28dc4848b173c12a40358c9e027c3138001006a07b48f080111a621dec07e8d8683db027c31380010066352407e82308103027c79c86270002073434380811c6e07b467486f719d20ec41d582190c8a337c3858ced057e08ac5e741ed8002027c7fc868707620a54000809f1ff2116486580e31fad020634381ed010108c66818d0b0ef633ea0f6c09f1e7238dc322870a8103027c0408d3c8153019409882291dc5020605480810d0e027c79c864f0dee10b404f86270c0200042bf85730afa3f5c1868bed0942021c64780fd207902a604f84550d0e027c79c80011ff218042bf85731fae12840718e370c8a1c2c09886fb14f5027e0e681ed043217f40548e37013e410430082311b2a00e4241902302621bec84142318152027c82086010462091443687f504860fb2118c1cd03da08643128e370ee207b4000911906b23a446ce41ed815238dc04f90410c0207b437b85ff046235ac45880651a2e22ec2588d98846341040548601013e38dc0f686f7048a3e6445f91dd0486333c72a41ed9b2a35c401c8609090604c43389022815338dc04f90410c0207b46cb8dbb0072180c0548d73040308c431881310dfa204a054c1ed039a1e5c3cc82011b8a19142fd86251b8e027c6cb80391c6e36ec82086010002176c07c829b0152347c09886fd00c202243f7884105e61dcc1f5801111123892100c1ed1c6e36ec04f904100020ec41d586b70de208046b985db01521c2c1618131021e28fa100c1ed1b2e38dc6dd8603013e18048f241ed840238dc04f9041110618040008797039a47843108fe31dc244c410c864503da12146818d0719f2180c8f241ed839a188471b81ed1b290806441800107620eac0e682011b2e1bb431086b7043202a415f8d6b054a2f22100c29d1c6e027c44186010f2e073401c82011b7618847f18ee122623ea410c862b0c8a35c46de8367854a119a100c09f0072020471b9041053a11a4441860100021e54301901b10c621b47cc885f0fea22fc0548bf704023f8c3fb86e9172d0806054809f06ce35cc318806504020cf43a68c5700210d9e054809f039a08643128dc70ee600441b385d2853b220c300800117d202a671b809f11061e5c0e68243045236ec6b88fe31dc21934898409f9c6e41044418001039a027c054829d19d6338c8f086211fc61fdc66c82190dd218b43d88cde8fef410444180010f321e5c0e691e10c423f8c10c85fb0dd218ac3228d071aea1ec61158e9c8ddb1e643cb81cd1b2e366431084a58c8a17ea14ec29d11061e5c0e684a50dda1dfc3bc8dc71bae3f8c770864922611bb63cc857f0af215cc0e68db11b6a18843b990291b6d0a76039804d00021fda054c09f2082220c000879907621e5c1d581cd1b7636548f086211a0608642fd84851ae219146de82bf054a2ba204fc601000202a414e804d00e61bb46ca809f026e347409c909f1a051bb6039804d00021bb46cc87f7039a1e5c3cc86450bf6189439546ed809a000434e81cd0dda086431280730c0200043d88dd101f2348c84f90f91a111ec60e686ed043218942be85730a26410424186f70d0e220c3d8870b20ba36ca3d8c0730c0200042bf85790ae615f407c87b109c6346c84f90f9244d1ec600085db0dae32fa376d04109061bdc34388830c0200043cc8797039a1bb432285fb0c4a1ec46bb88730efe35ba439cd7700e615cc2be845d228234ac28c8f868f6308ac31884830dee17fc5f4865708ba22fc45e88c11f32217c43a84b11c923b1c263812b1a451bb66ba870b04562fca34ec0730fed0a7605487990f2e07346748ced0c8a17ec3128c32815341040548ce30906))) (q (ReplayFast.packedGroup 6 0x7fa177c001133e26d414082a51a9d08f632f8e0a83ff00046c88d6b1b2e338c6a98d9901530a0405441ab844208d466f4129800235841408dc481171c141fb87c8810b0a9460540838002359c0948083046e370a041c1291f8634dc10f808b1bb602140008d670afe15e41d585730f2a0ebc2be863f2146376419c831b0356367c28c84eb18f631d43ba8db9100619b43a68c6706e601fc8dc915b20fa020c53141ab9a6e00046b38dd906360ebc19c87990f2e15cc2be861908c217ec6dc851709ce271a094c08b1bb602143cc879707560ebc0948db9035607fc6e1863f100618646a691e90bf635ec1b9834912950896039906683ff00046b38605035604a46dc808b1bb615fc2b981ff1a9a08f41128d37101e141c30f9005032a128211ec81f10be42b43b98d7b1bb208e60e78623043108960008d6700821e5c0ee8a57061641bc6ec41ff825236e40d5808b1bb614bc89f8e96835707fc67981ab0002359c6cf8611008a04a46dc8dad026208946e188031a9a018c04488210fda0a047cc8dcf204611fc0948db9010a18fc3cc86150cca47a47fb86b30dd235ec6ea827b228908960ff8cf31b5a04c40d580011ace367c3088045025236e40458ddb0c5e080437e8e4b1af6231447490a90a5e02240318d4c83ff06ac6cf80731b5a00046b382f320ce34320d5cd9f0356370c2208dac8357367c0d58cf3088636b20d5c63f1b3e02140008d670ae60ebc2be807304b245048518d370672376428c91f6825304a46cf81ab087e36b20d5c08b1bb61de46e1863f0f321e5c11c86170eea3762094c08b025218fc0ff41298116376c09481aa83ff376c0d5c7791b8504a604287990f2e18642fd8953223609640ff408b8116370c01f81290356089211cc9530bf50896042879715720e2c8a98dd91eee2cda0d5c1290caa3534042808b1b86192c6bd806b0f2a1e5c32487670a3600fc19e8d3b1b72087c7e1911b0cd634dc6cf85fd035504a6042808b1b86192c6bd8d3b1b7219240008d67044a088409442258f321e5c0398ef319e618642238d9e825334ec6dc812903ff33cc2268dac825302140458dc31a7636e432480011ace15cc1d7857d04b2446c85191411b3e144c6ec8d3706721fbc5ec408b9a7636e481980011ace02140458cf31c8635ec11283710a36181432a8d4d1a7636e43bf8c7f1bb20cf484d8537105a34dc7cc850b065e367c35a84e102b1022e32a8d4d010a34ec6dc80011ace00dc11e806308a2022c3f5885f0c9631fc6bd833d285902160428d8f025200fc6ed87770efa376429c8db88253363c00087970f2a0ebc6e181ff0f0223246dc8dd90ed219bc2f39018810b04a447480851b8607fc464852d1b71021609481cf043219340428d8f0002359c45c8cf3047200dc1d583af0c2e18646ec8d9f0026209c7ea84fd1b720bbc437836c82530eac1d7836b0caa0da2042c3ab075e021403f807d06d1021603f808518fe376a042cd8f0002359c45c8cf3047200dc6bd805f1e7a20cc854808500f2349c0948dac917301cc6c78a35202a40e480d80011ace08cc2b983af0afa14e46ec83351f3a22e4128914117ba14648184f9d8f2e0eac3ca83af06d60da431e8f9c8a7300043cb83af0a7140e60008d670f2e0c2c18b91531bb1406e80a8a3500021e5c1d7901b0a73185c29c9152a03700fc6ed8d8f0eee376280cd0730a120cca80aca35207223246e14a35946a36e480c8d8e946b28d46bd81cf0432406c128861521ae4054336501b946a35ec80d8db91b8640ce2258daca037073c10c8db903fe00046b38d8f04660ebc1288617213a2fbc6ec873117ad28d680d83ab075e07cc1b48c7f1a9a07cc6dc80011ace363c11985790afa376c29d851f11ca097451a501b9b72363c32a90198efa376a7f3c04b203d3f8e2f3876697bf0eac1d7874706d62f7a7e1c21f0002359c11a822119e610346bd4fa98336145428b80550c46124c2124f878da648e21a2c3dd06893de611b827f23b53d86358861f09393d763ca87c891ef03449a040d981b223da7a6cab707062aca7a2c9d91649332e31091ca9987007c8454c97992e332c63b88c119850e6e1cd83f09e730dd4a104a1d8e962872771c4c50b893b8604782ab10f93b1e2d787b49d2708d46764e9187c61a3a708c3d71c213a3e1c48fec9cef168487d4e55898a38261e98e089c930f647c04e378a96468a712c0df052137fe6ff8d4704863ab2711c5a10fed16fe2df88f49c230e244154c3b8e9630ea6fdc589064537c61fb82649bdb40048b54dd390c215147a24db7821e0b026b4c0011ab6354c2718d629ab316842c483bf1a971f8c3d04d4980020a040024d47846a088411b8dfa9a8305a40cd45398a720cca69ec3cf200534c63018045046e3e22695d36d22f133d60718fca99e30f5443e47ef89c61fba5f0c00107620a4a540ca8109722f825e7c3e7179d333e1c187310e8e13b265fd00907e132f6046930e996f198c0504c8f87124eaa62bc3f3076530e698c83f894ff29fc8d1439f81be3dca18fc3830e620ee4430831f11fe0e7c9404bf781c24a325e7c6d505852f267b291b2972f46cc7b287a2947f166c070819a91bb037c7b748c187922302468c38921bd23061da90c5285522f63e7820284cf0be41bc874f04cd22ee3a6837f03ea3ae244fce930452) (q (ReplayFast.packedGroup 6 0x6ae00081ab069208ac6a78e431aca1de41b3c2451ab50d2631684410dfa00041a48d63048a1dfc6ad434980021e5c30e873b0e7a13841978e9b1a5106ae31684410dfa1e6411b82f31a620d9c23f88bf1fa247c413d86b30c3a06ac88380ba8357180c02281aa8447020c00880430882180c37e80010f320ec42bf85730446127414886b30d62187438083490072090c230862d211e3a7445f8cf7035706ac6844461800235841798d068693118467642238106022c008804308821bf43cb8223069211846769201186511860008cdd046e011430187990c5a423c69888bf08fe3e647e8815923e2077413d86b30c3a1ccc67743498106022c00880430446073c22086030dfa000401c813104860d2423087011ac2423c45f88c51f3242a432682192206022430e8d6900c621bc69c4461888229ec041879508c10d2609880830116088c22086fd0f2a0d2453d846187ee06f43e643498262090c22087011072073c10c861d1ba247cc0ca8d328447110437e80010afe15e412f82231a9e337c11b813117da28e438091ea8447110430186fd00020ec41d5822b17da1c0415f8bc7054a358467680450401010e37e80011aa61814021827f19fa088c6b5834919c60dc6227803704010d260248d6b00e6028409081331a2e45541f58f5d0e0202ea111c1cf04321874122872a808700046a98605046e1bf43cb87950086088c671844f026200dc10088971ad6208c0e7864d0432210443a91310c3a0bd465c8cbb0996366c3bf8b9084470ec40008043052201241118d9905de35ac03980a1024204cc3ed8d1685df01241d7857d039e093420680710146429c0a880da84470ec40008291009215f438082830446191c1268dcb081a01c405180cf1f4d0a0e3cc87950c8a1b9a111c3b1075647ba021c0011aa608dc37e804319c6088c1d883ab18362ed4380824d1b3235ac15f82a5180d010e0008d53089e00dc60d88970e023f446cc88bf0c5a0d9a008c08b010600041d8857f0ae61e54149849b002236446a98d951b2e1bf40e2860b050208dc1418c1d183e305c4d08bb50d16121c67e804304be338c32580371b3a225c31787490bc9010e126804285073654111c2451165010e8528d6b1162345a008c5730afe126c04580010022010c314828305de401c17786f900021e643cb8483088232b411189e30e16358c2fd86430ee63592177c00107620a4c3cc87971aba368c14084830df6308c4d184a50e150a0e2b9857f093600041d882930f321e5c31585fb050635746d182810906268a141c1cf0c5e18c41778d6d0906278a021c08b002215cc2bf849b00020ec41498283008618bc31882ef0656120c60b82811aca192c6a7432b9b56192c6b642ef888222cc69d8daa8507020c00083b10526022c6ae8da30502120c60b8255887e09146d740438c1215cc2bf849b00020ec414986f90086110422480051a9233940228237112e01cc40f882310be233c12a848919fe42940248d19014a1e4c1268d6c84ab35245db8809049a0cac3c98d6c80871be43048001044600142418c17050633dc021824305ba337409c8a768087000432b8f89117e010c7cc8d29080e0cbc27086b484471be43048045050244e2008c0011b4a357c6dd86fd008a184411b84410446004472588bf1f323f440ac81dd09c20c2c35a40118c5e18c4008864b1ae5088e6dd80010f321e5c3148dc7044618ac31885fb039e35ca111c0011abe18440228e4b117e06ae7cc8fd102b21ccc0ee408b810600043cc83b10afe1e5c2b9808b039e1904127864b0bf619b48ea90a30c321c0c149849b03562a34111825505de371c00882450eea36c2177c00105de358c6b282450eea356a177c281176a305c11a8483091233948528cfe84ab36746cd82450eea364a111c0770ae615fc24d800104aa354c6cb8281044600046a98d910afe15e467182350262456c51942558ae615fc24d87970f32073c2fd85fd0c9609546d28da91b561c4c6d38001000a07141fd86730c661f54465881f10d61bb467f8235214a339212ac443087e01dc111824519cd088e2b99141214a066a0ffc28319ed06ae041808b049e19b438180ba8117020c3cc83b107561e54045863f09621c0c15e86e6811718fc122808b23aa428c1d883ab057e18fc33585fd00020a4c33686e90ae615fc88d849b0afa144c0548073018603bc85281ab0446001419581ff1ad9088e00082231ac235d46e281291b3208842418bb6844715f42b985130002088c15281ff1ad2357c6a9848318a1088e6b98d6b19f210fc65541ff84420a945e3854d179506ae0008db31b42356c6b78db51a020884152812f04a902a61d883ab057e000414981ff015206ac1118da10886339a111c447087e33920d5c22305de0a040d58e631ae50bbe2be85730a2600046a78d69054a3122111c57d0ae6144c5da8c19035635a2054c00107620a4c6b08e9319da36cc6d38129089a2ed2045c24500020ec41d5879504b2022c15f8293015233b46d98da71b8a04a422686fb133e08f460d40a980020bbc1118d5b1ade339c0548db085df00040028d6d1b4a0a0415286ef05dd088e00086f50446337c66e8ceb054a0a04177cc0b132e08f2111c21f0002113409882ef1ae6357c152863500ca118c11142ef8dea15fc2b982ef1c16186432f849b28c2) (ReplayFast.packedGroup 6 0x4bc152914505e20024062883e819304cc7a588231f42207c42f827f007a02bc00480c882ef36f46d3844b1b6634ec81686ea82af00cc039808b0022017c7c980830f32010c30f86af0e0200cc027808902ae0ec41d582bf21d215fc2b980a1026e02f40bb89b5005e05740cd4177855604a46894157800236f46d38d611a0e35d47a58fd902ed0226126915c80bf0044019805f0112013c02180a102720564568408980e600ca042c237044235c202fc03300e6020c04580110066013c052805f00860ec41d5821f049a02246d18dbb1ae20a0437d815709621c2c6de82bf0109055e6d18dbb0df6182c1408d711a3a0a8c034812b05e220fc41e8fd12292444c8104089849a0224099cd6d089609146b7408980be093410f804f00861e641d883ab0f2a022415e80bb0c8a1b9c374813302ae0a8c68c844b1a3634ec8168d250ee6348a0abc7990f2e265c2fd862302ae3464691844b1a3634ec3b98d2482af39b4417884105e204ac803413380c20a0422582451b6104a62bf85790ae615f41518fda81130ec41d584b10e160afc83a80890dfa055a044c57f0ae612840ac8c2318160a946e28da7090e341a02fc04f008600040028d5d00be112c6ad8d3b205a35943b98d6280bf00046ae80731abe17fc002890307620eac052824d1a9e22c468884b100be1c2c09482bf054a312a02fc06d0002357c002857f0ae606ac2508cf7090e305a019c0110116020c000803300be028c0448d5d050236ea051c00119ba0a0467540898106022c008803300be018437e80a30002090c22781310266357c302803704fa08046b9808914f604d42278bed1ae600046af80370c0a0dd4041879907621e5405d8d1f26aa0fb41fb8245100e1fb464a8db119123f443bc91ab03b9022632688e900fe15e42be80890e1504ce030844f04861bf400085ff050204cc12f8d4f17da22c438584b11a2104ce00081cf0432188c6b187730c963592030cd491b49017e0008061026600146728237006e017c44b413380c200cc02186fd026607fc0958cdb048a12c488e8ce683ff01840008043006604cc66e82370dfa07fc03c84b10e162ef4527825f0c9a3d74087838d1f8107fe0308001008600cc0998cdd046e07fc66d800107620eac12f82bd23ae337a0ffc0bb0f321e5c8228623186504ce37e80010af215f42278243176a306c12f870b00fe23a432680898dae3f04122835906ae14ea030c0a3006600046ae8da31b7633a437d860b026208d401b90211046209c420887521520bd417883eb00c211fc26485bd20bd018602a80430846018468e813520c101860008d5d006e08d40988061054602246b8844d11d236bc2a8905e814700cc021857f0ae612840ac80a31b4636ec6748d030df6121c0988c23149a470438540a3806605642b9857f0942010c00080a303fe08dc0998ceb19b2121c1118bb71346188c10c825e82671bf422781310265088e37e8159000204bc099844f186507fe0008d5f19ba33dc243844f182d0566000815903fe357a0acc28104fe3412099c29d2382292a051c001000a339467f82371e96017e40f885f00be35b40e782190c460a0a02fc0650ced00ce02180010f321e5c30f8f930d5e1acc37487010b96097c02f8033000a339467f8da71ada04b41528f7880670ec41d582bf014608ac01940a38002337c6a78d751df233e2019c0010c62028c0998cdd1ac233dc22782a50066119a099c60504fe0dc466c40a3976a2ebc22782a519d9017e0008d5d1b4633a46818dbd1ae2351c098827f206d010e00083b105223e4c5f04011811600043cb8011008635746d18d95014609ec0998ce9088604c411a882100be018403180651a3a350c6b884b106ae073c3268fc11b7a44c408786f514f504ce1d88001044a0a42051c08b008636546d1808304aa022c0218011010604cc12280011aba08d4674821f044235c42068d2f00e236541d883ab0ae615f46d7851509ca306416f827f058e028c6818c490e0206ac16141338116010c6ca80011aba1844022801101061e643cb85730afa09146d781330d6611fc83d886d0fbe0774185873d1b7e144c271830b0f2e1d0c65a87311b7d04ce0458daf0002357430880450ae615f430e91af1b7e431c43687df23060772051cdaf0f3215cc2be86af1c7246bc6df84e31965010e008808300021e6402180051b22011430882370146369c31686f3044604cc8478d31117e11fc7cc8fd10d6605640ee861d09c2460c6d441338002001411b80a31b4e088c6c8844919ca01cc1778f4b19fe0124050813301750bbe00080050c2201143cc8797104e3f547fe8da90c3a1cec35984e10f51088e3798001000a08dc6c88045076209ec148889710463f4442088bf211e1124672804900e60bbc0508d6d02420a9417840a39b22000400287990f2a1c040518ce508920cac13d86b1185a38e423f829b1b5241ec431885f21e2088a195c4490e02000400280450f321e547c5889708fe207c11886ad10be0a6c30e90f1050736a4111c7730655028e1418001076215fc2b98348808700440418001076215fc2b980430446028c380828306931274778428380e60ec42bc83ab0afa012414181ab057a23a41268e4308161a7429d41ab809241d2051c441000206ac6b0823708c2012409c80a3014235d40368a591a41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47f42124009875e1e541d580090022003400c865506d247ea00cc03300c2002400c800d0c9e000412e80390e3212c4041844f2069020e000864f04ba0ebc1d5836b038e338201ccd6d089e1c6466f403380c2003400880190c9e0024041800107621e5c1d5825d057a00cc01c80a31a260aac04f8d7481471e5c094809f8a5a1b0201cc747001200640068f7b002214f404180010f2a0ebc5e98bd10072029419a8bc10e62027a01cc009003200347bd8bd10f2a2f4c3a38061002214f404180390f02027e03785cf179901be2c485a11d6e17041cc9294807335f42208d7e80670ec41d582bd0002193c12e8f7b0a7a1e541d7836b007200cc7af85cf00de2f345e98bd1178616248d1406f8546345c2208d1880c3003400c864f0012000412e800900320034037403f8b1216846a5403980721e043bd8dd68073362c3b98d8c801b020c0048019002200e432688e900fe0ebc1d5886f001a14b41b6803b0c9e00fc0e7821900c2187c00083b10ae615f413282c3021e44ac28c85cf216d018600083b1075618a413282c3009e043c050403f839e086430e80390e16048a01cc3af11d214b41d5864d10de0db401d86d70245004600c80090f3200440e780390102027c0514039807e00440e78019001200040308d5b1b06364c11d8219007221fc45f908f1b6612c46d08d1b0dfa04ac26380a3090618746d840398002356c0228d83047618147e891f103ba00e430e82811b61018600c8009000201843c28d5080c3004401f80190012020c3cc879500c235f411b80c5019202ec37486f326aa362205dcd7d026604e46c480bb1b9233ea09ccd7d00020ec42bf85730e0235fc6c3829309360a042418c16817708dc05d4133846e1e643ca935518963624155862d1b9234548838cfa819308dc6bf86fd05e633ec05d84b10dae3454095813914f502ee6c480bb0c5a441a062c64f000215fc2bc8ce104ca176c6bf86fd02622fb48ad8a3880c31e1400c403f80120064008803f0e52028a01fc03f0896073c10c8da90c4622ca01fcdb5047222ca008c019007e004403040a58a160ccc83840a383da35146c1406f9ef62ae2030c00900323dec327800121b600fe00480010032193c12e8f7b007e01bc052804f11662ae201fc00900320eac1d7836918fe020201ccd83062e36d200cc0190012020c0008799076215fc3cb8573007e03248a9803902461c141498133018a028c030808b109e126c09e80051afe0c5c6d4413d827a05142218d7d062e366a0a2cbef176a1cc41408dc6827b00046a98d5f0886120c5f4406180020ec41498bd717620184221813d0502446c6a9413da236365a099d2992731028e062800119c2337405191cf19dd031600080c519c208cc66e40c5800208d411f8d508073020c0048795018a00e4061c65f01531f240df87c680731e5c0649153018a186430a85e70cda1c0c2bf86e90152176c03f80c3021e04cc2b9857f093600046a88cdd1ab600146a98d5f047e04c422688b700721332099c133028a04f46778d9b088636a20a2cd831afa111c670413d84660c5c559413380020ec4149857d0ae6144c0998c031b62361c6cb85d51b8d04ce1408c11176a460c1198d8a81930ebc84e80c59c1617cc20d408b8002022c6a88d63063234a2045cd35062e0c6c69640438c2a00f201fc01901060ec41d5803f0086190412892f7014e04dc16180898e0619b2021c083001200fc1d583af0b060ec42bf857907561e5402187c70e060afc61b84b280871e643cb87950086008484681b70372029c11e87c8808701bc05280a1038206dc3e481890cb6197c979403f81060024112857f0ae615f401f85cf024614e42b087030e0a128423285190c7e01cc8958137018500fe004857f0af20eac1d78043007e0da412885db014e456c33640438afa15e429d86c6807b1c143574019801200041d7808900860974038808b00320ccc83380011aba0ec4681829104fe2b2a00cc08b01120004021825d00e250c46ae8d850466012c0008d5d038a0ec42bf80a1026e04e468e80bd1a06368c0ed80ad005e00f413f8dbb027a05140ec8d43103e208c0338fa10032470c1fd847f11363652045c0890002010c12e8071286235746c28233062e0c546df8d2f0096028409b81391a3a340c6d181db043218746dd4043811200046ae8d850466010c0458bd7062a0314697408b81160222062c04b212d010e04480011aba3614039808b00860c548a08d2e811701cc00083af22820cca021c0011aba3614119879707561e541d780431b2a03140458d711b0a0eac1d78dc106d62f52062c3ab075e23a46d1843f1b5e14bc0064089800235746c28233075e33a413280c5066a36fc18b8bd71d52010e0008d5d00862ec4140827f01110316000826519d235746c282331b4604c40648a39026635c40628bdf1b8104ce4c7857f0af208642ed861d22b636ec37d8bec819311342218daf00663652062c79707561e541d7808b8caa19241b487688113340c7c98dba80bf000411b822b1a9d00ce3cb86231a1d00460fe844f08a23682004c08b01061e6400880430066013c02f861f1f26264c357847f0dd21c040ab80890afe15e42b9857d0012340c67f844b244e34ec8168d0b0ee63422004c00102ee00240028d5d08960d9a004c085007a09fc0648da31ae2) (ReplayFast.packedGroup 6 0x163c17387a1131223fc33187e721c250c2152c2d5059e24c448983b90b1e198c3d0943111fe0dd4940427f8976400c11cc2a50556393a02fc05f127a253c0e78e4909621ec202fc93d0bee17b40e781d1039a08e41ba83ef15220a4434380eb0d5a09fc4b6805f11e63d5c480897105f6118449a42398bee17b40e881cd15220a4407586ad047217dc2f68a9103a2073414880eb0d5a09fc34383e5126a118c1dc896c890f02ac42c446783a20734712446587ce0eca231c1cf23660d6442c89ed13fa3d6c2c7946288c307447dc405f83a607343ce94630e52163c19a805e86b30d648d9441ba47e477a20bc023050d10361e483c5137d09f6328827c881712c494741dd87160772204c0b107db10ac00442338b5e08ca1b8c7bf24350d9e2d7918886b3215c7ab890105f50d261bb832f87724a0c3cf431b8b120bc61dc838317922182119c7bf244906262c48b85005b3e54547402b805608cc2f685f90e7900ae01e894f06360624119832f147e0e2c0de81af0e520dd40108027005a00ac4ed82f11306269c4fc8b9713cd0bc617883f110b23d6c5c2896c83b305c40ec42fba3be4ccc8bc423384660bec0d7890c867f152c01c43219eb64602178c3c7078625da119c2f105f606241ba890d127a0edc49a83c7236621647ad81bd12c625b42c48f71267e25741908232848b1544122432b8b121702190c1d3039a059419c431b85f6243218cc42b09bd0c5600491fc85f70bc4170893c85e71e548fe42f1807a253a13fc3e70473073c0e891d28313062494c9431007a254c04e8663047109f617983f083134a640108027087a028409b85f3286217b4332864f007a253c49e83b705e2258c2a7818904fa1d1c13f894b06fa379c179c8ed0f15062694c8021004e10f4050813704fe009c01681af031109fe0e8827e85e34a640108027037a028213fc8070592250a13ec1cf06de252c1be82c912860b0436a87031dee25c211cc23904fa2454171892c847324744ef82e5133902062d183bf064900f601e83dd12e200f404083d904720e3c49c8943058e24f211cc03d0bf20f741eb85f30ed208e41ec81cf04fe0bcc17888bb130d0bce0e781cd13121d341bf8eb904423a62178c2c7059606ec489427fa53202041788021004e06ec8a64239807a0f5c4a54081807a0f6c49a8081007a0f744b84081807a08e401e83d704fe252c1e089470f22064c040427f8b5200f41e081cf120a205c0d180ef07821eb41fa808484730f644a1408585560a94728408185f2516c49e405f8e62270a021c55721fd00f601e823300be00f42f685f91eea1cf42fb81cf039a358c6bb8dd904fe088414083f71a12371c0ca8043011650c44c5405f807a17b42fc8f750e7a17dc11c8dd900be1f1435789a91b8e1bec6d4405f839a00f42f685f91eea1cf411c8d63039e35dc110898713561e544d68dd9001226644d387c70b1216843318861286223cc1c6890117b6266a01ec1d3039a00f41c782f2807b074c0e682f300be3dd41c480811eea00f43ca8970807b17e43ca85f30ed217b433381cf039a00f46bd82211acd00f62fb85ed039e07440e68703007a0afc0428d611a9e3594152874d136502160e782211af235cc3a68281133502061c4808480bf3dd402f82f105f60e2404042fb83a60734179c33302ca0c82178c38f286102063ca89950be617e40e981cd0ed226343a680851b820cd419983210a120202042c98d0bf21e542f98769132a1d341fb8dda80bf073c0e6805f010a3572141c283113d0bbe65b9430853b273439889f8850708d41108dfc84fb0b8417689a884ab00246f042458b221bc211ed01f06dd08ee2c48a8e8473266439889aa8467251c398896c8447202c25142198ec61a0a100c3d71ee907fe3af80ae83fb0f7c13682c307660c0c182812901a6039401741ed8daa1ef20eec2051fd9076e20484171bca04b471840e98eee1df479b408783da0f640438f691eea09b4074829303d6014c5c740e983da0f64136808703ba035c07481db173107760ee81ed051e0cec30e81ff07b2021c13693050d5a19e40fe41ff83da0f6413692a9010e3dd4982925323f207f60728a4283db021c7b583d91ed209b47b7829103d207b498f8115124107b6136829107b2021c7b9862125523dd436e905900ee39220eec26d010e0f640ca92df0765076e03c807f0579021e1d7800106660ec491981bf075e00041998195075e00041998161075e0004199815b075e000419a8797010e4a3439d415985864c2c088408787b2076c1d78001066a0ec42bf85730bda188c84e87390c3a056425181b1010e4e9c01781150179021e00083b10f2a021c1328a33177e2edc5dc8bbb16ca168425d916b286a22820edc3d907f207042bf85790f2a456c3e341d98a824a220e3cf59034107160ce93608357150c26085c482ef449c7ca916a82af1b9482c41458b3e00e20a0c4db02fa14ea09ec75f0eb217ea09cc5a302cd04ce2d085850fc6449a094c26d057a3dcc6658290824709b4069811522ed03269af8b98818b16bc3e183dd0d9102ee3b886c2815f16cc3da40a58e620e0c27640a38dbe1b642fd409f845202ba041c679094901860a0833f05f620340ba40398b0a1702019c41501ce127200cc5b708f21b6425940118eda3ffc3b3400d809e01cc22c843b2056)) (q (ReplayFast.packedGroup 6 0x253410c934d128a0b5c4b54773837e25423b8c78f03260ffc1fe8851106e23cc482933f0eea1eaa3b3c3b90f1e064c1ff83fd10a2215c47991b30f064cfa062c0c50ec310ac4b0474987f60ffc397858d205e484a2d5c9510b561cf4269876112e61efc4b5874905c624fc16b910912891d864b7895107721e9492487c910ae46cc6f384f306ea0e1c4a6894912760bf43318cd7128a0b54164890f127e027492b474f837a1d26176890e8a471d3c1e681710a49031639e896f018a163c4ad81bf037a2544487852312e608cc3a2c2ed12d51b76372924e8a471b744498b6e818b064c2d3878f07fe0ff441b884710b2223c47e85230e8e1d2c4b980c512a21d0e1dc83c711cd1cf60c9853d0aaa155c4b0895f0b4e25bc2c683fb07fe0ff43c7872f111621a2196c19525ae05a211bc5b7267508860f1865f04c9014e1f0928d036206bc39e8779036606c439e82fd02ca4a342cc83e10ede08dc11092791ed6014c2f487390e6e0cb42f082110e8601243a283730ee206943e582c10c7637fa3a2c7610c7a1f2c6ff47438b320594946873d05fa06cc0d883e10ede08dc110927900a61cdc39c85e104221dcc53483730222504211bc73d03622adc39e928d02ca16641f0823705da0b9c17087490ece06943a1874506ae05ec15e82c101ca014c5de87390e6e17e23b3d10f0e9308dc39e928d07c251ec3a48766846f06c40d7873d251a0f8411b87798e921d9c41d42378e7a06bc50083e105fa1dbc0d981b1035e059416d82211ed6280a110c7970002417c2308339044208dc39c8d7b1b8619042f047738e8a05ea2f4d28d02ca0ca4144833280a702d41f082fd0672014c1448ff902f6175c28c8a690bd215d40178279022e06b23b8d28f0c4642e23b3c0e50e651d26946874502f6039439e81af036220ea3a2c74306ae069439e928d035e06c41f080d3016a0af441d47438e7a4a3417e832900a2034c0bd473da51a059417e838b266a0ccc0009279016a1cac0bd8a688e6729a4308472b85fa0e2c99a90dd005d175e17e90eb06720e2c2eb471984da0c0c14991e71ee51bc63d98cc88b731d147a6441b9eae240420d44c7a3fa11cc2dc811d221e16049fa84d7098e4f32376d27126711bae2c78e228dbf0ff41ff88368dbb15942b1874b0a451b161be837915f11b0603c88e48d67162476588f4807b011401e46af87920ee45c8858907e21df43c18e6b20211a762c38e228d17162474a85c086f70dec58e42f985f2457a13fc10b058107ee3aa881880d30a8c03481fa8043008413f44c78042131a051c021014504f6010813c8107008404141fd804207f206cc02101b119de01088f68a1b008428646678042382a20cc0210831195601089e4862b008418a464b80422d9a317c02116e518b601092f08c570084814417b804205ea314c0210db9188e010928a8c3f00849d8428580420a1230ec02124b11846010939c853b008414e450f8042143a305c02125b9044601081108c07008494345ff804244ca2fdc021226117e601091f88bef00848d345f3804246c22f6c0211f69036e01080da8203008408045e58042237a2f0c0210bf500be010802e807b47fc308912e805701ac87640218042178401e4021929e00ac16d802089cf0104273402b927200ac2f0c27b00411756046921a8b23038496c45838b4614e22bcc5910aae17422b9c6d3265d144e4808f570b52144c0d04539898a37ba29bce6b16dd144e87187aa8a23078c928450b840e046c160435d86c60d741d94509860645fa04fc07f013d13f6288882889db47f447444e7827e1782272c4d51bc1133600f801b031d132e1ef91a904da0af410781fd04da13260008e24898f05ec88744a58706017a251c53d0a2d0b161f182c48517000414540338b3600ca0ecc3cd03b1126e0008aba813f000436240438b22010a032c065013d05062da814083db0f9c0f6448987ae3a3a233c3a925a5118e351928488c300046b3440da53a4dc21f7c3e725890f2e8da9368862b49647a442ef874e4e7a153c61528ad0a9630a88aa85430004948429d87c64c9a13fc5b3027a1b2213bc3050e4d080626084c517d9074e2d8940083a33c2c8008b6e839f162456241cd88560c52045c26d28b1017e65f85c0804f038c99b4021927a017c0108a910d0e009c0e881cd0522037c07581d3011626f44d789bf122e26dc1de858f0f4223f443d81bf1c4626ea045c277040217b401381cf0bf206fc0d88195289a1cf413f808b1256260c14e80f31a4509fe15082a71a25022e2f685f90e7a2434168827f1322022c4e1427f839e0b4413f89cf132a022e1c6808a84ef009c0e781bf036251344a182771236275c4e889d307a609fa13bc3cb04ee073c4fe893113d627e413fc58704fd09de1e581cf121a25644b189710b1e09fa0e9c94303a2073414880df039e06c40ca944d04ee0fcc1fb8f751af60a8c693402783a2074c3ca83dd0765008649e8a9100be24f44a783ef078210340e68687039e008401386a908ce0a944de89b7122e0ee42c787a105ce23fc4c487e707e20dd4177825a854b073c0108027039a0b5416789311246244c1dc858f0f420a9447f87e707e20dd4050825a87df0fbc206c94305ae25a21f7c6870d52119c1f789b705aa248a1f7c1d103a60ecc3ca8009081a0a944de89170772) (q (ReplayFast.packedGroup 6 0x4aa4008477f83621a2a39ec3bd06491a2e34581c28dd71cf43cf4015800e0efc1ea85890b86400c45088a312023d6c3d583230f421c4c31986070d1a005236fc0ef0ae51a2e5a88a130d161bac5aa8aa50dbe2d4c1758abe8dbf168c2c48b53098a14e42e18ad711463d6c43086df1601067e102867101de067a375c68b14262d545528aed0ba62d4a345c68b01722d5a345c68b16a11b7636b8e488d171a2c50985a10dd61b7413683d916aa162455294351142170c2628b528dbb1b742c4877f15da4e145a9477f971639545d246eb8d16284c3bf826d07b2022c3c08aa5286a2284375478181160f641368ba7198a50d4450869c8eff1a2c509877f154a2bb49538f5711422e34375c6eb16791dfe5098ba718ba4a9c7ab88a10d3a2e34662477b83be3dbc0ca8c388d171a2c5a846dd974e31749c28cd48d17284c3bd83d916aa2a9456b83bf0d163d5c48082a905f62c4c102877e8d1716841df8775168e162445088f30d3a1a2c2e08dfb0f422cf429e86dc8eff0b7455f477b94262b5c1658aec8ef317ec38c4777803e137a0c7cfff0712180c0f592ce8297052c0c747759cea3e5419f418f80f6063a3b9c6ef14791d9e80486ae8ec3215c45088f307e20cac3c18b848dbb1ca436e475b85fa0e2c66b475787722f6c7a98de68e9309b41ef8f6b1eaa4aa4383cbe1042217ea36fc38f010d19761d488248caf135c9e645e387c61d8c21143a18a7a0e822efc65d0e2117661f1875b0f7916ae3b181ec8ad71dd43cf44ef878e3dc2245c7d10405108e2db85d8881716642398fad0822135c24e842f01cd0ffe06f819a87fb16d42fb81ac801f17dc3084007800e003c4b243c188163a921d0d19924a9039e06a80e7005d003e007854f0a8a1d844aa439d8e620cba007c00f0ee625bc1ce85890f220ff448789370362254416a82e105da251449f935d12d50e762c48791035e0ff449b40a5a3fa11cc3cb8009252e10c42f9400f873a25bc003800f13e602944ee85ab0845029600389f30b561d9c4fb800713e616ac4c083e907fe02944fa8cbd1395003e4b987730b561e543b98589001e0e841f481af0ad6247c27791fd124a122c4978237197a1b7a1d0c5890ad625ec1dc83a1130a4d344bc837d0786379c19791ad10b61cc434387e50bbe25d21d0c97b0e9225fc3ca848b23fa25f2007c00f074224da007c773014a003c1ba837d129a1d8c1f183c1105625221e0c185126d003e3a487950b120bb41e0885910b621747ad87e510f6518c2e286870976178c2ef800f23fa27a22efc5df0da602343a387070c9e1e2a2f1c9c923fa27122efc6d310224a3c046897487830ee41f585b31bce0fc41e085df0ec6275465e89c08bbf001c2ecc6c90f7a1b4c3e840a58b12178c2ef85d90e6202941c18861065e1d5c17688f911fa22043f2887b11861e342e282e70982195a3b9c00712c9122e25c848a8ecf26040d7892887ff16ac4c08ee311463d6c1a182d5134a3ec44dc43fd87fe0ff40c985a321851d3e26d817d02b63faa2d5c5a30b551d161dc8de68dbf333c48c45ab83260ff41ff878f0b1220dc451832a8b2b05941d1ca3f03850e760038965073a16244b743a1836225421cec00712ca0ffc1ce8f6d1f2222947de439d92de1e3c00389650b3e0ffc1fe83a30f1e001c4b283ff07fa06c42e090c312a2228c1ce83a11eb61ddc3cf43a3926e064c86143a18b120ee41d0402d8b1200b443043a187fe0ff402f83a10746430a2c5c4ab223e182a027c04f21d115ae0d881bb1221001e0038772884706c44c04155886e0282003c00712b6108c0aa85aa87f711cc2c981910ae64cac7168fcb1d56109a122c0090a5505565c682e1127d010e28f87aa800f1d3c4b583fb0f7e001c1228154800f0fec003804308431efc2d786d31022488c324918c87f706cc4b9896f07f616a449b43fb8b1e24dc3c883ff07fa064c423890911fa21743a187aa82ab05544af80430a9a25520aac15512bd001e003897312de11fc210856b084606cc0de85af0f7e46142ca853d00860fec2c786d31d8e1a3c3a383e3014a4a9495c86df0c9218ac3b684a91f2e1c6c72c851902ca162a36fc507084a01545d9458b923226c407989748ad71084021855c89df249c3a4893288471d3c4b544218aa2257c29e81558e9225ba00bc4230842006c97e400f93de1d244fd40078e8a16a40c983c90f2214f41fd83ff07fa1de42c588510dbe15ac42b8887120a1eac4af84ef0a7a005c00780070ece146c279874d02aa3fa40ba458b8b16163c4f847798a7a15443b34771809e47d2245c3fb07fa0ee42c7848a8ecf0f244b083ff0b4a1d2c9ee900c89171a4c2459174808706cc0214745836624da39ec7290f421b7634392c28087010c49b45c78b8e17822d5c1bd121d15ae0c983ff07fa15ac40e81a08b4f05945d440c5877246ca021c96f0ee60fac3bc895f018a169c4b085ab008503164b780c50ee61e3c39e81930ee21b7440b86df0b1e256c0de82330e8a243a36ec773078e068c07787670b1e256c0de890f05aa1b744a2477192de03143b9877912be0f1c1dc83eb12e61dc42c7895b037a243c16a89450ef6068c07785ad008650043e4477b9eae206c42b890923661df489647798f1e064c1ff83fd0b1a1de442888f324251de61e385a90b4e25cc4b08f7106fa) (ReplayFast.packedGroup 6 0x158444d814103d22a0c0778a87112e16f42158561034a01e43a78823116600740b0805c91672a0c0778a870c16225a44dc6b514ca3cfa44bc2610b8222844518f571eb6225c04791df14e9225e5158a27242628ba43fc2fd06e507a62de81e903851a8e35586a30bc11236246802e83d316d495f80eb0b3610ac00481e8908316242c28a8a8e57149c058466f8eca1d7477944a181d6166c0f4c473079505062de81c30b6a05043a781e901d64afc8cd8601094206b41d48ea310fd192e09581251c7d12860a081e9233616f40e1874f0c150f2e24e920d094107a62de81c302821d3c0f4834d81a6039444b41e9869a21042de81c302821d3c44d866f0c16044c85b805d83d2066c2b7874f0b6a14ec215843507960174053872b172a192a337c5b5201606b41d383a922ee42dc325c19b0ade14ec21b866f0c9607a419c44f18e5e13c244dc5bd038605043a781610c1616f40e185b5069a05040d683a922ee21fe21b862c879746741e5484580024e021a6c52f0b7a070c0d282a70f9621041a6886d10890d362de81c3054e06943e58841069a2234422cd571c890d360a085bd03861d3c0d282a7069a066c2b8884503d221040c283c926be4d4c1ba839511261a1c8d6887e869b16f40a081c3034a0d32422c1830bee412c05e434d82c20d32153c0d3054d21062de81c302821d3c5f8889b25190dde2c48587168505060a092bf01d6166c2de8871038505060a085bd038621044368377221e06747c7842b115217144518f5b05aa2112420c377221e134c2cc8bf1115614f42a9800911523e8c2e2847b114622b47ad87e71166210480581190c1617b47d248b398e2460465448ab8b32134c215843700123e8c23d85ed1f510dde0c281a5069a2fc40ce83771f1d0d360c1817d069922a626084bb1961223e2b784db1a81222e1768b60908b316c9098c62908321145b58b08828316f40e185b50282166c07592bf08e62102438c4730b6a210642084db07da1602420c84110df47f4807800890b710745f14601830606942fb848da0963a8a0a0c14117e216f40e1860102fa1232300c14117e2166426985bd038616d430081ad074e0eac2c0847b086e00bc2f681508c0305045f8859909a616f40e181130232182c2f68151075e02c20a0c35b02810a9e07285f683530b541768af0832f1304648417784da32920a0c5bd0386065c4468177030a05041cb910f0c0229ac3a385db06dd05060bb900b030a1ad42de87cb10de228c7ad88a11202223488786011cee29ac3a382a70352050430542a790b6218465341a9994a224c1d682710d4e22a20a0d0b70281065e2d085bd0386222c3e582a72016065c0d485b9111e217443d85c30e6b10aca394197a01606142de84db0606054485b842b0952065c0a0800921550a9e39a887083531ad42d081a9034a182c45582a70e8e4044484887b0d3a170c2628b40854f1ad445580e5194a224c1d682710d5a0a9c1b9836d049a50f2153c391054d22ae6528893075a09c434386a711521d1c808890512123d6c43d94630d3a2d0a454c89f0bc2187432d870e913f1364393489d88562a0244dc0d3112f10dc017489381ca078414c488b8b42222c2dc888f10ba21ec91a85c3085628ea447c3c905ce0fc41da83b917b9222e1368ca511160f94088812307f9222e0be910e910f0ed4a234881a2ee00ba411c0d3104521b62a58b4e8c030d6c6218c31187e21b461e4377968a2d3c58d8b090976152c1bb83b50c0121fe1ad8b4d1c6e2c620bbc5bd0f960e4435a817690eb0b9c549487185aa2b8239ac35b10ea21c45a18735161d21d616a8aea90e3388c45182d51eb6449c579486f8d3a2c7a436d1271f2a388a39ac3770e6a0cba435c37f11511c1e383834e8d67288c3598a2490d30e1432988e290c70a4414c86151139202e2158c92891b182c0c1834d8bee412c246417782ee321c1a68c7082ef16844058c811906319464284bb02ed202e2d0834d11ea31a44058c6a869b32741a6485b98da0b64618484f8b422d5a421c8f51625210678f8faa907b38ec0928e5a907305749a585ec906741a45a8482f8bf21c32416c6590e1d20ae012843a8297052c15e461f88e6405c30f482988c61782411c0e5005d20860a693cc903b0e2c0ef82fd1ffe4d4c86e937f24092036988946286bf0d7c3918c00901712ec6f647f782723d5c45085a30b0e1fda404c5eb10851fbe3e091848fdb1e5423986830b6e45c42c047eb87ce32f23f4c5890b863e548b247e3877e1dd23eec5a30fd204e2345c68b16a91f5636b870d0f871f0c387468b94261a2c3ea81b3154a0b8456b82d515da0bb45a9836716ae16a41738abf28861d5c58947138e261b0c8a387de855f1e5c7f8429781d64afc1d982af052d1dde3bb8426800f001c3ee47df800e21c23edc00722291f6600387d88fab2c8c0df868a8f9b492c8748fca8f871854669826d20b23924350824f0c824ac42f08797069d04be0978e328f6b0f8c3d9c7bf261d1dfe394879a8d171dfc3458a1316460bb45a982d515da4d741708ad68f5309b41f287950b7607b436a92db07663e04391835f0ed90bfe1f087a92175056613683e524a64aa49af85f9058605640ad930505fe15f473c47a982f64ea4246c47b2591100605f840109191e16075900e8f0310442af89e08023)))) (q (q (ReplayFast.packedGroup 6 0x17604d805d03c906b61a6836d086a06b21aec1b1001d0c26215849e83cb10ac004809b11ee003c2de856103ca0884184807506ba06c42d884170a2a15ec26c886b111d0d760f08df10a2a196c308407580ea0694809939306ba1c141314309801e07942de85610012026c1fa88f7116a06c41108bff082e0c24464857d0cb6244480943098b6214ec21b8309274907962de809b11ee127c3e385b109624cf2096c4d307ea04b42cc8bf10142082c9bc836910e20dbc1d684250cde512c3508519032a0a52096c2271fce4a8a04dc12d03ca1afc04d88ca8d7f2fc48fa41e5825a0794075886e83cb07940ed85f7886e142228ac5b10a760d3621a875d0629089e0c3850883cb10ac00781db11ee17dc11081e5084a04b426985bd044e16640ca8519082e512c8bf834c844f003c47b85f703ca0884212812d03b614542b6803b044d14560ca84d30a5e14520f2c01b03c237c40f2825a8bef23dc24f4549875a09c41b6875d0bc1127e01d86be847f0dbc1b6824b1d4d04b62fb823f025a03ac3548299093e10ac186412d825a003c11f83f511ee1524284820b030e0dbc3b2883c8a9304b4007823f11ee152402488ca922f10ac05045498a92198c992454986b651cc99885490fba06c45bf483d90e20da40d6c305062904b6215800f03b608fc1ad83f511ee51cc41e85490fba2dfc0d6870502591426411819502ff05fc284489f83c2243c6f582988d7f34fc1a2423f8b6210ac11f85b580121022096c437025908fe21b823f224a2a042da883c825b04b414c423f885608fa1a2c2630d7e096a11fca810b6a4cc2113c26304b6186c7e9413d85320a4435583ad027a227c0518344803b007411f8226922b192c73049138bb637d2488c07700da098a487c1e104b92436a1b85e092073e7c14848f787ee003a46fc1cf11bd12161ec826d1ee6188424286ac91db1be478c86f31e451be637786f91e35234e469829891cf077c9678f6e8b6b16f42a482d9186906b62da81ad03062fd4131825d025b07840504125824a37a40968e32919f389c0938e66824b049c0928de28453389c1148ec88a932bac2a48ae6844f089c6fb447d84e200bc23e88ce91cb10dc83148e38b620a1425393db0699237e55887dd152503f6148862101f923569d390f88c430a543108290915750f4325907f1cc11c962d8842b115600241d9457d8afa1c941d948cf805e208c05e48cd8b12161c62a48cb88560552464c4d90e4a4c5c2f048c5898a12ec62948bb82fe412c1ae48ab8e4a14ec21b8fbe912f131425d8bf290e3197ca28444588a21114707485b897238222b7d3db0a1d07fe2b7926e82bf057c7d6413d8f5e04f2057c73910b502362d886d3011a32f40ff933d030a02bc1d38759062a07ac39c8b8090d71874907413d88c604f22d5c5b30b551e2e3b183c08e674c8c14c46bf8c36199234dc52d078119ce32f870a8c23136418a46019eae24048ef932d22f114ae253852a891b136435140d7891a035c01743419d7a0d0476944658f2a09b423244a1878e2daa204c4a1257d007670182291d65003e2de81c3003a1e542d9800f09a616642c0847b17e20fa405883fc801f16f40e18409003a4d340078a870b7a0fa465e82a714ca22ea204c5bd0812070a2c5d47d141510262de90b7003a003c54384090856162a2fbc5bd216d162e2de87d115023c5a298c5a3241112ae26284bb1681003e2de800f03850a9e29888be801f003c153853d11550a9e00e83e9001e0a9c3ca85b309a616642c08bf10b7a3ec48fe847908f6108c2fb83fd0e8e1d8c09e88ab0c22162c1c8855302ba05442ac93e505ee1f441109203032e17144508ae516162adc425886a854f00745f885bd251a070c15383e90e65003e2de81c3112e003c446878b003a12ac9a68530895700743c5860107d2225c35a88710dd21e942de827b1f621b4c9a6842326860e443ac875f062a17f439a8edb1dae3b6475986730c6a1afc46a88cd09561a6a44bc78b003a16f42ea81c290e32e343c5c00f111a152c1768b4a88130fa42cd80eb257e102443845318d8a14a20c2c6d3102207fc3ac85fb062a197c384400f8b7a070c00e85bd07d2225c00781850d8a108c3b1852987062bda0c2c00f112e00741f485bd05da108c45d8763072206145c686010da61d7c3ac83151f621d8c9a187470b7a12ac29485c509764b9c3784529914a1f943c5864f28a2480a255c7310e5e2bfa0c2c3e90b7a108c3b183910b661e543e885591dd214a42988ea509563b7c2c084bb0b362d02007c897003a0fa40c2800f197a2312204c74f081123161be88c385da2c5a007c01d07d216f42118759197a1f442ac80a303d61d3c0078897030a0bb458b83c305321a1c8d68b5e830b0fa42d9933d0ec6402c40e818501f221fa14bc6a3052d225e00e83e90b7a225c45c84230ec622ec45fc6c5161522ee1f484230ec60e4435a90b71dc922e664e8c6f0e5e31aa44bc01d07d23ec465e8ae50e030b64593400f81a60394007460187d21a84353813d00421c049474409a336180430841e98792228491e88ac828328ac8938a22803b10ac00e85bd028207a444b8a7d15061022459c56f22c5225e80581c28813286c2d085c1115a1f9c8d18a670d5e29b20b0c6850bc1007600e805d89a61664204401d8b7a1f2c0a08a870856) (q (ReplayFast.packedGroup 6 0x2c00e800f07e601742cc806d15022a0c010406d89a616c434784a703c901762de801d14fa2a0400585611e2d0136411819522fd002e215800b0b7a013402e820d0f8e0bcc07584730b36079426c86a30e65017601d804d8b7a003c00588f700ba01b402691f480db097421a87c71ec603ac09e405d886a0d12005c00f0b7a0d7409783d7071a002c03680770f724e4c8318621055e472c02e87c680db0284036903f20c6188404d40a184b6078c04dc2270f8d002e21585bd0f8e002c0f0812f0ec609441058a81001e0e341eb823106da0eb404d80a0846314bc76e41e18b7a002c007812f071a0f5c0f081e3009a08fc14282310eca08f211fc75d288908c6097800f071a16f40f081e3044e002c373867904e20a5421b9066844f16c499e90cd014507862d8838d04ba1f1c1eb9395044d002e21585bd025e002c106800f03c219a43e38227871a0f5c3b1866510c61854113823e83c30024097800b04160834007838d07ae37c40f181e11176152411883b30bc20c0c23e400b801e04bc1c6825b04c6078c0f0842b001e0f5c7bf836b00160dbc1818227030e2202097c03b085604bc47b8437086a0284072889e825f23dc1844021942e286c7048a04803b003c010801d07b2334c147812f04da121413a83930e0e003c01086dd025d09d61ec826d24a609d42fc87c28aa7416436883d904da121409485fb072614ee5f092928487090c11a8eac890b0abc9548392851f003c00e802119a60f6409786dd04a748bc1368247040e3f7c9288823286e17ea097c00f003a0084669826d025e094c07ed2bf01d603f2129c12f001e00740108cd304970f64136944904964afc0758fdf00023f34287424b871e09b4a248f7d07b241643d8824b0c8e091ca1b82530bc1093613693a70a7504be007802107b204bc08d824d0a760a3a1a7c26d04620f641d9834f090a392431086288a7709b446a8902851f10ac1474515823604542d88cd307b209b413a8a5f26be0a4432a850f033243bc26d855317410a3e1268021025e046c08a800f003a334c1ec826d051e00241d9848581ca208c5cc830307250936010812f023605dc48b842b0042003c1ec812f003a509c1368cd3071e15f414780090ffd04be0078021003a04bc1ec826d090a2354098412f801e00843d8801d19a6093409840f98d524152010c021085600242d8840880930e3c5e2877a804310ac00e835d00421454024907f01f216c4a1c84a9241d012600e8131025e01248fa4515803a0d7454088ab01ca23948fa8130860f1c3c3868615085610d4335428f950250e2146c6790c761bfc37340218962008213acbe125260fe2129c27125c108c61eb82ae8043008400e804102610086010801d001e08c437f813104b2095c7444131826250ea118c23100420074129828f0e21094e118800f003a509c01086cf276a1ba42de93c7071e1c442fd828d0f2e094c09882750e46315a13ac79704ea129c9e242758d6a51cc1838095104504c6098812b1bd1094e3cb81b11e420014730943b0c0a439c0cc819507e63b141d988b10e3e09d421e93df0ac108c600e812f8c9604bc48a40218042007425585148043003c00e802104a608c45f090d31cd206644714253824a39a411888d3052a094c5e24021803a008428a88c505a2225a28ad43b008310ac0534021801e00741ee83f90956008412c943a8043003c00e85cd07ba1b64255802103c6145402090e7287501060ca821f04f600147308ec51e4239c47368041115d145600e8914882f0c5c645436984da3df4a248209121a143a141c20f05060eca1a6c26d289209b47be82070c4650dc06b434184321f1a094c3d920b21ec4094820f0a11092e3d8917301ad0076125800f003a16f41ae82978856048c1fb808707b209b400483b30f8e1b5c82c8e4902360a0c13a856109524f12141c30504221de213ac7250e4610d43b4424b803a003c3e0820187ee10ac007808704321a0c3ca83d904da055c2be91290ebe1d6414b86e5150214b40438e49095202c49e281990d6a3f7c1258e6483cb1e5430741278c2a507a02ec5b326790076215805d0b7a00743e380f9971a51ca02ec5bd001e0174053801d0f8e105c1fb81b1069a079200ec05d014e017409380f9001e1f04336801d04020fdc6fa401d80ba049c07c800f07ee09d400e88de81f303e4963427587ee069408c8275003a03e492f4275995e1a6c3c5803b0f1639fc1a08ab483df402c9a483fc824f0174053812683cb09d40e785c311463d6c0f2918117a21f745ba41e597821f745b441278b7a049c20b800f00ba076c0f284bb09820da428a87030c7e07bc88585db0cd61bc463986170e620a0a28ac3f712250da62d88009081222da0f2c00f07ee01740f2834d8bb6007214cc5bd0f8d049e02e866d001e0fdc09389130401049e02e866d001e0fdc09382990482079602e81e511bd0a669cb8e52824f38640938e5c83cb003c1fa90bb195e14bc998409b83c24dea02ec09b00ba0794215907e83cb026c02e800f07ea23dc0d281e5069a10ac03680a103c2012414c86a703590d360f2809b00ba01b447b842b0142078402482990e0a00ec48741e5813616f402e806d11ee079448b81e100920a441d693030f8d079602e88f7013610ac03680a1009200ec21a889e80eb088400480750359) (ReplayFast.packedGroup 6 0x168c59b83b905920c6c3b0877515a22bec597808d09a62ce4924853d172108f61e28ee0846f007425d84b5085606bc5064231897208a625a8200844316241dc805e841b168c482881711461eac8bc940923be17043a386b702d603bc1d04143a2ca2b3a07ecb1f0976282a007c5bd0bc6061c007921a80c32c7c00e84b500bb10ac58e401d803a017403080fd119a050a0bac69328c5050e5798af5152e168462685c3114622b47ad87e70e8503f60308ae481ef037c94640a182fe0362030c377003a017405080f70b46146c2e180611142106c5b140f795422ab42c385a10b8622b43f386af1555028602e801d0a362e7c58f8b2b153a16c42c3879107a6400c5fd81930b8614c435b88a1114603bc07b842b1eae3e5c92a81a1249211ac41b8717028614f42de8561014213840ba87fb09a1017602e822101fa168c46685c3115a1f9c4518f5b15d22bcc1dc87e90f3e2b2439480c506ea0ee418d8de7070e2b845719261156103f6110805d0a3603f41bb8061168503f62c380fc80c30f1c2d185c311423d5c0d088ad0fce228c7ad872101ee064c3c783b90f3e031414f88530e2a0c3c03040fd80ba08842d1872101fa4d3436980ef041903f62e188ad0fce16f43e885cd01fa0b5c3a28b5e844f153c2158b2c84430074550801d152e017400e80e9078a0b2454a8aab0b0e16f42f18a9b04420df40468f7115450886362839d153103a616b8aa880bb2b945bd801d00ba002c75a85a30fba03a4537405d8b7a178c5bd822100ba03bc58f8229044e1b4c106c2ab041908a62d181e2844f2dec2d185c311463d6c5948b270d261cf48128af901be4a343978b208443007454e421b85aa445a10ac2c915b9083672f82a300763b02100c42b166907be16b8b5e83cb1fa48b286990ace23620f1cb1f16521fa456741e185962b3a0c3c6d3085648b200ec187035e00745024187835e002c0c3801d222d06b61648ada832f2b241718af0830f06bc00e8a0a82ab0b345674141a8f2281209ec2c915bd04b616b8b6082530b5c5a040fd85ae2c5a074ca730fd22922050c5a10b7d02165fd80758e9a2c2a00ec0750016007203bc8f5159901d6005947880e30df4571405d8a621c845c44049948a0106a3c801d959e0b2c572400f885616f40e180410b7a4564020801d0e06017402485bd20be1f2c1f4823726860e44153800b04361a6c2cc8a411da633040078a0480bb01242de8ea50f950076005803b086e0072024c8b50b7a01043e585b10da60fa49f440418b7a1f42011c21b078100761c8883b04ba44f4131400f946e065a005c00f00160f6401183f9003a09b412580fc803b003c005802307b20fe400e8049284e01042a94049803a008c007800b0dae392413683d907f2094c95d86410e1d0076007800b004600741ec826d055e04a41fc94270083045408d83ed069d0076007800b00460f641368041022a046c00e935f17321454004401d801e002c011811d01de06441ec83f904da00741c981770a1e2a0c50d8a19286e1acc7aa83d5276646ec29e87248083008c005800f0f620104024911880830074011800b0322003c1ec83f90f620e4c12392511fbe0d740cc81951506224450d93df0081012e13682828047003c011800b0f8216f49ae82968083002c00e800f20b21adc8218cf100e1008e00585bd001e08043e3400b801e002c1ae80410046234400e93b50076281450c858900de286c02e80e900e1010600e806f003a002c0078023276a0d7450d807504c2170445088a312023d6c09e812d02820f548dd807701de509c2ed808480470104007800b004610ac05381df071e012c0aa4041803a002c03a842b008101d65c68a8280830074005800f14fa01043e0835d1436028413085c11142228c7ad80750259050652e918114a501d61ea83f700ea176c289412d94464604517407587ee0f5c096907f00e904b65f88599001247f41fb83d7025a08842fb81ad0336061c41c40a186ba003c00587c1003a281450c858900de01de13085c11436228c5358f5b0e9a29848c08a6c80df10ac53e404180820284007801d00de234454380771082281450d807100ba00ec074d1bb10fa03bc0424077803a003c02083db0b7a01bc02488d100ee2a1c500842b01d101761e7805c81d31584053822880ef45f403b4071a3462892020c071008201bc011800a80df007454388410142286c2d08a650b8201bc45088a312023d6c1ae813d0f4e03a486491ba81d305045174071801e002c1fb80e900e21c1499c819524ed01c60ef925704ba01c40f08c47278e0bf428483331ede09bc31641e183be495c025825d00e22de406988e681d316f41ae801d0016003c5438841014209842e088a50fca2284480821f0dd20fac13d8a1b0d6a2994037813d03c2193c382865f0cc61e34449856101d2109c7898f0705ea18242418fe1107d078600e800f10822a1c0508a1b14ca01bc3a386b50b7a0fdc85b812e827b21f48bc83d3144104be7738f3080df29ac0378a5c8097012c9a993588143003c05c800b803a002c50282d3142d026e2c3885a80ef402c10a81ee801700740058a0080bb0f4c52a40218d7a21ca005c42b0016008400e8009001e01248fe8a7d0b7a158444d402180ba002c007802107f20ea4652815480db15b428c405d801e002ca13849f0043))) (q (ReplayFast.packedGroup 6 0x153c7ab8a69165a068c21980ef013a081c16042f585c62b4a13ec06f04fa2d1214bc00b141e0b84569427d80de2d0c1bb8077163e08c61dc83c90b422e44357876110b224047ad856b2021079625f85c483c717342d587d081430f0c1e38b9280ef01dc0378b41001e078c5a281bb0016283c5698b430a72168c0508aa083c701bc03b8b410b4206ec0058a0f15a614e45a1407780de01dc0dd8296810b0c8445140778362003c241806f168a01bc0dd800b0dd2003c14d85a112ae2a845a1801515a501be0f185db00de003c050800f00de51940f1807703ca06c4170858716562c2c1e7808483cb161c50d85a10b8622b43f381b103ca282a03bd4650016280c56f869d1142240403b41e5876e0b84a3e8350813b09b406d809d1241078e0d7806e81830b8c5b040a18dca04749f5409d813a04ea037c06f01822a74050800b13fe0b8454a40a183c602840378aa901822a740079109152a0edc1c982190d0610ac54d8747153e0f0c1be827c8143078c037800f01822a742d58a9b06fa0f0c55580a1235a1a6454a41e380de03045568aab0b0e078c54e85a10ece170a060c06f001e08c424182f5001627fc54a8aab1552030425c81e485eb01bc555806f001e08c42418aa905ea2a5425c834311fa21ec1c985c485eb003c884823180de2ab42d081bb001627fc1188a948493002c54a8aa905ca27fa118c5b91555078e25a80fd88562a7a037c06f0b7a070c07e806f0b0e00742d185c311463d6c005830905ea078c11885a30b86228c7ad800b14062b741759025155e1ca4397838f0a922b520f1c5a303c608c63f482e51431078e56e873d159501be07e81bb046201bc2c385a30b86228c7ad81e306120b8c0ba8adc80df01bc884800e81fb003c03783e70b46120c2d583070016092407e84bb143232f418d8a06860f01bc00785ab09060f9c2d180a1049212d41f983070d3211641e391ad197a0a9a22cc00f09060172124c5870b86078c45687e704921fa41db8de71631092656e87451599028600785b303da1d7c3ac845c80df16f412481c3049201bc2d1858701422cac5b0924511463d6c0ba8b62814301bc11880a084530dd4a108acc814311640378229114224043d58249001e16f4050807700ea0edc0f4c2e303d22c5a22cc06f045222841248587001e3f1c2f4424980de06ec00e85bd00de06ec00585870b46170c4518f5b0d620c2417a87c71e5108a62d185870b864914114406f80de0924905439d88560182124c06f0b46003c1248b2b073a2d8c1e388a1114622b41dc8f571eb61f9c6f381a322ca2c6c07784cb15bd0926007806f0b0e092422c85a30b7a170c2f480a11141092603785870bee12d4124830788562b42124c06f0b7a1f2c00780df09ca043c36b83070582092409d45f787aa168c00785c317f6228445188ad1eb61f9c2f48fc703c61d0c56e45e987aa168c2e188ad0fce228c7ad8bfb00ea1d0c3a68b1880df06ec03745db896a12ec2158a0c80df002c2d1806f14362d8c56f85b989761fa2037c00b001e168c2c383d50b7201bc8018bfb0a621fa435b80ef14320b043a68b19040a16fe16e8ac48b730f542c38a0315ba12ec34e8bfb1142228c3a68f5b159a21842dc942088b312d42158459166d16e61c48aca8afb0e3c66945538da24fe22a4c4d30b32059421593008a5f0f7c8244515a222501a284c6d1105913961368e2489a30f7c13680df1ee6188415785fb0bf24c6a0b1c16302ba040c083802e8947000402542ef91e64592103d28d14d203641038213072a0bbc194445d8bf60e7a0bfd229108a3892050c9010f561d1c8bc86b71eae50240b591df01de0bec1ef80a12842083c10291a5072e18b40bf80d9033622cc2b0845d027502861ef85991eae2404a1a82fb04e6083c2f680a10335127e0879424890b043c9f843078dae0c1a1cec587073a1702241c5b30fdd11f608786d7232a0c1a151c389010d0a3ea1a9416844f0f64136918e801f0a3c5748377051e0a8c507800f044e0c9c1edc1b115410e86262862506850a3e1ed82a3113a0a8c1ed800f074202e4215828e87430a8c1d083db00df12ec50c83bf0d3201bc01f44598b0e0efc8b286991eb600fc106839287430f6c25d82a307410fce2158b3687b70fcc22c83db01822bcc0f2c58703c90f6e22c83f30546003c1ed8a5c88b30fcc151800b1591106e0d88aaa87e7003c15183f305960fcc00585870fba06c454a43f98a962b521f9c3a114320f6e3f485a3036227fa1d0c00b14050e762158330872710ac1ae436f85962a521b6c0b915e90dae555916515290d762a78a9e869f45945624097812e04ea184cadb22ca2d7a17ac6930d2e2b72179c54f15cd0b4e2de8c34854706ec00740618a9e152c597401d897212ec50b400f8856018400e800f16862d14596854f17210a5e39a8a0e801f018400e8ae9078a003c55085a316860ee41bb85bd0bc60c6c3ba8b0f15fa2cec1be832f02ca1664269805f0e52128a007c01d15d2018416b800f16810a3e4548a84803b11fc00e42838df61be213dc6a70ce509d63e287d4828b14fc0a2426187d616e2129c3ad0bd1092e1eb9048847f1e5c272423780161a2a100c4590ee107761368806838f0f7c0ee4129878e071a046c12915d1007600e84b9096a16c40308237040210ac5738a9f078a) (q (ReplayFast.packedGroup 6 0x123e0de836709e62b7c56e858f14060b9c55785db0b520bc43ab848f159517a61708a1889e706f40d9860b037a17a417083b70c06184442b84f31bce281c3ad8a088c233d5c48087ab05f61d341028a088bd306f42f4460b85c227fa301c2db140117a61b385cd85c2286a2b4c8c1160d132e11384ca8acf0b5450745498aaa1a2a265d4690436050212ec2c91595089e0de81e7817e0974265935d017e079c12e84cb16b62cfc2c78227142a0a1c581826d07b22a9ca11828f16b9132e0f381b1167e2d6c2c78aef03ce02fc55384cb142a0a1c58180b916ba4a9c7578816899706ec0f3425d83ce097405f81e709962cfc0d88ad916b62a9c0dd8a150e621e8c4798f57120202e45ae885505f62c54102940289972bbc0f38ad905964f0212ecb03050e4f02066c3b70199079e5928b3f017e079c50a8287160609745ad858f05e21cc41708aa706922b640258b1484bb2c9405f8b3f03ce4d4450a41e78996079c5ad858f26ba2c945ad8aa7078e13442a441e789962c9456c83b716b6163c8b288f311fe1f9c6f38b1507be06bc55382f1018a2c0c1ba92e3038e0bf4a1082050ede2d7430181e70cbe09722a4cb25162a4bb42b39357065d132e0d78b2515de0f1455384cb15b22d6c2c782f1160615242b3cb2525da3dc407b8b488a932c9406f928d052e2d249718f7089972c941648aee897b0b6454b448f8eb62b32235c2e30a910f0e1c3826106fa14bc55a438585aa286a18ecefb1e1a111c70c41dd85da2ada0eacae5070e2ac20cccf4d070a1cfa038c07115c903960728ae503522812072c2d705b2282a05fc1dd07862d6405f8ad903760b9450a40bf8ad20f0c5ad8b3f16b207742658a15050e2c0ca1988f3017e2d740d883f5154e4e14577826d286902fe0ee83c3167e2d642658a15097a2d6c3498287160650cc47d83dd0f2a21e44798f570b1e06c455381d5017e03940cc848f08d6159c0b385b715de160413684650dca053c52141d587862cfc5ac84cb142a2d6c1438b0328660bac56088f9109217349b58b5b0e620ef413684651fbe188417b81d50d5a0c7436d837928822c522e6cf7326d515a61e18203142a132e0dd81dc878706fc0ee42bf85d62b120eec4cb03ba2d7c59482bf05c62b7215fcb5f16520afc16b8af2857f2ca488485cc83bb132c0ee82bf16b20b5c9158aee857f132c0ee81bd057e17a45a042bf8f2a0afc50b83c3162e0f8c30882e115b6163c1788b0505fa3da40d443c38c220f0c2c783b906fa379c7b8832f10ae2d2c39487311eae2c1493985a716a50afe16b82bf0c1615a4307c1b3152d182e30782e10bb706cc54a4569857e0bb47d889fe8a930bb450142bf877245d447f87e705ae1e5417180c505da280c50282bf14123dac1c18a06857f23fc3f38de683bb132c59281bd164e2c7c5058569159e0afc2a4846506060bac55b81dd02ee143a2b4c2e514150afe4428b2714160afc2a4c2d915c90afe58583cd0f2a0f9c23282f70a92212c37286830e8e188c091826d02ee142c15f8b9903e622fc1a545498d26163c47994330f362be413683e70f2a1b94091872f05d62c8455b8bf10a162e62265c4cb16ba2cac5b082ed037a286a265c60b09962d6c0de85da8997182c2658549164a18944428a0b0c822c7c585856914164e1457286930b1e048c136864711e650cc3cd8af90e520bac9af8ab703be10dc32a4647920201d43d54625910a282c312864185ca2b3a312ca0b270a2b94a21862385d62ada2a4c4cb0c1615242f4460597e217b482d802e8a9318141768a09142a1524307c1b313fd132e26581bd1649132e30584cb037a2cfa265c1af07920b8c1dc917511e60b5c47f87e707e20dd426581bd154e152458a44cb8c1e132ca1081bd154d183e0de8aee8c172c9c5ac860b162e183c308c1b31551183e5af8b270b521d5a305c1bd142e0b8456d81b315520b5457894430c130b9c561460585da0b8c50182d705d22814500944303ba04744ff44cb8c0a06dc08584cb15b118160db8aee8bef0b3c56145e985da283a2edcb290b9b0bb450c45b996aa15ae5b19387163115a69c38b2316a615262c783b9262205d21b0c36125650d5e2c4946281b34a3409a82c1232a083c12980d906ae29a21c6c38d033d1176316819a87c306ec345404b87c209b4025445998520b2462e443387164de2200ce350c590e663c4928c86a30fa40a58ea486432eb47d88c6085eb15a417a4307801e1a2a0cfc3dd033e334a06dc79507ce4c141368bcf2162040c06d91c91731063e1f18cbc80f70f8c3ca82fd076609bc98b838926fe063c5bc8e1100f63fb217fc64300210bd62cc819b0802146214bc0df0716077c7b7935304de18b4048820b21e504a62cc80df0251046617e838b266a05ec78e404b80960abc35385fb0bf24dba025c26d07c23dcc5f080d300960ecc15e81170e31044e5f882ff034a0464089860b0bda416a13ece110912330c03d906b24fd081e1ab93bc834745d41cc900c830f37349c18b8682532fc40cd815d014217b482591568143042403bc093027501be3a58a6a801f01bc03b8b1f001e0a5a04ec2e1141d003e04e806f168201dc58f82f5001e442413e409d801e09f41f3806f00ee2c7c2d586d5030e2c3c1bb8b43154202841be83b90b460c6c0948f7100be1d8457e816b1676) (ReplayFast.packedGroup 6 0x18462c280208bb716242c28cd0830b1a541df8184886313143ee436d80f610c41b684f189e22c8a1b6c00f04df28fc2cd83ed04dd0bce37a86fb1a5501ee03d8ae084130f5410441d599e24c548dd407b83c207540dd807b152e0bcc1838a0515d212ec0e8836c85e701ec54b82f3171a2b22179caf30b460efc3ba8aeb02ca0bcc2c485a30b82228c7ad83230e52220c57180b90ff1144e1c793aa80f7144c1838a97140a2bc4574859f095649142c381d11142228c57a8f571eb649cc5718af30bb61a4c3bf807a8a271844005823724da4afc289859f06ae054c2e088a310ca2bcc0f38aea8c232a5c307c5a30bb728145788ac90a722bca1abc5890b0a31620eac1e108622b94307800f15da2a5c574859f0bb60f1c2c385c111463d6c579818904420d5c8b2872906ea075434388891591183e5728bf7152e2bcc57585a307721dd2179c2f30a25171e1718ac88863078490540af8b2e10442699093086202bc39b85f30b8d176e28d851283c306c40f04321877e176a0f0c1e106422b92305c5f1283107860f0832103622be2301c5450e963eea0f0c1af03c117de1668b268bab15ec2ea41e1836207822eac5970f0214621a3c53d068e3a520f0c1e1064217543808a0a890f151424341e1835e07822edc5a10ee9078619081b116522cac2c481e100df01bc34541e19416002c0f045a78686280a2cece7515a9159e3ba8b4e8a9314fc5a7406f8a8a01ba292c2d71609009e07186a91c0a009a289c54515d913ce3678473047e18742f9841d27750bce91d82f289e30b5c5a944cb83be009a25bc23116aa01c42a28a6a88970b5c2fb4321835e112c570844b140a112c25b85d5099608dc2cf832107721dd45788aeb064a49b457443218baa06741768320899712dc1f585d5009112de25b823715ea15141e4874b17223adc466858524da316225bc2e1181a16246068231181d112e16a844b140d123e2c48230890f1d2c75b444b85aa0f1422582370016167c8268a190b1208c41108a1b070e28041be881d1411112e16a83eb143216241188a5b0baa4882222cf5b0dd510863aa8bfa88071aa49a743cb846e51e21e1c2e115950ea636a870e874f4fb411f86a2873711cc2cb8fef1c823eaa1b3c59b04dd0d2e1a5835986b2111418e4359887e112c2268e128697167470b409980fa062a036cf9700d9024e04c8093005d0c5632185e084170c5430e93fc84133d5c104851323be082c07786771d4600ba19ac6d71b6d0cbe2d8860086030b6c1648bcc85eb107c24e42d190421602147c5b7021e4fda137c5b101c211cc21583ca844f0eb4180937c842f04240174209875a19720fac383228507ce137915683cf133c27841ad87921f5c80641858d7a34aa0aac72f099e459a062c0c5035a2c9a062c2d702a902fe17e930d267d027636084b2809b01340df81e680eb1d2c56b40718e962d52026c1e7017e027403880c5163e01349ae8a9c809b2ca41b38b2b037a163c1368185161601d442a938714e22414484868b01de3d6c40d886128121b5c57c816b276e0b0c21b8f6f074e01320c2c26d07be0a3c3a48af8818b06141b38b45168603149ae8aa0818b16a43ab8b0f288609b41ef943510ae03143a48260830b06f436b935d06ce061455689ff155607cc54d944110e907ce2c783c90eae0df419785a51ee21ca439883350d1506160de86d704da0d9c0c2858f03e607d41dc820907560f7c1e193b7056e0d62104d4350586215c47980ef0e8629c20fac5a907721b5c136944304f607d415380c506b2215c42c8209120250d47ad8315225a0e9c15b933f0e8e3e5c24741f58dae142c13692171ede1a1ca3188ff0fce048c41180c50c5a0dd487a41f386ce1b5c0c2858f14360bc458481f305ce2b1a0f9c3b904da510490b8b1b0d0e121c6f3418594322d8c0c28b1928860b9c56241858b520f1c3a6837d14e244b4077890712160b0442687e703e60e6c1a5407183ce01c458f8ae9037a159a038c1e7017e02740388885037a282c594858f15ca03cc0c28b2b254e29c440b80750e9621947ad868b10c22be42158b1d03ea0b4455b41f585fa077c1c583331fba054c0b2872908062c820c2c1bd0f7e2b941e88a0b1652163c36987b310220f8c3a38b0b03ea06149f1870d0e1e1a2c2108b1d0cb649f42a3817104ce157425b85fb102e149457c816509aa1cdc43b82f483eb1ecc1f18b0b0f7e20445058ae501e6067455b8217072a07d41bf8e4d1d66331c25b8ff31cf6484487f81710a9101c60f380bf013a089c0389412866b2a642d38aa280e301c419a84cb0c1d0cd61e485a909e62bcc2c782f10eae2b8457181df05fa0e2c19983350e524cfc479815b1eae144c41291df04160ea4077882322ee18b2279c4f30b1e0ee416a889510c2484c3d0879f140e28443438729254101c6038860300e2176a301cab105ce28122edc2d527c101c6038860f00e2132e0d982d513fd01c61e384cb0c062bcc0388ae30b1e0ee419783f105e21ca442c85db15c1180e27983b90b1e132c16a8a0905e20df46f38a07065e216439485db9eb63f9437644f385aa2862265c4cb0f6a2bd2265c2d50f6a286a247c7290e4d02760f380bf0996123c58f8ad3037a0272247c48f159e06f4505836716562ca48b288f31eae240416e8ab7110a0bec3d5820500e9))))) (q (q (q (ReplayFast.packedGroup 6 0x61e28485f30bbe20ba0c0c181007a0c2c02885bd0362047482f852f04e604640c387ca834310348874181807a03a418580510362060408e851b07ca154c50f85bb0daa07b475292bd058246947e784cd16f2091c32a41878b761b540f692f51d49060601e830b27e601420bdcbe517de484c5f54155807a0c2c99080508297466c5cc403d8616014408e830b00a2079c0aa80e90a3616f40d7818102f616649468165007a1e542dd8559243a3a940d084650db61b84952840d0eda18bc39b85d4807b0c2c028910f02f603a428d830b00a205540c0876b1062059494681af07ca052c01e840d04da3ebc0ef82bd0526480419c403d86160144074851b02aa0604266817b02ca166401e840b0012131a01ec30b00a2079c0aa81a702f613840c0821f01d2146c2de855f087a104401e86571bc100f6230803d1b3d05ee185805102aa05ec0c0d269023105ee0f380e90a3616f42ad90691b720c2c028910f02aa15f40d783e502964d6c0bd82f51f2a09e20bdc1e701d2146c83485bd0ab60c2c028910f034e36e42cd847305a105560aa830b00a2443c074851b061601440d8817b07ca059402983950296094c9e8876f057a061c161417b835e079c0d880e90a360c2c02885bd0ab641a46dc817b03b217144518f5b047606040fe82798b3e146c1a1846b016908ee1ca93731dd2389c467901c82f706bc0d8919b27ea413c0bd8e27119e0e5480e8ee883cf16f40d887d083b300742558a0e83430eb417e8350831f1e543e3414b875a052a0c3d2a920890556185811d00a1044616d8abe81ef09b48e440ed84e63a8a074c1af06160144345800f07ca1d3c8cd811127ea0ff205fc53f1675014605f80f700f607840c38051037605541c482fd07ae146c0c780ed1142076407482f4831f2aac3018aac82ab0f5c1c481bb05fa0bdc19580ed9eae209493e8a1a80a302fc05c8187017e03dc03d81e10376014205ac30916810146190838905fa063c7ff928d02ca094c02880b521b2077c07681551142228c7ab8f5b24fa285c2d38a18831f0e2417e859f0a3641a40ec88a111463d5c432818f07a249f40d08a19108228440b581e71c22054c470418f93fe2aac0aa8aa3154212ac2404187817e06ec0f0807b01ee09e40c388a1031e08ec2b5418f84762aaa0c3cf571202063c0c38aac86572284190cf0b04762d7c2628a1885ef2aa44ff8aad098a15145bb936284f309e40dd80be84f302fc05c81e101ee01ec13c82f511423d5c0c7832085eb0ddc5474279817e03dc03d81e104f20f7428d8155031e3d5c45081d90b6e45bc364823f254a028a13cc59b02aa063c7ab88a103b249b4946816507ee16dc239823f241e028c39c841d06764f0c83641d9828a167c28d90690b8216245a6418fa4e604e450441558b3e2aa44ff8aab098a15142c485390b8a2a54451926d257e21940aa8aa28213165c2398109020a19dc17a802e83131e542db914e81d349b4647838905fa4a340b2919b20ca035486c8001049642e485782790bde4204708848909361c2a05fc07b01ee18040f080bf01d2063c28d85bd03122d8c19584b6831f0f142cf851b20d2063c2c483b91dc2159a0c7c51b169a2d8c2c284b681d3078403d80f701d2180405f81d9031e06261dc85890f1e064c1e2859f0a8a06245478221011e1ca44518375053e0e9417b9064831f076405f85bd0a8a063c195c59506ed063e1e28fb702e2063a0ecc0bf03260f142cf851b20d207643c7858907720cac110808f11460dd416782c9053e21947ad859d074a518c99f82f70d0e1ca419b888902a6079c55e41d9969a07640c7c18f163102fe2cf854515560f142c4832b0442228c1ba837d070e0b247ad8a9b152602fc54a460180f6078454e80e901ee0f4459485890a8a3edc24381711656063c585444b96164e1c59544238b0e121a0b3c595173503a607b807b03c2059c21183c50b7a0e6407482d70bb62d2c16a853f142e3edc2258171052e2c5a211cb27153a2ca42e98a0b0b120f4428d85bd07322c847a281451f6e0084452817116561f94585829707c62adc211872f0ca61e1a050c0a116690d0e2de8b27159e2ca46f784c5097216241a18a0b163e23f45fb887b1e8a1702265cb0f270e2d120b3c0c500f503de07b816707c10db67ad820c84931a9438841678492059c0dd80f6859b2d7c1668adc82cf03dc03d816706d9116623985b1241e10d41fcc5f31aa9059e007807b0b4602e42d881cd02ce210482185c11142180450d4167801e002c0e685a302ce3d5c45083f9064e00e42c482cb184d0fe60058a8705960fe21b6c00f039a002c2d1836d0b1210ac03083270b82228c7ad8a0306860c8c3978a8886db10ac03092cb064e2862190caa905b227fa124c0f703c209240dd832086bb003c29e8b7f015e0d72190c1e1001e02e400581cd04df2a545558aa306422ab2124c1bb049103de137807b03c20db455285a30d162d541dc82c90eea2b5c07b8b4686db2c8c137c00f04de132c1b6807b0c461a2c1e885bd17ee20cc31291bb01de0b245c6857308b208c461546258b121614666462384de132c1b6807b0d160f445fb8c9b13b216148dd80ef171a15cc2c88c1319461a1c6ac8ca084df0784137461d816600ba265c36d03c201ec137868b173a0b3c1648b7109962e0a137c26f2415) (ReplayFast.packedGroup 6 0x376c06440dd803a0c2c0288087071e44a400e830b00a2021c1ec826d05420e3c11b800b007a1dac82983f7049a3ac47178321046a22840958a9280e31e541f3930508ca09b407180bd01ee0a54310813f005d007600e830b00a21fac03840d982862c7a03ac00f08a501c606e854501d201c403a800f007a0c2c0288aa5060e2d5c08380d911e503a606e854500ea0ddc007803d154a0c1c5ab8b55037608c403540dd80ea003c01e803100e20c2c02885bd01ba0ddc2e088a1114624047ad80e902b2070c083815f01b22d148b28ade81b324047ab83df286a0bec15980d882bf2dbc5b14107967a2d548b28ad681bb01d4007803d00620ddc2e088a111463d5c7ad80e902aa28b493980dd16ad01c600e830b00a21fac03840cd95ae0334589407180ea003c01e801d0dd20c2c028829b20d201c206ec00f00fa161c2e08eb71142414c4808842816b15245ab40af954614fc5524075807a16f405a8595016a01d400e830b00a202bc36a84830f761f0474a8575030e1cdc1a340af80ea15141f0803d003a01d42a280dd0a9e0c2c02883d9016a165c29e84d3015e0cc459b8ad1077e041c58682fd0eb60e2419441078b120c2c02882a911e6059497f40dd86ba2a9205ac075073a41a203bc0bd07460384316810700ed01d62de8075007a165400e830b00a202d436a80750b2e120c28987bb191e1f0406e85750f6e1a940af863d1fea3f3c20881650a31057e3e083a8816b16f403a803d0b2a02d403a8159039a16e42c48a2d1f6e0f840b8848716350566185805105fa0e240ac858916c63e0c194415987120bf418580510b46170445088a328423d6c5b18adf25ca0c8a05ac01d00ea00f41858051016a1fac55640dd8daa120c28987bb191e1f042bb87b70e124a5c9528ff4816b00f454a8aab077e16242d091a3016a170454d88a305fa0e247ad92e50f3d01d600e86e9007a0c2c028829b01ba1fac038d38904de00c40c985c102ce228c3c883d51eb621f475b863300e201d41df803f0f3e072434686070e25037600e830b00a21fac9c4803d061601442de826f0b4617044508f571202059ca0491df0f5605ac077874702b20e8c9fa862d01ba4e248d1815e82b300f413785a302ce4e240ac416796c62b7c3f18b4e82b30c2c0ac805082bf2c6458887e3159905662d185c1114224047ab83d9286a0bec15982b1221503761ef820f10fd02d62c485a10b82228c7ad803d0b7a2e445be83bf1cea059a040cb5f15ba0b8c594407d801e132c59e406b88962c8a00ec03d00d6003c1bb80810b3e2a3c4518f5b003a0d0c05a82e315ba05d4569401d80d60ddc01e8081151e228c7ad88a11eae03a4939815505fa0c2c02883df0b3e0e24412807d024a2d140dd801c80fb01ac1bb803d01022a3c4518f5b11423d5c074927302aa0e2417e859f001e0c2c0288fff033e09cc12980dd11c218b403e915082ab2c3c5669165163103a61b58aa08103003c5528b3d16a62b5c0408b5481a30f1c1e68b0a8123135c0af406b80d62fdc04840ad885e19da048c0e90616014403580bd01a2038451f862d041e041c09085bd00ee15840308e451cce3b24056820f020e0b040e3838b0122190c1a240ad815a19b479a8631045623c2068c0e9007a0c2c028806b017a034451f862d020e038403b8155020e024409d415580c216f42b083950cda3ba479a8b6d0482168c0e785c111463d6c0bd81038ca22b0a068c1bb00d502f6139810308ee034405e413f820e089a074c06b06160144147806b0b7a06ec3e740dd85fa09f2035c13f061601440c8830b00a216f401e81c3027e15f4074816500d603742a2868a81bb14f42cb84d324764abc053866d01ba32ba035c13f0b7a00f40e188d101d24a3406a919b039a1a2c3b5818d14d200bc217855f00d504fe07485bd007a0c2c02881c307b2063c1fb87c7251a03548cd85b70dca378426b802f1486142c12940e986160144074819101d200f418580510b7a070c1fb919b02aa04fc1f382fd0ce23ffc10281c7086609cc28688e0827f16f401e859b01d2070c1fb830b00a204fc2db84730d0606243f68df90292238209fc59b01d20c2c02885b3027d05562de803d2336070c1fb80e9061601440aa82fd1ffe49fc13982c5080105562cd80e9061601442db813f88e61b9495a40e9807a16f40e180e905322342074c0e90532014c34540e986160144074859b233611cc08a811b027e18b498f87970f32000419c8e39275e1cea09fc5b108e615ba095d435158d03a61858051053223442be93b70616014414c857d11a20e7435b85bd0856158405388cf01d1049656f8b450fd22d8a08ec2e1165103761218df2812f037404b411982160f949df818302fa0ff433b80ec822f2ae41bd8b0c81d3285c50d8a11141228342c284bf1a7901ae8298f4080a7146c3b5905300a500f60d7803c80a716f42ad90691e8100f60c0803d01d2146c0ce830b00a20a6c2de811d067a014c2ad90691b7214bc1398119022e069415a82b10c5a3a1479d8ec91ce618d4035813f02e5046628d85bd00a6156c83481590232081c88741199b7214bc139811905fa45b4a068ee90a2a049480e8e26823b00f40aa8181061601440ac931d01d2146c08e81a12519047628d9069034e04742de851b20d2156c733812b1e2d069e5048a7f1435)) (q (ReplayFast.packedGroup 6 0x213a07dc26911dd03de32f824881e7043c0e940d991d20cd2047c1bb011d00c60188aaa8143403c59b408f803a00fc0508af901b22c240d78b0715321b7c2c48545011d036600e80a115f2123c58340d1807e007403d8b8d04b9033e5c6813c814307f40d780a1005a03361da803f15561b7c0f340a183fa2304039408d952e0b2454e4081961201ce0168b6280d7161c57a817315e100fe0dd803e80cf1cf4594403f803a00fc57c81fd034100fe00e822b001e01ac580803f00622bda01fc03f00ce01ac00e8b0715fa08ac2d183b9064a2c1436a800f160205f41e3854523760884077919504c101ae115806b001e0202033c22b0b4601cc033806b0305019e00e806680e70074115800f00e62c04040c31b16a901ce11583c7003a00fc2d1806b00f62c1c1648acb0b6e1b4c2a2803104422bdc13085ff0bb209ec105406b82fa08ac1e3823480cf149403d403f807e2cac115800f16ae007458483b5168a161c1e3815e807f08ac1ea8227003a003c01f807315f900fe00e822b007e019c582813f160d019e01f817d00ce08ac2d183b5030602840468081027e0c2403588f281434e1c2b5813f162d02361da822b0b46510c7e38857114246cc9228381158500fe0be8067003a08ac00780a116022c1c9c383b915ee00fc04682ef159502860be80670456003c0508b55019e2b5c066849f0221033e115800f09a20e7c589868703b102861da817d00ce08ac2d19387007e0284068815502e21702050c22b076a05f4007849f040e023447982db069d0236079942106ea045a01fc17d00ce08ac268839f0ad61a1c01f946280e7230459e406ba70e03cc08b806b0451019e00e822b001e019c5a28b5715ea2cac5848b63059204ac07d8adf169e12d40948b3880cf08ac083807304260234107801d00ce028404d8599160a2d7c05dc12b169501ce0be822b020e00740398b1f03422be45728b2902560ef459080bb159e040c06c40bb8b322c7c0078bf102520ffc58e815d096a075c0f9900280e705f400e822b001e01cc5748afd167a2d0c164812b047a2b4c59d854302522cb2039c22b003a003c03980bb16022d54164889501f62b5c89384b5168e04a459840bb845601cc374817d003a168c09082c9019e2b2c07b80bb096a2bfc0948afa819f05f411580730592003c11e8207003a08ac2d1800f039e04a474a40738456003c03d8aed15e60ed40958aeb00e6056456440738b32037c1ff8bf102ba033c0eb813b00e617b211ac3b502bd0286107822b0b4604842c3806701360b2456d80df07fe033c05d80f7169612d405085ec80cf161c107822b0b46048403d894115e20ed425c924505c614c48018bfb1142228c45386ef0d721aec3798f5701e63d440338116844f2c7c21181a08307003c5a98227030508ae0d7801d1532003c552802d1555089e39e8b54842f2b3c2fb8ae484272c7c572809b164d083e0078aed16a6026c0c1420795ae230456f41fd805a2ca20fdcaed005a2bca0fccae511822bd20e7c00f0b7a41a42ad87cb0d6a3cfc39888b916c62d540e78b4c83eb01440f08a9883e723a411c4175a58205d20f4c3c502bd079e2d183c703e9077e5b58f652301009e35493ed004d07661dc880c83af033c10b40fb8b121e3c1e385a303260ed439085c3053e228c45683a51eb61f9c99f830f2365019e3c88067032614840b68751106e11bc07d880104d61f6c3ec83a5080a075c1878612827f0ee42c485a3027e1dcc51841cf8a8228720d3c00f154906860078b2281cb1ba4072419f8b1a0be2063c1f9018d061e0ec804c8307003c59e41818a7a0d62030c061280902d62cb80b4820f0f1c083417f86b601320bec377009901461858050819f033c0f940158b5200520bdc2bb069905d61dc876081971efc1fd40c7875a0d7a001c0cb0006031a0b9c4b9187505c607988f282d70f548dd851f14e1059e2d185390fba005208bc5a1022d057e2cf854509490566081916481771e441e38193028a133c29f88a110a23b84047887d10323edc236846f00ce18cc05d41438cea1b0c3e988da827f1624179412b9026051208bc3c900bd041e1ea83d11889010e48288171146010c2e041038d3200fe47980f3007d03de39082ab147903ce7ab89010087010ca0440e985023b5a06ecdcd1ea6221a06dc4670d09034645088a312023d6c6e6815481931cbc29b40b589ae0622057c0f31f6500c62a2803080ef18a428782c280d70f1c1db85a30b82017c0358f39114101ae1db85a303d21702029c47322b500f627a849080630f340b885230aca3eda00ec01d06160144043803107be09b40bf4031810e0074185805104da00f42de80dd00a63c9c06d800f06ee00c41cc839f0d0e01dc068806b0b7246b41dc87a111e623f47ab890110f63d442e0903b0f5602d203bc00f154a2a7405780c880a700741858051010e442406e85bd0fa2007401e807701d20e64029407781ba16f43e8801d06160144043826d007a038c7b7839524da01dc33680610ac23cd477482410206045a074c00f01ba00741858051010e09b45918b5305d2237455f40dd8376021a064caad03f62a6a043c30b00a2007401e85bd010e0a8c0e14087807a16f40e1801d001608dc185805104da0f6404392a90a76037492994230bf217ec9be876b20a6392408a83f70426) (q (ReplayFast.packedGroup 6 0x2be2001c3bd000600fc2c481bb0b221a1c3d08f5b112a08340354003807e11fc0908003017500e60038039001606ec59580cf007d02060e68b548087001c0408043007e2e3410a408183de010a035c5bd193e326c7a28610808706ec5944039800e010c0dd80388087002c096403980162caa003c007152e001c01c804306de0f4c11b8aab0b12121a021c007012d00e600389fe8063168c0214007800e00e4018851b02a900e60038031003a04a409c881b12122dbc00e800b010100c63458021839a003a003c00700d6008405f803915d601ec23f86e900621a2c5799127065e23ca01cc00700d602fc1ea80210b36168c09c881b12121eb435b803901e21a2c23985b107da517422c40f18a362d342c49069064d00e609c8f571142168c0a28039073a1a2a05fc00b15ea002c09c8f5711422d3c2d1800b10da00e2010c00f0d16008407a807a8043003c010868a80d703c403580bf14260f544208a8703a902fe00e80be81e3003c3458051017f2844503812b143100860bf87f7017e0c9a003c0071552008400384bc812f002c556402193fe001e00e8021000e2bc2018c3d50f22168c0c985850a7e133c75b91bb10fa430c3a980f10285001e04b8021000e00c4085868b039a0f541ab84c520061adc98985308217025c00384c503a103d6575812b15e5025e04d8021800e00c40109385012e176c02383d1000e04e440d8909201a008204bc00700424e140188327012e073485040c7a78a1a2a04bc32702724e147ab88a105a6025c2158b52812f05145a540218042002c5b04021800e04e47ab88a1006210c42628f0b0042011e0e6868a804316140058b4e800f2814503806b0062001c50b8a130b4643ec484887b004216140e68a13085630140f28a788043008402381cd1425011e8218a12800f01ac018847f143204f4001c58902560ef43c883d10b46064c87d86bd030a38240108905120e24244808c8d1a5612fc28f851d1eb607240b7816d02d61a4434486f7108e1e7c07a84710fc21cb43fa87fd000e219c3ef8003080e18e415681f7074a44141898311008d01ae0058a1a806300c404b8ae9001e1a2c005806a8137002c57a40978fee025c9c28b40812f1fdc0058b44806328140058a1b142e026c507400b803a031c00581110b7607840f686d5006200fc047810b04fe3a942748b01012e0462018c00b022207849ff8031001604440f080c7001e281c17087a915950446088803f051e002c03d81f50062044408e85a3078a00fc06386df02e904760058b06818f00740a080c700162c14018800b05da281a066c3e70f2a166c08e80cc806300c40058af882830144005807b0a4a002c018805115f104761f3859b01c20ffc5f884e504da3dcc0b18ffb057a05ec88640cd819a0ffa07dc539159d03361368fcd0659019e0338b1e814311ac50b808d85c22b6a005c00b0b12023401f8a3f02a60c7c01f8a3f00621e54016836716450236046800b005a08da005c08d01422bcc884808d01422bcc136803116520ed450c800b05da2d7c5e780ef03ce1ea455540a1811a00c459480a1035e0f145b5885d10f60ed450c8237035607a459b817d0f0a4e22050c08d00622ca41e28b6b10ba21ec3ca8aab0b460b5419f8a19169a00fc07185b7201e1022046c11d019a162401885bd005a1cc407d82f1069206bc0508aa5011a078c54d40fb819a4604479802d023a00fc1de878f00622b3c591828f006216f407d81af153903ee0c985e301f504760668589006216f401687310d1604740ef8349078a05040f18acd05c2282208ec0cd230200b4345800f11e604441de878f061600c42de8acf27fe073421585e301f622342b08391054e3602088c0312415033606681af00622ca42f48adc819b2b74555803116520ed40f380ef0942044450c803f01c2168c42e887b067e2d343ca80cd0b6e0e6c7cb8de0822300c408e40fb95ca03ec58540a1952a0c6c5674031814200c4063c28f007d00c6050803100161a0c3728e49018e1192018c1b1006202e4083c01d160e2b2c5038b050b062a62018c1b102be08dc2cf811102fa02e40c385c311423d5c0838159005a167c0508aab00622c641c682be82bf0444007815f0d15044605081110142057c0b8868a82e71624042c0850b8505c610c92ee82bf02e40838159005a055e1728adc822309b41ee879502ae1a0c3728e4908c60da494d83ee814302840da811082bb167c6e98b5e8223044400580a102ba057c0f082d903f5057e05081e10222002c083868a82bb0444005868b0142078405c8159805a2d7a050c1110376002c050815583f601ea050c1110376002c345859f00a202e43ca80a1027a05542e984c5153204ac39e83bd15462a845188599257e03ac34385b708e6088a0aac1bb001604a4345413d8b122c1450b83bd0279028608881bb00161a2c05c8b5f1556286493e84311eae05f49c488a101d606ac050413d82422c14554812b0fba04e41938b4b030e130440b853d088a2cd2094c107140d045e8c0873110d104460d880b90f2a06ec08b81110c1d045e0dd801d15322aac54a8aa913fe00b41d081a707c247f45bf4111837600741668111160a174c50341118b4606ec1de81110ba60c940838a0f0eea0f848fe8a108223285c8c088150271041e0168a18810f021c50341038b3e) (ReplayFast.packedGroup 6 0xc56c40dd80063022068c00315dd033e0018b48817f000c59240bb800631da052c0031605026e0018c7c812f000c5a8408f80062c52043c00316b902160018b588103000c5ad407d80062cca03dc003185d01de0018c1480eb000c612407380062b02037c003177501ae0018be680cf000c5fe405f8006285202ec0031881014630a87f0809b1e5c3cc85e08097000c02640479fae13b4186404381c6492a01fc379033d00e601c812f1dce3bac3be8f4680731ca444c8ee71e661e0c776403186960604018831d08863c12018c44f14a100b60018c5e8043000c245401d8b5a160200ac3c92019003e001828680172eac001c0030042007400a800b005a2be4007808b0785003e01c801d00162c1c2c4802d15f200840908003001e2bf434584bb05c228f46268acb05ce1adc3aa8ab328822bda016c01d00162c1c0018015005a2bf40458acb077e162401c85a1004204843ba8aff03622a641ea8487008d00b600a800307b200740058b070072168401084bb0d3a1fa44508acb04da00fca1a8af700962a62003c6d7000d002e01c800b091e002c01880390042048458c80dd0d16017400580390b4200c458c88870042048406e885d10f61a2c00780150b8602949c4400b806200e4010812100860144260800b005a1a2c02f8067036203f202fc021024200b4345805f0085019e0e6806a805b00b4021400b804212ec005807d07b62c7a028c051008700c40108121165201cc345804300bb13041f94043806206c4555800307b22c6401c803f28aa2b7201fc039079e00540108121000608dc045875502fa2fea018c039006200fc247802105c22b7201fc0390b420084090803f0b12010c345805d0362460447e887b0b820e4c010812100861a2c01f805f8b1200e41b6918080bb008409080430d16017c260805c80bf00fc028c589007216840424043805a00fe01880390042000c5948add03622aac7c185be8063000c0188015807200840908043002a01bc46180dd046e028200ac0390b420084090807500ce01ec01080390b4201d403380430242014458b801509822cd40d88aa9270e10ac345401596be01d456d8967004200e42d0806700060a6c00a803e80a300e42d08021098a05cc01c80430042131402880030b4201d403383d902422b7458c83bb00ee1a2c0d88aab039a4e2402f40778072010c01085a100ea019c039c00b00e501462d08051030501d60218039003a0084090823700ee131403a8b0715ee16241e7842080ef00840908237008600e45938b17270e00fa03ac021024208dc01c85a10006131402880eb00ea0ef451886871ee501d60108121046e002c59480738ad6106a028c5a102fa170c45089011b9a2c6439e8b0e80870084090805100de010c050406f803a0bb4582404380a20084090823700860562028c0390b420084090805100ce01ec01080390b420144033800300e6131456d81b100de2aa2039c02100721684028806700e62d7c4b38adb0b12059c01f4073804200e42d0805102e6055a033cb2901f62c9a028c0510006015e1ef826d055e4afc07582910c42000402b8fcd00ed014601c80210242000c0be818700a228f435b807328820282028c17d007216840108121030e170c4518f5b11422404007868b003a01445838b0503462bf2028c5bd00161f1c0108121001e1a2c0c3817d007216840ae806703a2509c0d88051155601d408b407b8362041a039c2ed0c1101be7c182dd1585017e1548fc480a30744549403f83622aa201cc003001600e45568051007e4c845b0403f808600fa028c00b00722ab47c6800b168a161c010800f020612ec2e188ad0fce00e4556801d1612000c4438b1b00862d8402582e115bd010e1768020807f002c7c780398042168c01c800b003a2c245b183bd024201cc3458775039a2d3a01cc5a30016007458480210242000c0078b450d16161c25d85c311423d5c9398b1b16c6049439e8b610063048c36b826d07be0abc7c08211094617ec1494021801600840dd801d00622c1c584848f15f100c60dd8039008600fc02880310792077c040403189c206ec018803e80a316849c48051076a0f241c1823100be152c5a64051965222340998b20808700b44608b28807306ec0058b6316560c6c0d78aac8043002c00e8a1b010e286409485a1077a284c3ba80211421001e2d8910b023600e2001c0030362001c00181af140a2b941e5800303c2001c00581f88073166c23983ed27b610d42c080e709b20fe2018cb23039a2c82003c003036200c409080070006078401c804300a21a2c0e682d500d72c84405813280a3010c001802d03c1010e01882d5165100e601880030242003c345800703c200e42c388c1163d00e6090800f00dd00c60188003035e282c01c8237043500e600181af000e078401c812b142203745048113043500e600181af143100c60d88002800f000c00581af070a06740058f8e8007001c0018031155616240dd8231153900c604b8003800e000c018803903762b9409f8af1011e2bb401f858900f60734106880515d500e60018af28063026c001c0390086001c0288003011e00c402881bb01a22be2018c3bd007e16240dd85910d0e1e847ad8895041a2c8a001c06b000600c401f81bb039a13c2018c3bd0b1200fc0188f5b1fca1642035c5250376)))) (q (q (ReplayFast.packedGroup 6 0x23606087a5011a03143e4408d818a021459381bd142e04f404640c180860304062c1bf010903060978a17010a16bc02580a10182057c07592bf02ee11949238f7325be051c351823f02d10066062801915c904f6025817508e6493495f80eb027a203c7cd4175809616b42da40c181ca285c0d48b2680a7017c1728084808705ec595808700a62b7c0ba81210096010c5b082d7018105d60bd8b2b1436222c0258053171a2b7a060c17515e9014e0bd8b2b018205ec59585cd02f62cac02982c915e9014e0438053009505ee0df808682eb012c2c98a1b01c605d409d85ad08e633d4755902b09661b8c1d34175821e286a050c17f01421904505417389f232620b0c0091ed5057e0af82e705d62c9a0afc1dd1585055e71d8ddf013e38f20a8ce2d050903262c680c8829f049405240438d52010a0a5c645045d04b6042869501e1048e38d8314823f0bfc347411d8b4a04b203ec44700f903b6224807c81bb153403e40d5898601f2065c44300f902de220807c8167113403e40a98a8e01f204fc45100f901fe227807c801b013400640518dfe014202cc059084a109c27d825480df0dc4065405b9dea097a023c43f00f900ee09180f08007000c06e82cf00dd00a6083805e801f012c00080290c4e1934006800f01c204ea00cc0c50b8d003e059803b0052003c000805b008e193403f809f0c4e017c2d68019249e10a401a84b30af619ec2f0830508f600bc054821d06ca106414581f081530c14313805b085209dc41890c103e23e941b1828a806b1c2c0668a168033003c02f85ad0c4e016c82b8001008e11542e880b3006a091c326809f0152178400c93550f5e129c80b80388033189c0548019001e017c2d6805b20ae00040238455005200d4123809f094e187c315803881530064007805f0b5a189c02d90570002011c22a85d1016600ec2fa86790d0219fc000811d0606057c5058a05059249ec5014019801e017c2d6862700b6415c000804708aa1744014864d085202dc00c86cb015102de2f084d50fe502ce014800f0002016c31380b300961934006807f093204ec076805f005e16b424884dd0106493a059c02900b601fc04f80b305660ae4025800124f64fd40a588348167012c0668172805300a4313805b0002003c15d80b3056205f475084750c9a1784287810f09ba007402f40b380520adc0be8ea10002016c313864d092a02c428784dd029e4342014c001008e10ac0be80b30002189c02d809f1d42035401d864d00fe02c40148105005e13740a685e10b9620d433e824b042e03140cb40298002016c313809f006a011c123800f02fa3a8406a864d0162115403f80b7005245c426f871d007102de02f802f023e05340dc91228167016c04f817d1d42035403f80b71aaa02cc09a802f03662ffa06ac593092a02de258870b02a1003e02580010c4e016c326800d008e03540ed812108aa00d4123807f013e166c0ab845d001e00a405b819b0366058427e82b700764a6c01c41578002016c02384110c4e035404f81f102ae4d9495f4161908a066a0abc64d001a076c03f802f029a076c25890e5095e00742488151819a02120a6c4dd096220a206ac05b01aa012c2498497093201fc059802f02420004326862701d6231c41a931f029a003c0a881b3096213743dc816081ab0004023817b0c4e016c750822d1d42055c02d8175013e05cc256805b000200d4313864d001a3a8404f824724ae01fc89080d501ce231c98f88ea82ff02845934157806a0004313805b0c9a0034023845502ea091c04f82e505b203340be817f24ae091c0008ac905660ae410283b325523f240ab417f80b600043138175013e03340be8ea1024201fc0f880d7051212b489084dd029e18a41d9919101c905f6000804702f7104402541758932012a0b9c70b249e02120a6c14d016105c6395843a806300c4234807c82df135c28c416d8376017a0b5c1cd0175014e2d6805282cf3d3c1c3837f1615058e07882e30109057e1fa83b282b313d40ff407d80fa06fc0ac8b1c82bb11cc2d686e50d0612cc08d923682b70024204804a82b3056456882e102b505660ad8159166a012c04582d515cd056e0ad8a0c82b3012c004807d0b5a10240ac415b837a01f20acc6e9037a3d9a0abc5e5007105562f58fe2803b164c239801c82834c8402541198b36012a030cb8d009500b602581cd085606c40a0859b028615840308119017e3e1c9ff802c82331f2c08c914a828b10d42f94143835e017a0a0c1af024904fe1c581ca827b1aac209907882730ce417e8394826710dc217855c825f06f4042412d8e960f24627412b88fe012a094c0bf05ae0342033c06705d20b7c03b4125801e017a08ed275063104062c9906c81fb0ebc000833280f71cbc03d40fb823a0dd407e80fb009602fc0408383014a0a5c0d7919b17ee28fc07880f5019e056c9e482e3059223cc04280d10412040404341238592034208ec0bf00be0e0c084c00f014902d605a81090ae5040617e86d5040a3c740e385ab06c20b0408093d080cf01ac03782e300cd002e3b587cb00163a32066c28311da1bd437e8f4280e301c4066400380060c0208cc00318f1045e0018c968227000c45e411180064b42085c0032715041e00182028207000c61040fd80064bb207dc00325c503d60018aa681e3) (q (ReplayFast.packedGroup 6 0x53400c40378006012c2c9800d249e008c09a8fab026e00fc02f80cd0b5a1ba409080370012124400c803d00761bd437e8f2f016638a201dc15700763afc78d88d71c3100f6326848d11d100ee3798f11013e387201bc003009611cc2d6859300760914025841f0ab90036001804b0b2600dc7558fab001a470201dc00900790036322800c806f038402540238006012c01b80450b5a11cc01f803b004a117c22b91cd0202185401180830006164c7238676808b1ba4022863b0009011601b804b007f01dc00140378dd200fc31d803708b6001201bc003007e16b40259225006e000c22f8457020218540118045051900de001804b007e16b401b9224807f000c02f804b0b261ba401f924f0c7e1b0409a80091aaa007426c86a30031017e0e08002807f012c001924f08ae04d47e5403d807a43a201dc10f017a024c056813a805b06f4001402980061f2409e40278b9e000a011c6150ccd008602580139f96000a005c1bf0007004c05f804b005203d400580850042017c011812905d201c403980032886010a011c00b010a03c40098022800b19b4002866480470b8c05f400b804205b40054013804205b2005c0bf0042017c0058087004602d4025400b87d61e9404087cb00161c3c38886b70d0e03ec1dc83c907e22fe442c85630155002e00583eb0f4a02041dc80210f96000c1e4805f01f60fc442b88591eae24047ad801323be45e407786b70e1a1a1c30a86c7204e1e8409d87290b1e065407080df0bae045a009c02901e9002e1f587a50006008402f87cb08fa034416782c9009601cc07880f9004d000e0058013005a000a009c02d0016004a016c02d00c2021417480be805b01cc005c7cb0096002c010805f01c616445c692bf010a00b41b383b1099100b6014802100be04440c68e830dea1bf47458e87051a139412b91cc801702fc025803b02c6008402f80f30015000e010805f090a000a005c02902220634005402b8e72048a014c1430043008407a802d024200aa010c1c500a6012c0108007171a034416580f0804303240108053009611cc28d8107031e042409080c7257e0204067802902a600fc047402980a602140608121068200a2028d24b031211cc7e587cd10123d840ae8e4102a21dda016c02d00a500ae05f81c300be012c170802b01e1011e30d8096804702040dd802301f602fc06784ef01e90116051870300a23e140718cf5082a007409d84dd03ad00de04480051fa500ae02f81b100462e34089401380ce0212002c615002602bc00280470cbe3b7c08580fa8027186405440058c2a1864054865f010a001402f802b000a017c30a865f0a22004a015c2e501e1001606280470cbe001405786190c2a185c33085710056049c071804a805700ac042810301024eec34a807500f60374789402b9dae3c943c18f0e8027030404240058cbe1f4430d80af000a197c04280c3008e186430a8617043e004c01b8251008a3c04761806b0dde207c795885f0f5e3cb401588031d010116009861b015e001432f8085008e185c3308561008a0cec20b809b0d2605ac2af40458c32185432f850320da040c0ca8126806f030c30d80af000a011c30c86170cc2087c01b8edb1d9a200c73e80b91cde096c1ee85b7001223a42b0852d0a0614ac3de40378c3602bc00980c3000a197c0428661008e185c2f3821f008a387c4018e8100c60d1401b88e90a5a0b6434180d0808b186c0578005062e004c061865f010a16dc3308009008e186430a856101021a4c03482a5017607fc6f040138c3602bc00280470c32185430b86610bfa087c76b8efd1e4a011400988271faa1584270812b00c901ae02291f101d2004c1408f2480d3197c0964065808a103a01bc03709fe1d02023c0cb0c3602bc12c861900d6001412786150c2e19842f585fd043e03ac05b80471c36385c3a084e3104e3f5406a404781d601f475e8f0f0e82207c42f80651e2212c472d80690f260cf431b8f1520a2011a075cefd1c1e3aec3a0881f104e217c85480651dfe12c43068e568197032c02540d58256103a065c6190c2a41dc30a86190cc204042b040c58c321854836804a817313ac27340b79c3e01f478940af815e197c04640af8c3218540578ddd009502be025866101aa017c30c8615020102a6080804a812f04e41cb407f812e383476f807f22363bba052c0a9014a032c05b8e0681533b3470180ed1da90296700807f1d9d025e7068ed101963b7a03bc10f249d01ae0028a47008a383a02ec11f0d91011e0238f091e2e032c7134047808e3c0c0598e14808f011c03e8e2080af165c02540038006017403b82c700d5008e1f4804b27fe008c04680b90f661b4c05f80d1021a0b5402f402380961ba4011805300ae00840a1405780964ffc0118053036e0392011c795005a164c00e80230a6a3a92011c795034a008a029c1bb00a6012c5c681bf00be023409280a5012e06c407a8267011e014c02b804a80a706ec0df80f1012e012c06280530172021c040874b077e06c407a8b6f120a241c7ad87e5015e03440548731029d02a63ce868724ea05e40549186815f06fc02980b9010e025c02f81b1015e03d2029c1bf00a5032606480f0818b06fc04b80f1036203d406780c500a7014c07840c985ca0232062c0b9010e02041df80c880af015c060c2d901a1) (ReplayFast.packedGroup 5 0x1b5c326842d086a10e405380090062005c254805302e600e40158394802f01342f3803100b242f47cb856d002e03fc28b928d0c15017e0a0802180c2008201ac6cf0be200ec01a870d0cb2471c0a2800c8043002c016883a803f0804053842f2742008200dc01f0036107c2ee405d80aa187202bc79709ba0072029ccc3031601a4a29405195d639d4579403f81261572007c00f006100ae1ef8088802f005c0184025a46e00948b8401980a2017c01f801900ee00ac95c804b004611cc315405180e2012a01bcff3006d011e2f98050808b01ac025403580761c3a015c15500ee4a9200cc045102100460478016801b11cc026809c80031574000806500a50006006839702ca0004031863f1d3e428c023400d80c60004013800d014e18fc335809b02ca1b32000c0270002018c00680a700ca015c04388e9002202940b382fd00320eac83284f7016237d40988a0080330bf44748a2926f1004601e802b00c600340538001010e019402b8165002200643248d3b2102021403640198022018c0068001004e019400c80a711d2021c0048831251a0e5401a883b07be21fc04c84d7003a2e8a01ac165251a0bf402b8e2b01a6017439c8161241e15fc25484790bc210e43028353076642bc098803480bb015c036816f00f2143c831401180c600340538001010e0594946802b072a0bf403288e90032015c0a58645094e00441b983ab0a02160404b91e102b2012a008c15506aa0044840862b04e2175a015c39500c600340538001010e0064013806503220f8c74892d5053a1b64015928d02ca025c02e81eb21710006013806500a600340318001072e0664053807e8003012c28384f500020e5407e801c80bb00fc02e40018096141c27a850505fa0ce4000801c8137066403f400d8096027c025800d00ae3eaa006c04b013e018c09a802700ca006402580a301360032051c66d01b202d485e828d0101027e88d800d004e006404dc4f30e1d024e293801c811f4b6400e8055084e17ac2f3882b09bd02261cb887f0729021e0cc83970149021603c817080a317842fc80da800b18fc002400f84c6003c132400380a2000a040c101000501f609e800280f70574001401d803a000a03bc7b5000501d613a800280df01bc00140738af2000a038c233000501ae926800280d3415c0014067910a000a032c5510005018e2ab800280bf1554001404d8b5a000a022c7bf000500fe2d78002807b06cc001403b8f8a000a01bc5d10005008e2c98002801b003404640198b92000a006c0030096008c006924f007e017c3748037085a164c09a8eab020a01e47d58415005e03342d6804d0922))) (q (ReplayFast.packedGroup 4 0x1a2c00680190ad2010a010c02d0072012c50c82e100422b7201cc02d0072007c01b868b0076003400c804314164e0c484881b24fa019a01cc0390067012c026800d000e05e4a0084730d4a1a7c21685e100ae00cc2874039803e00ec572401f8096000407b800d000e1c3c00f808300ae0134006804508aa01cc09980e7002500de215800c806b008c3f6401b882a006a012c533004900be03180908057008c0c440218806000200fd05500010036016800d001600f400f8043004227fc5088a0b14320f547b883b91cea0dd42c588f3112a508450240218096002c01e8021153a0b8416a8a9501162a5a010c00d0016007c0218021102e00bc7ad802a805f01340ad402b80562ca456793c9164100ae1708add24262b52010c04d0096002c8ef80ef171a5004020401f805a012c037800d809a00b402584f3217a01e423981190012073400e84ed001a135c073928d093a44dc20f820100021aa402d401781ce4a32003c6630003008402680170096500423981150236001c000803308aa10b4017808100ae17ca00bc017009a0084015801f0062012ca008473022a046c003843b082a104c0178057008d007e016801e80570114382911b0102012a00bc02d009a008402f8017006e01d401a40178c7e1924016803b00be179c2f8804d0042) (q (ReplayFast.packedGroup 3 0x43e4400580020232001c0070006013c1128012800700b40008023000a00c47c990e90056006c29a802509b210d41e086a30005001e01680010f2a020496c80550056004403d84db086e017406b8048800300b4000800d003200dc345803900420ee40258043118206b408e8375000e02540078a11140e00bc00b400f805a00e400680190086007c01b868b002a24147ad802107722304025803b00020b5400780330082014457086a9027e0654974400f805a00e401b868b00420ee4006801900860b54170811d0b4a1d5c0258001159a2b8c29486a924cd001e00f8027001a001c0078000804300b40108039006e) (ReplayFast.packedGroup 2 0x16001400480110096002c0068007003a00043c292bf0006052401a800e801b01f4005801080130024005804b001a0042001c7950856073401f8002800f1e540034001800200a2008c02d00020282007c02d01c900360268408800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38065 : (runProg 6 (evenMask 217) (s38065,get4 s38065 0) p38065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h94 h99 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R (R Z4735 u12 12) u76 76),Z960,Z960⟩,⟨Z1712,Z5411,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6829,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z141,Z3691,Z141,Z141⟩,⟨(R u24 Z1108 24),Z4872,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1930,Z5654,Z1930,Z1930⟩,⟨(R u113 Z2720 113),(R Z7374 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z3880,Z328,Z328⟩,⟨(R u93 Z1287 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,Z6076,Z2174,Z2174⟩,⟨Z2868,(R Z7745 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z555,Z4231,Z555,Z555⟩,⟨Z1424,Z5215,Z1424,Z1424⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6505,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z990 24),Z4770,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1759 u97 97),Z5476,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2555 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3758,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1153 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1974 u104 104),(R Z5741 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2764,(R Z7541 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z353,Z4009,Z353,Z353⟩,⟨Z1335,(R (R Z5005 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2205,Z6156,Z2205,Z2205⟩,⟨(R u113 Z2933 113),(R (R Z7807 u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4331,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5275 u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),(R Z6604 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1007 24),(R Z4797 u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨(R u113 Z2605 113),Z7016,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z3795,Z263,Z263⟩,⟨(R Z1197 u88 88),(R (R Z4947 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,(R Z5800 u126 126),Z2048,Z2048⟩,⟨Z2809,(R Z7608 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4065 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1368,(R (R Z5025 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u60 Z2245 60),Z6268,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2996 u124 124),(R Z7832 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z823 80),Z4423,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1553,Z5327,Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u64 64),Z6668,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,Z4826,Z1039,Z1039⟩,⟨Z1858,(R Z5582 u126 126),Z1858,Z1858⟩,⟨Z2670,(R (R Z7151 u64 64) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z288 78),Z3835,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u24 Z1215 24),(R (R Z4966 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2136,Z5988,Z2136,Z2136⟩,⟨Z2831,Z7712,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4099 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1402,(R (R Z5053 u12 12) u76 76),Z1402,Z1402⟩,⟨(R (R Z2294 u76 76) u124 124),Z6388,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3043⟩,⟨⟨Z921,(R Z4546 u126 126),Z921,Z921⟩,⟨(R u93 Z1591 93),Z5357,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2501 49),Z6724,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3329⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R (R Z4739 u12 12) u76 76),Z969,Z969⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6834,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z164,Z3708,Z164,Z164⟩,⟨Z1127,Z4885,Z1127,Z1127⟩,⟨Z1943,Z5668,Z1943,Z1943⟩,⟨Z2736,Z7390,Z2736,Z2736⟩⟩,⟨⟨(R u103 Z333 103),Z3885,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1304,(R (R Z4990 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2178,Z6092,Z2178,Z2178⟩,⟨(R Z2888 u88 88),(R Z7753 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z559 u76 76),Z4258,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1440,Z5224,Z1440,Z1440⟩,⟨(R u45 Z2332 45),Z6520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z995 24),Z4775,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1763 u97 97),(R Z5497 u126 126),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2574,Z6870,Z2574,Z2574⟩⟩,⟨⟨(R Z193 u76 76),Z3762,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1157 24),(R (R Z4933 u12 12) u76 76),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5752 u126 126),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2776,(R (R Z7545 u64 64) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z360,Z4027,Z360,Z360⟩,⟨Z1343,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1343,Z1343⟩,⟨Z2218,Z6180,Z2218,Z2218⟩,⟨Z2946,(R (R Z7811 u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z758 80),Z4354,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1490 93),Z5302,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),(R Z6620 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z4802,Z1018,Z1018⟩,⟨Z1834,Z5544,Z1834,Z1834⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7029,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3803,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u24 Z1203 24),(R (R Z4952 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2054 u39 39),(R Z5809 u126 126),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2813 u39 39),(R Z7617 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4071 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,(R (R Z5037 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2253,Z6284,Z2253,Z2253⟩,⟨(R u60 Z3000 60),(R Z7842 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4443,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z5331,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2468 80),Z6681,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4839,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),Z5599,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2677,Z7160,Z2677,Z2677⟩⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨(R u24 Z1219 24),(R (R Z4970 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2154,Z6008,Z2154,Z2154⟩,⟨Z2840,(R Z7717 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4106 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1407,Z5195,Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6408,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3047 u124 124)⟩,⟨⟨Z926,Z4607,Z926,Z926⟩,⟨(R u93 Z1595 93),Z5373,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),(R Z6747 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R (R Z4744 u12 12) u76 76),Z980,Z980⟩,⟨Z1749,Z5433,Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6841,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z173,Z3719,Z173,Z173⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4903 u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1956,Z5708,Z1956,Z1956⟩,⟨Z2745,Z7494,Z2745,Z2745⟩⟩,⟨⟨Z340,Z3983,Z340,Z340⟩,⟨Z1316,(R (R Z4995 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2182,Z6116,Z2182,Z2182⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7799 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z563 u76 76),Z4278,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5248,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2356 109),(R Z6540 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨Z999,Z4783,Z999,Z999⟩,⟨(R u99 Z1799 99),Z5510,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2579 49),(R Z6893 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1186,(R (R Z4938 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5760,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R Z2784 u126 126),(R Z7566 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4042 u126 126),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1353,(R (R Z5015 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2225,Z6216,Z2225,Z2225⟩,⟨(R u60 Z2959 60),Z7820,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4371,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1497 93),Z5314,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6636,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3243⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z4812,Z1025,Z1025⟩,⟨Z1838,Z5552,Z1838,Z1838⟩,⟨(R u60 Z2645 60),(R Z7106 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z277,Z3816,Z277,Z277⟩,⟨(R u24 Z1207 24),(R (R Z4956 u12 12) u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2107,(R Z5848 u126 126),Z2107,Z2107⟩,⟨Z2820,(R Z7696 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4079 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1391,(R (R Z5042 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2269,Z6360,Z2269,Z2269⟩,Z3011⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4478,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5338 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u104 104),Z6692,(R Z2482 u104 104),(R Z2482 u104 104)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4855,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),Z5607,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2681,(R (R Z7271 u64 64) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨(R u24 Z1224 24),(R (R Z4975 u12 12) u76 76),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2159,Z6024,Z2159,Z2159⟩,⟨Z2846,Z7725,Z2846,Z2846⟩⟩,⟨⟨Z531,(R (R Z4118 u12 12) u76 76),Z531,Z531⟩,⟨Z1411,Z5202,Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z6428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3051⟩,⟨⟨Z934,(R Z4667 u126 126),Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),Z5385,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R (R (R Z4749 u12 12) u76 76) u126 126),Z985,Z985⟩,⟨Z1753,Z5466,Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z6857 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z3737,Z180,Z180⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4924 u12 12) u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1969,(R Z5723 u126 126),Z1969,Z1969⟩,⟨Z2754,Z7520,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z344 103),Z3999,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1323,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1323,Z1323⟩,⟨Z2187,(R Z6140 u104 104),Z2187,Z2187⟩,⟨Z2916,(R Z7803 u104 104),Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4318,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1468 29),Z5259,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6556,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,Z4789,Z1003,Z1003⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5523,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2600 u35 35),Z6987,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨(R u65 Z233 65),Z3780,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R (R Z4942 u12 12) u76 76),Z1192,Z1192⟩,⟨Z2044,(R Z5784 u126 126),Z2044,Z2044⟩,⟨Z2789,Z7586,Z2789,Z2789⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4058 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1358 u94 94),(R (R Z5020 u12 12) u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u99 Z2235 99),Z6240,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2992,Z7825,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z813 80),Z4399,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1504 29),Z5320,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6652 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1035,Z4820,Z1035,Z1035⟩,⟨(R u99 Z1848 99),(R Z5570 u126 126),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2660,(R Z7136 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z284 78),Z3823,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u24 Z1211 24),(R (R Z4961 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2827 103),(R Z7708 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4086 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1395,(R (R Z5047 u12 12) u76 76),Z1395,Z1395⟩,⟨(R Z2289 u124 124),(R Z6372 u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3037⟩,⟨⟨Z904,Z4514,Z904,Z904⟩,⟨(R u93 Z1581 93),Z5345,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),(R Z6708 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3675,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1091,Z4861,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5633,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),(R Z7312 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3876,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6052,Z2170,Z2170⟩,⟨(R u24 Z2853 24),(R Z7741 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z538,Z4207,Z538,Z538⟩,⟨(R u60 Z1417 60),Z5208,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u60 Z3060 60)⟩,⟨⟨Z953,(R Z4702 u126 126),Z953,Z953⟩,⟨(R (R Z1654 u88 88) u94 94),Z5398,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2519 113),Z6811,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z962,(R (R Z4736 u12 12) u76 76),Z962,Z962⟩,⟨Z1723,(R Z5417 u126 126),Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R Z6831 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z160,Z3696,Z160,Z160⟩,⟨(R u24 Z1111 24),(R Z4874 u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1936,Z5656,Z1936,Z1936⟩,⟨(R u113 Z2726 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,⟨(R u93 Z1292 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z6080,Z2175,Z2175⟩,⟨Z2871,(R (R Z7747 u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z556,Z4234,Z556,Z556⟩,⟨(R u60 Z1426 60),Z5216,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z6508,Z2329,Z2329⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z4771,Z992,Z992⟩,⟨(R Z1760 u97 97),Z5477,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2556 113),Z6863,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,Z3759,Z190,Z190⟩,⟨(R u24 Z1154 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨Z2770,(R Z7542 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z354,Z4014,Z354,Z354⟩,⟨Z1337,(R (R Z5006 u12 12) u76 76),Z1337,Z1337⟩,⟨(R Z2210 u35 35),Z6160,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u113 Z2934 113),(R Z7808 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4334,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1476 29),Z5276,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),(R Z6608 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1008 24),Z4798,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1831,(R Z5540 u126 126),Z1831,Z1831⟩,⟨(R u113 Z2612 113),Z7019,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3797,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1198 u88 88),(R (R Z4948 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2049,Z5802,Z2049,Z2049⟩,⟨(R Z2810 u39 39),(R Z7609 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4066 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1369,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1369,Z1369⟩,⟨Z2247,Z6272,Z2247,Z2247⟩,⟨(R Z2997 u126 126),Z7833,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4434,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1554 29),Z5328,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6672 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1040 u88 88),Z4831,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1859,(R Z5586 u126 126),Z1859,Z1859⟩,⟨Z2673,Z7152,Z2673,Z2673⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R u24 Z1216 24),(R (R Z4967 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2150,Z5992,Z2150,Z2150⟩,⟨(R u103 Z2832 103),Z7714,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4102 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1403,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1403,Z1403⟩,⟨(R u45 Z2297 45),Z6392,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3044⟩,⟨⟨Z922,Z4554,Z922,Z922⟩,⟨(R u93 Z1592 93),(R Z5361 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),(R Z6730 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z4740 u12 12) u76 76),Z970,Z970⟩,⟨Z1735,Z5427,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6837,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3710,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1128,(R Z4887 u126 126),Z1128,Z1128⟩,⟨Z1945,(R Z5670 u126 126),Z1945,Z1945⟩,⟨Z2742,(R Z7394 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1307,(R (R Z4991 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2179,Z6096,Z2179,Z2179⟩,⟨(R (R Z2889 u88 88) u104 104),Z7761,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z560 u76 76),Z4262,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1441,Z5229,Z1441,Z1441⟩,⟨(R u45 Z2334 45),Z6524,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z996 24),Z4777,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5498,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2575,(R Z6873 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨(R u24 Z1158 24),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2019 103),Z5754,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2779,Z7552,Z2779,Z2779⟩⟩,⟨⟨(R u24 Z363 24),Z4030,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1347,(R (R Z5011 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u99 Z2220 99),Z6184,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u60 Z2949 60),(R Z7812 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4362 u126 126),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1492 93),Z5306,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R Z6624 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,Z4803,Z1019,Z1019⟩,⟨Z1835,Z5547,Z1835,Z1835⟩,⟨(R u113 Z2616 113),(R Z7087 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3810,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u24 Z1204 24),(R (R Z4953 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2055 u39 39),Z5810,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2816 103),Z7625,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4074 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5038 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u60 Z2254 60),Z6288,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3005 60),Z7844,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4447,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z5333,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2473,Z6683,Z2473,Z2473⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1065,Z4840,Z1065,Z1065⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨(R Z2678 u124 124),Z7165,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z293 78),Z3863,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u24 Z1220 24),(R (R Z4972 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2156,Z6012,Z2156,Z2156⟩,⟨Z2841,Z7720,Z2841,Z2841⟩⟩,⟨⟨Z512,(R (R Z4107 u12 12) u76 76),Z512,Z512⟩,⟨Z1408,Z5196,Z1408,Z1408⟩,⟨(R u45 Z2312 45),Z6412,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3048 u124 124)⟩,⟨⟨Z927,(R Z4614 u126 126),Z927,Z927⟩,⟨Z1606,Z5375,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6798 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z981,(R (R Z4745 u12 12) u76 76),Z981,Z981⟩,⟨Z1750,Z5458,Z1750,Z1750⟩,⟨Z2548,Z6842,Z2548,Z2548⟩⟩,⟨⟨Z174,Z3722,Z174,Z174⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4921 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨Z2748,Z7498,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z341 103),Z3986,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1317,(R (R Z4996 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2183,Z6120,Z2183,Z2183⟩,⟨(R u49 Z2895 49),(R Z7800 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4297,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5249,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2357 109),Z6544,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1000 24),Z4784,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u99 Z1800 99),Z5512,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2586 49),(R Z6900 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R (R Z4939 u12 12) u76 76),Z1187,Z1187⟩,⟨(R (R u103 Z2027 103) u104 104),Z5770,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2785 u126 126),(R Z7580 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z380,(R Z4043 u126 126),Z380,Z380⟩,⟨(R Z1354 u94 94),(R (R Z5016 u12 12) u76 76),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u99 Z2229 99),Z6220,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u60 Z2962 60),Z7821,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4374,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z5316,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u109 Z2420 109),Z6640,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,Z4813,Z1029,Z1029⟩,⟨(R Z1839 u35 35),Z5555,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u60 Z2646 60),(R Z7120 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u78 Z281 78),Z3818,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u24 Z1208 24),(R (R Z4957 u12 12) u76 76),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2110 109),Z5856,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2821 103),(R Z7705 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z459,(R (R Z4082 u12 12) u76 76),Z459,Z459⟩,⟨Z1392,(R (R Z5043 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2270,Z6364,Z2270,Z2270⟩,Z3016⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5339,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6696,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3668,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1082 93),(R Z4857 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5608,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),(R Z7277 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z3873,Z308,Z308⟩,⟨(R u24 Z1226 24),(R (R (R Z4977 u12 12) u76 76) u126 126),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2162,(R Z6028 u64 64),Z2162,Z2162⟩,⟨(R u24 Z2847 24),Z7730,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4119 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1412,Z5203,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z936,Z4675,Z936,Z936⟩,⟨(R u80 Z1638 80),Z5386,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),(R Z6805 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R (R Z4750 u12 12) u76 76),Z986,Z986⟩,⟨Z1754,Z5469,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z6858 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z3739,Z183,Z183⟩,⟨Z1148,(R (R Z4925 u12 12) u76 76),Z1148,Z1148⟩,⟨(R Z1971 u104 104),Z5732,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2756,(R Z7523 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u103 Z345 103),Z4002,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1327,(R (R Z5001 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2189,Z6144,Z2189,Z2189⟩,⟨(R u113 Z2921 113),(R Z7804 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4322,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u29 Z1469 29),Z5261,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6560,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,Z4790,Z1004,Z1004⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5531,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2602 113),(R Z7009 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3787,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1193,(R (R Z4943 u12 12) u76 76),Z1193,Z1193⟩,⟨Z2045,Z5785,Z2045,Z2045⟩,⟨Z2792,(R Z7589 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4059 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1359 u94 94),(R (R Z5022 u12 12) u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2238,Z6252,Z2238,Z2238⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7829 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4402,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u29 Z1505 29),Z5322,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6656,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),Z4822,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u99 Z1852 99),Z5571,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2661,(R Z7145 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z285,Z3824,Z285,Z285⟩,⟨(R u24 Z1212 24),(R (R Z4962 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2122 109),Z5960,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,(R Z7709 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4087 u12 12) u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1396,(R (R (R Z5049 u12 12) u76 76) u126 126),Z1396,Z1396⟩,⟨(R (R Z2291 u76 76) u124 124),Z6376,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3038⟩,⟨⟨Z906,Z4518,Z906,Z906⟩,⟨(R u93 Z1582 93),Z5347,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),(R Z6712 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z4864,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5637,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),Z7321,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3877,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1278,(R (R Z4981 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2171,Z6060,Z2171,Z2171⟩,⟨(R u24 Z2856 24),(R Z7742 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z550,Z4211,Z550,Z550⟩,⟨Z1418,Z5210,Z1418,Z1418⟩,⟨(R u109 Z2322 109),(R Z6448 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u60 Z3061 60)⟩,⟨⟨Z957,(R Z4715 u126 126),Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5406 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6812,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,(R (R Z4737 u12 12) u76 76),Z967,Z967⟩,⟨Z1731,Z5420,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z6832,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3706,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,Z4875,Z1114,Z1114⟩,⟨Z1937,(R Z5661 u126 126),Z1937,Z1937⟩,⟨Z2731,(R Z7382 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z330 103),Z3882,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6084,Z2176,Z2176⟩,⟨Z2877,Z7748,Z2877,Z2877⟩⟩,⟨⟨Z557,Z4239,Z557,Z557⟩,⟨(R u60 Z1428 60),(R Z5220 u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z4772,Z993,Z993⟩,⟨(R Z1761 u97 97),Z5489,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2557 113),Z6865,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3760,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1155 24),(R (R Z4931 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1976 u104 104),Z5743,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2772,(R Z7543 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u24 Z356 24),Z4015,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1341,(R (R Z5007 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2212,Z6164,Z2212,Z2212⟩,⟨(R u113 Z2939 113),(R Z7809 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4347,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1483 29),Z5299,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R Z6612 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,Z4799,Z1009,Z1009⟩,⟨Z1832,Z5541,Z1832,Z1832⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7021 u64 64),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨(R Z1199 u88 88),(R (R (R Z4950 u12 12) u76 76) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,(R Z5805 u126 126),Z2050,Z2050⟩,⟨(R Z2811 u39 39),(R (R Z7611 u64 64) u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4067 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5028 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u60 Z2248 60),Z6276,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7835,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4435,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5329,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6676,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1041 u88 88),(R Z4836 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1860,Z5587,Z1860,Z1860⟩,⟨(R Z2675 u124 124),Z7155,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z290 78),Z3855,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u24 Z1217 24),(R (R Z4968 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2151,(R Z6000 u104 104),Z2151,Z2151⟩,⟨(R u103 Z2833 103),Z7715,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4103 u12 12) u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1404,Z5193,Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z6396,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3045⟩,⟨⟨Z923,Z4562,Z923,Z923⟩,⟨(R u93 Z1593 93),Z5363,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R Z6740 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3424,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z971,(R (R Z4741 u12 12) u76 76),Z971,Z971⟩,⟨Z1736,(R Z5429 u126 126),Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z6838 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3716,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1131,Z4890,Z1131,Z1131⟩,⟨Z1946,Z5693,Z1946,Z1946⟩,⟨Z2743,(R Z7397 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z3974 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1309,(R (R Z4992 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2180,(R Z6100 u64 64),Z2180,Z2180⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7797 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z561 u76 76),Z4266,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1444,(R Z5233 u126 126),Z1444,Z1444⟩,⟨(R u45 Z2335 45),Z6528,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z4778,Z997,Z997⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5499,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2576 49),Z6876,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R (R Z4936 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5757,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2781 u126 126),(R Z7556 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u24 Z365 24),Z4034,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1348,(R (R Z5012 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u99 Z2223 99),Z6192,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2953,(R Z7815 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R Z776 u77 77),Z4366,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1493 93),(R Z5308 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z4804,Z1023,Z1023⟩,⟨Z1836,(R Z5549 u126 126),Z1836,Z1836⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7096,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3811,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u24 Z1205 24),(R (R Z4954 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2056,(R Z5841 u126 126),Z2056,Z2056⟩,⟨Z2817,(R Z7689 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4075 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1383,Z1383⟩,⟨(R u60 Z2256 60),(R Z6292 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3006 60),Z7846,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5335,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2474 80),Z6684,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4847 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),Z5604,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2679 u124 124),(R Z7207 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨(R u24 Z1221 24),(R (R Z4973 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2157,Z6016,Z2157,Z2157⟩,⟨Z2843,Z7721,Z2843,Z2843⟩⟩,⟨⟨Z525,(R (R (R Z4114 u12 12) u76 76) u126 126),Z525,Z525⟩,⟨Z1409,Z5197,Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z6420 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z932,Z4618,Z932,Z932⟩,⟨(R u24 Z1611 24),Z5378,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2510 113),Z6799,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,(R (R Z4746 u12 12) u76 76),Z983,Z983⟩,⟨Z1751,Z5459,Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z177,Z3733,Z177,Z177⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4922 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1967,Z5713,Z1967,Z1967⟩,⟨Z2749,(R Z7514 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z342 103),Z3990,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1321,(R (R Z4997 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2184,Z6128,Z2184,Z2184⟩,⟨(R u49 Z2902 49),(R Z7801 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4310,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5253,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6548,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1001 24),Z4787,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5521,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2588 49),Z6927,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,(R (R Z4940 u12 12) u76 76),Z1190,Z1190⟩,⟨Z2041,(R Z5772 u126 126),Z2041,Z2041⟩,⟨(R Z2786 u126 126),Z7581,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4054 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1355 u94 94),(R (R Z5017 u12 12) u76 76),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u99 Z2230 99),Z6224,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2965,(R Z7822 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z811 80),Z4382,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1501 29),Z5317,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6644,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,Z4814,Z1030,Z1030⟩,⟨(R u99 Z1846 99),(R Z5557 u126 126),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u60 Z2648 60),Z7121,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u78 Z282 78),Z3820,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u24 Z1209 24),(R (R Z4959 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2115 109),(R Z5858 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2822,(R Z7706 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4083 u12 12) u76 76),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1393,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1393,Z1393⟩,⟨Z2273,(R Z6369 u104 104),Z2273,Z2273⟩,Z3018⟩,⟨⟨Z883,Z4499,Z883,Z883⟩,⟨(R u29 Z1569 29),Z5340,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),(R Z6700 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4858,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5610,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2693 49),Z7285,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z314,Z3874,Z314,Z314⟩,⟨(R u24 Z1227 24),(R (R Z4978 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨(R u24 Z2850 24),(R Z7731 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z536 u12 12),Z4203,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1413,(R Z5206 u126 126),Z1413,Z1413⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z941,Z4679,Z941,Z941⟩,⟨(R u80 Z1642 80),(R Z5388 u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2515 113),Z6807,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,Z4768,Z988,Z988⟩,⟨Z1755,(R Z5471 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z6859 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z186,Z3741,Z186,Z186⟩,⟨(R u24 Z1149 24),(R (R Z4926 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1972 u104 104),(R Z5736 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2757,(R Z7539 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),Z4006,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1329,(R (R Z5002 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2193,Z6148,Z2193,Z2193⟩,⟨(R u113 Z2927 113),(R Z7805 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z4326,Z724,Z724⟩,⟨(R u29 Z1471 29),Z5262,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,Z6564,Z2382,Z2382⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z4792,Z1005,Z1005⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z7010 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3793,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1195 u88 88),(R (R Z4945 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,(R Z5788 u126 126),Z2046,Z2046⟩,⟨Z2796,(R Z7605 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z406,(R (R Z4062 u12 12) u76 76),Z406,Z406⟩,⟨Z1360,(R (R Z5023 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2242,Z6256,Z2242,Z2242⟩,⟨(R (R Z2994 u124 124) u126 126),Z7830,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4414 u126 126),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u29 Z1507 29),Z5323,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6660,Z2435,Z2435⟩,Z3263⟩⟩,⟨⟨⟨Z87,Z3618,Z87,Z87⟩,⟨(R Z1037 u88 88),(R Z4824 u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u99 Z1853 99),(R Z5575 u126 126),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2666,(R Z7146 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z286,Z3825,Z286,Z286⟩,⟨(R u24 Z1213 24),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2128 109),Z5976,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),(R Z7710 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4094 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1400,(R (R Z5050 u12 12) u76 76),Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u124 124),Z6380,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3041⟩,⟨⟨Z907,Z4531,Z907,Z907⟩,⟨(R u93 Z1583 93),(R Z5350 u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),Z6713,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3689,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1106 24),Z4867,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z1917 109),(R Z5645 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),(R Z7345 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3878,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1281 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2172,Z6064,Z2172,Z2172⟩,⟨(R u24 Z2859 24),(R Z7743 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z551,Z4219,Z551,Z551⟩,⟨(R u60 Z1420 60),Z5211,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),Z6496,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u60 Z3062 60)⟩,⟨⟨Z958,(R Z4730 u126 126),Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5408,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6815,Z2522,Z2522⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,(R (R Z4738 u12 12) u76 76),Z968,Z968⟩,⟨Z1733,Z5421,Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6833,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3707,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1120,Z4883,Z1120,Z1120⟩,⟨Z1940,Z5662,Z1940,Z1940⟩,⟨Z2734,(R Z7387 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,⟨(R u93 Z1299 93),(R (R (R Z4989 u12 12) u76 76) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6088,Z2177,Z2177⟩,⟨(R Z2887 u104 104),Z7751,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z558,Z4254,Z558,Z558⟩,⟨(R u60 Z1431 60),Z5223,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2331 45),Z6516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z994 24),Z4773,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1762 u97 97),(R Z5492 u126 126),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2558 113),(R Z6868 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3761,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1156 24),(R (R Z4932 u12 12) u76 76),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5748 u126 126),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2773,(R Z7544 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u24 Z359 24),Z4023,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1342,(R (R Z5008 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u99 Z2217 99),(R Z6168 u64 64),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2942,(R Z7810 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z757 80),Z4350,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1489 93),(R Z5301 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R Z6616 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3229⟩⟩,⟨⟨⟨Z61,Z3555,Z61,Z61⟩,⟨Z1017,Z4801,Z1017,Z1017⟩,⟨Z1833,Z5542,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z7024,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3800,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u24 Z1202 24),(R (R Z4951 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2053 u39 39),Z5807,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2812 u39 39),Z7614,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4070 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R (R Z5036 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u60 Z2250 60),Z6280,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2999,Z7840,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4442,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5330,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6680,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,Z4838,Z1042,Z1042⟩,⟨Z1864,Z5591,Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R Z7157 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z291 78),Z3860,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u24 Z1218 24),(R (R Z4969 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2152,Z6004,Z2152,Z2152⟩,⟨Z2835,Z7716,Z2835,Z2835⟩⟩,⟨⟨Z505,(R (R Z4105 u12 12) u76 76),Z505,Z505⟩,⟨Z1406,Z5194,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z6400 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3046 u124 124)⟩,⟨⟨Z924,Z4602,Z924,Z924⟩,⟨(R u93 Z1594 93),Z5368,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6741,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3425,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z979,(R (R Z4742 u12 12) u76 76),Z979,Z979⟩,⟨Z1737,Z5430,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R Z6840 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3718,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1140,(R Z4892 u126 126),Z1140,Z1140⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨Z2744,(R Z7493 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z3975 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1311,(R (R Z4993 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2181,Z6108,Z2181,Z2181⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7798 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z562 u76 76),Z4274,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1450,Z5247,Z1450,Z1450⟩,⟨(R u45 Z2337 45),(R Z6532 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3501,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z998,(R Z4782 u126 126),Z998,Z998⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5501 u126 126),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2577 49),(R Z6883 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z4937 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5759 u126 126),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2782 u126 126),Z7559,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u24 Z369 24),Z4035,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1349,(R (R Z5014 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u99 Z2224 99),Z6212,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z2958 60),Z7819,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4370,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u93 Z1495 93),Z5313,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6632,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1024,Z4809,Z1024,Z1024⟩,⟨Z1837,Z5550,Z1837,Z1837⟩,⟨Z2628,(R Z7099 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z276,Z3813,Z276,Z276⟩,⟨(R u24 Z1206 24),(R (R Z4955 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2084 45),(R Z5845 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2819 103),Z7691,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4078 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5041 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u60 Z2259 60),Z6352,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3009 60),(R Z7848 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5336,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2480 80),(R Z6688 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4850,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1880 45),(R Z5606 u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2680 u124 124),(R Z7240 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R u24 Z1222 24),(R (R Z4974 u12 12) u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2158,Z6020,Z2158,Z2158⟩,⟨(R u24 Z2844 24),(R Z7722 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z530,(R (R (R Z4115 u12 12) u76 76) u126 126),Z530,Z530⟩,⟨Z1410,Z5199,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6424,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z933,Z4659,Z933,Z933⟩,⟨(R u24 Z1617 24),(R Z5380 u126 126),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2511 113),Z6801,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3462,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,(R (R Z4747 u12 12) u76 76),Z984,Z984⟩,⟨Z1752,Z5464,Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R Z6856 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z3735,Z179,Z179⟩,⟨(R Z1146 u94 94),(R (R Z4923 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1968,Z5720,Z1968,Z1968⟩,⟨Z2750,Z7517,Z2750,Z2750⟩⟩,⟨⟨Z343,Z3994,Z343,Z343⟩,⟨Z1322,(R (R Z4998 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2185,Z6132,Z2185,Z2185⟩,⟨(R u49 Z2907 49),(R (R Z7802 u64 64) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4314,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5258,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2360 109),Z6552,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1002 24),Z4788,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5522,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2590 49),(R Z6951 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,(R (R Z4941 u12 12) u76 76),Z1191,Z1191⟩,⟨Z2043,(R Z5777 u126 126),Z2043,Z2043⟩,⟨Z2787,Z7582,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4055 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1356 u94 94),(R (R (R Z5019 u12 12) u76 76) u126 126),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u99 Z2232 99),(R Z6232 u64 64),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2982,Z7824,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z812 80),Z4386,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1502 29),Z5318,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6648,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,Z4815,Z1031,Z1031⟩,⟨(R u99 Z1847 99),Z5568,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2651,(R Z7129 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z283,Z3821,Z283,Z283⟩,⟨(R u24 Z1210 24),(R (R Z4960 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2116 109),(R Z5864 u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2823 103),(R Z7707 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4085 u12 12) u76 76),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1394,(R (R Z5046 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2279,(R Z6371 u104 104),Z2279,Z2279⟩,Z3025⟩,⟨⟨Z903,Z4510,Z903,Z903⟩,⟨(R u93 Z1580 93),Z5342,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6704,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),Z4859,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2705,(R Z7291 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z317,Z3875,Z317,Z317⟩,⟨Z1254,(R (R Z4979 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2165,Z6048,Z2165,Z2165⟩,⟨Z2852,(R Z7732 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z537 u12 12),Z4206,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1414,Z5207,Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z943,Z4691,Z943,Z943⟩,⟨(R u80 Z1651 80),Z5389,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2517 113),(R Z6810 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z4769,Z989,Z989⟩,⟨Z1756,Z5472,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z6860 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3756,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1151 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1973 u104 104),Z5739,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2763,(R Z7540 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z347,Z4007,Z347,Z347⟩,⟨Z1330,(R (R Z5003 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2199,Z6152,Z2199,Z2199⟩,⟨(R u113 Z2928 113),(R Z7806 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4330,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1473 29),Z5267,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R Z6568 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1006 24),Z4795,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1829,Z5535,Z1829,Z1829⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z7015 u64 64) u104 104),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R Z1196 u88 88),(R (R Z4946 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,Z5798,Z2047,Z2047⟩,⟨(R Z2808 u39 39),(R Z7606 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4063 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,(R (R Z5024 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2243,(R Z6264 u104 104),Z2243,Z2243⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7831 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4418,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1509 29),Z5326,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),Z6664,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3298⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R Z1038 u88 88),Z4825,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z1854 99),Z5577,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2667,(R Z7148 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z287 78),Z3830,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u24 Z1214 24),(R (R Z4965 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2133 u97 97),Z5980,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u103 Z2830 103),(R (R Z7711 u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z495,(R (R Z4095 u12 12) u76 76),Z495,Z495⟩,⟨Z1401,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1401,Z1401⟩,⟨(R (R Z2293 u76 76) u124 124),Z6384,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3042⟩,⟨⟨Z920,Z4538,Z920,Z920⟩,⟨(R u93 Z1590 93),Z5353,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R Z6723 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3690,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1107 24),Z4869,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,(R Z5652 u126 126),Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z7370 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3879,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1286 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2173,(R Z6072 u104 104),Z2173,Z2173⟩,⟨Z2867,(R Z7744 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z554,Z4227,Z554,Z554⟩,⟨(R u60 Z1422 60),Z5213,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2325 109),(R Z6504 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u60 Z3066 60)⟩,⟨⟨Z959,(R (R Z4734 u12 12) u76 76),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5410 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6817 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38065 ok38065)
