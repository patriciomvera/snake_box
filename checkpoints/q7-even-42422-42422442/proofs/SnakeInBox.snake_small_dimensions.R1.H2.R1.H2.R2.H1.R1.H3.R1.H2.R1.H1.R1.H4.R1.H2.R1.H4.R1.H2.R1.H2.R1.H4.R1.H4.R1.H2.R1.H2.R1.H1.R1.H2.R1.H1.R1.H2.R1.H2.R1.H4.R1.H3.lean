import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s32941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8560181045397803286550) (lf 57349)) (node (lf 794653) (lf 131948912164931) (lf 794653) (lf 794653)) (node (lf 125907840344261) (lf 7527136372163099492404) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1130537660848177232) (lf 843877) (lf 843877))) (node (node (lf 4899020805) (lf 3440987) (lf 1153030367398641702) (lf 4899020805)) (node (lf 130303739125925) (lf 7527136356769936703512) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 9298167929425630068808) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 1153003977105915912) (lf 15638257865) (lf 15638257865))) (node (node (lf 82814444134824463330082835) (lf 954870333587488792) (lf 1153035867104346182) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 8265060165114212745244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718232147) (lf 1130517864806744072) (lf 7718232147) (lf 7718232147)) (node (lf 132507192074449) (lf 7674674273965792755724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026202252887867526) (lf 1135001672419401772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 1080950779504345118) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1130512369127571492) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 1153055654555844622) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335443) (lf 3522871) (lf 1153052356557783062) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 1135030259721961539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 116560312827956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1108015258624950299) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3309929) (lf 7674737348549831868472) (lf 13624500363)) (node (lf 11745452175) (lf 10201186328) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132676) (lf 138552156323916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478765) (lf 9002839845076273135624) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190675) (lf 900827138327379996) (lf 9003074071839315427408) (lf 99516071190675)) (node (lf 135802102669463) (lf 6420241643651337650206) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 1130504670935449612) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395719213236274) (lf 9076861010750892507148) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101715094462613) (lf 954862087988478004) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 1130531060959739942) (lf 2056415) (lf 2056415)) (node (lf 141304157569216) (lf 1153022669609173012) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 8707691955289546227748) (lf 11074084997)) (node (lf 1368229) (lf 8264843990133075312664) (lf 1368229) (lf 1368229)) (node (lf 13490512069) (lf 1080963973643878454) (lf 13490512069) (lf 13490512069)) (node (lf 15638241445) (lf 140753998405750) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3375481) (lf 9076870042139403075640) (lf 918828891447050372)) (node (lf 16174817453) (lf 8855148809891132719132) (lf 16174817453) (lf 16174817453)) (node (lf 44535523156041) (lf 131955623329876) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 9076689871766028861448) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 9076870070726705397868) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 8855220868584682405918) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248672326) (lf 1130517865209397262) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135041812513980596) (lf 6789140487533087719438) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1946329101) (lf 954868679756505152) (lf 1946329101) (lf 1946329101)) (node (lf 4362592287) (lf 9298167914032467279916) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 891820488761327684) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 8707908119275567382548) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 8781587017975575740452) (lf 4764852231)) (node (lf 3154485291) (lf 8855211858086892765208) (lf 3154485291) (lf 3154485291)) (node (lf 14027399305) (lf 8265096213702441074752) (lf 14027399305) (lf 14027399305)) (node (lf 16040927463) (lf 7674512142180183867400) (lf 16040927463) (lf 16040927463))) (node (node (lf 95668115988618) (lf 878287699444989976) (lf 1153035866970128452) (lf 95668115988618)) (node (lf 64325255864341) (lf 7527091322972686172188) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 1130481580922486792) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 1153052355618258952) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879251) (lf 1135014319085289502) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 9297978755151535980574) (lf 12416622745) (lf 12416622745)) (node (lf 15101255893) (lf 140747891441684) (lf 15101255893) (lf 15101255893)) (node (lf 1112522164304265398) (lf 1153029266276384782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459918) (lf 1135017070347386952) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 963865983540903982) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054863) (lf 1044943975603830854) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 9076536757075279380502) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 8560226081394077073430) (lf 1106053)) (node (lf 794689) (lf 1335374) (lf 794689) (lf 794689)) (node (lf 7822338331541218279556) (lf 9298023803242437673012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 140754334384208) (lf 1892581) (lf 1892581))) (node (node (lf 13490004103) (lf 3318163) (lf 9076734924254977064998) (lf 13490004103)) (node (lf 15906218125) (lf 8855301930079440338968) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082829) (lf 954875276826361932) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461640) (lf 8707601867903835865096) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 1134996726496591896) (lf 1153049061244076102) (lf 12013723795)) (node (lf 34638441930791) (lf 1008892084881047580) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1130533257969762312) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 8707754992490189996044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910037) (lf 819750794189783086) (lf 1677910037) (lf 1677910037)) (node (lf 1466523) (lf 8855392005370522796062) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 1130517866685792292) (lf 1007711) (lf 1007711)) (node (lf 141304224719069) (lf 8707538824106122330132) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3506491) (lf 6789149506826970382372) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1135039055815114819) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 9298239976024551850036) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 140753327317100) (lf 1876069) (lf 1876069))) (node (node (lf 3020136461) (lf 3162479) (lf 8560226100085774745656) (lf 3020136461)) (node (lf 12819226767) (lf 123155503644696) (lf 12819226767) (lf 12819226767)) (node (lf 8707854107422429315212) (lf 1080981565829988430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 7674728314962298044424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657349) (lf 107212853329948) (lf 9076870055333542608976) (lf 86321931657349)) (node (lf 135802505322663) (lf 7895981169550786134046) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916693) (lf 1062934733606715404) (lf 14295916693) (lf 14295916693)) (node (lf 16577880275) (lf 1153056753933271052) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876937) (lf 1135006073083625524) (lf 10268876937) (lf 10268876937)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1130538757541249062) (lf 1728667) (lf 1728667)) (node (lf 1157563658807279808) (lf 8707745989688981749780) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 8560172045895129923620) (lf 13221601413)) (node (lf 1908903) (lf 6420178589958019465240) (lf 1908903) (lf 1908903)) (node (lf 128107132035271) (lf 9298167919530025418806) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 9076428662987640897544) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3539321) (lf 1153056756886061112) (lf 1171471)) (node (lf 3691421747) (lf 7527046286976412385308) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 131955757547606) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368015970476) (lf 8781587002582412951560) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 30238650343447) (lf 864780749256523806) (lf 1153056760375722092) (lf 30238650343447)) (node (lf 4362543157) (lf 810734799580200990) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248573974) (lf 1130534357884059662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041811574325428) (lf 8560027918612425900046) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990878240020267148) (lf 1008913531800387648) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 8264952088618760306734) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1044942876092203076) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 1153049057888632852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 8707908128071660404772) (lf 9597689991)) (node (lf 11611234443) (lf 6715425574329711493144) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 9298167925027583557696) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 9002677715489687502856) (lf 16577847527) (lf 16577847527))) (node (node (lf 122893) (lf 774708756306296856) (lf 1153049061109858372) (lf 122893)) (node (lf 101716973740181) (lf 7379562406379015110684) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298487368) (lf 1130485978969063432) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1974385) (lf 8707529812508821061644) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 810742501865848876) (lf 100615582834823) (lf 100615582834823)) (node (lf 499755) (lf 7822284265248361283614) (lf 499755) (lf 499755)) (node (lf 15101255833) (lf 1130511268676403222) (lf 15101255833) (lf 15101255833)) (node (lf 7852597305) (lf 8707800029585975410702) (lf 7852597305) (lf 7852597305))) (node (node (lf 4362330141) (lf 112163272900684) (lf 4362330141) (lf 4362330141)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 1130534361642156102) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 7674674279463350894614) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 9076734915458884042774) (lf 1597573)) (node (lf 1351843) (lf 1135023665269669972) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1130537662458789992) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3490145) (lf 9076861025044543668262) (lf 900803497552822404)) (node (lf 1433647) (lf 8855337958876459368472) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 7896161338824648720460) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801122323) (lf 10201096216) (lf 9076897071433748742214) (lf 46732801122323)) (node (lf 65424633258023) (lf 9298113862040845713436) (lf 65424633258023) (lf 65424633258023)) (node (lf 46734814781461) (lf 1130537656016338952) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177937) (lf 8781587004781436207116) (lf 16175177937) (lf 16175177937))) (node (node (lf 3825410071) (lf 13087653934) (lf 3825410071) (lf 3825410071)) (node (lf 2056347) (lf 117658348077086) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 1130534359360454692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345000124) (lf 7674584206371291693076) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 16912769148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 7822284278442500816950) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 1130538762373087342) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3408241) (lf 9076734934150581715000) (lf 95118293049483)) (node (lf 1433773) (lf 6420178592157042720796) (lf 1433773) (lf 1433773)) (node (lf 61028331806735) (lf 15033172046) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 9002893888271801679880) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108257235077) (lf 1080953531236483100) (lf 1153056758496673872) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 94568603549726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416773) (lf 140754333827084) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 6124994650483552600078) (lf 8389566549) (lf 8389566549))) (node (node (lf 237595) (lf 12080144436) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 8265042159511796252716) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 1130517868027969592) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 8707754996888236507156) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 8560181053094384680996) (lf 7231862348606289805445)) (node (lf 1351817) (lf 7822131139562495524888) (lf 1351817) (lf 1351817)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 8707502788712033533960) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301854223) (lf 3391869) (lf 9002902928456405270596) (lf 5301854223)) (node (lf 12282388627) (lf 95667980976156) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 138553498501216) (lf 6510223439) (lf 6510223439)) (node (lf 62129856929839) (lf 8707908112678497615880) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47832447049751) (lf 918841536971112478) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 8855247890182446678046) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038151) (lf 1130494775867523092) (lf 14967038151) (lf 14967038151)) (node (lf 7986667575) (lf 6789149494732342476814) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8264961095818015064110) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1130534361507938372) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 1153056754470141972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 9076870031144286797860) (lf 10134610055)) (node (lf 24741897609229) (lf 8264952076524132401176) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 9298077857433082495048) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 6789077433839769534472) (lf 16577781927) (lf 16577781927))) (node (node (lf 663567) (lf 819744752580083736) (lf 9076897070334237114436) (lf 663567)) (node (lf 101716973625493) (lf 8265006121918684200988) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 1130494775062216712) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 6125057699778824273932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 900827139401121836) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 109961766567966) (lf 417835) (lf 417835)) (node (lf 14295834777) (lf 1130537656955863062) (lf 14295834777) (lf 14295834777)) (node (lf 1024123) (lf 1153035863346249742) (lf 1024123) (lf 1024123))) (node (node (lf 6509813785) (lf 1080976073842098252) (lf 6509813785) (lf 6509813785)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 140754334302278) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 7305793441184017317910) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1153049058022850582) (lf 1597575)) (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1080962874132250676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 1071986464089030764) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3309923) (lf 7674728341350577111096) (lf 11476770955)) (node (lf 11142328842320922066958) (lf 8855355973274968883224) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323533) (lf 8855446073854818779212) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 7305739390291907379208) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 8781695128555888640080) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 140754333794312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248952529) (lf 8707908114877520871436) (lf 17248952529) (lf 17248952529))) (node (node (lf 31337759285257) (lf 918833290969448500) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 131951999451166) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 1130504672680280102) (lf 2056413) (lf 2056413)) (node (lf 141304224686273) (lf 7305739396888977145876) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 7231952429390097743908) (lf 4630683653)) (node (lf 12282290311) (lf 7084252369413516525592) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 7896107283534492270646) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 1130538762775740532) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3506545) (lf 9076843020541638803512) (lf 112710479093893)) (node (lf 1974447) (lf 711654508266242076) (lf 1974447) (lf 1974447)) (node (lf 100948774286038799349235726) (lf 117661971955796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091597) (lf 8560181037701221892104) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136348821) (lf 1134992876326379548) (lf 1153052362060709992) (lf 117110136348821)) (node (lf 1515577) (lf 783713201815928862) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 882783600545136654) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 9002686725987477143566) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 918839888039215168) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 1080958476085739564) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 1130534360702631992) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 8781587009179482718228) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 9076689887159191650340) (lf 2617319431)) (node (lf 1908921) (lf 9297870665461944008728) (lf 1908921) (lf 1908921)) (node (lf 15638012101) (lf 112163071557696) (lf 15638012101) (lf 15638012101)) (node (lf 7449927719) (lf 5534689829625983565832) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3506557) (lf 8707800059272789360708) (lf 96217938911367)) (node (lf 31339638579237) (lf 8855247889082935050268) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 17181925403) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666995246) (lf 9003074032256896827400) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84023517546404981246148614) (lf 1008913529518686238) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 7379517371482252951582) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430036119) (lf 1130531059751780372) (lf 14430036119) (lf 14430036119)) (node (lf 135805928259766) (lf 8781478919489890746382) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 122606218043535) (lf 109964249645128) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575609) (lf 105564793733166) (lf 12953575609) (lf 12953575609)) (node (lf 16980353181) (lf 140750642962500) (lf 16980353181) (lf 16980353181)) (node (lf 3162391) (lf 7305649325995941199894) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 1153022670817132582) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 7822239225953552613400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947140) (lf 13422411848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161895) (lf 8707538817509052563464) (lf 7584161895) (lf 7584161895))) (node (node (lf 663561) (lf 918823944382414872) (lf 8707800060372300988486) (lf 663561)) (node (lf 6936804533563976614036) (lf 900805692616146972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131956429430984) (lf 1130511267736879112) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107241) (lf 7674584201973245181964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 1080958479508570156) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 9298077834343338311710) (lf 1548459) (lf 1548459)) (node (lf 117661972889752) (lf 140747555692566) (lf 117661972889752) (lf 117661972889752)) (node (lf 2056427) (lf 1153051256509267982) (lf 2056427) (lf 2056427))) (node (node (lf 237593) (lf 116561319460942) (lf 237593) (lf 237593)) (node (lf 97926681079912863791333380) (lf 7896026217641687826484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821469) (lf 1130533262801600592) (lf 17248821469) (lf 17248821469)) (node (lf 3326245) (lf 9002893895968383074326) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8707754997987748134934) (lf 155653)) (node (lf 6510092317) (lf 131954482479182) (lf 6510092317) (lf 6510092317)) (node (lf 112713432342661) (lf 864790089736650804) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 1130538760359821392) (lf 876645) (lf 876645))) (node (node (lf 4899151881) (lf 3473755) (lf 8707800042780114944038) (lf 4899151881)) (node (lf 11611185293) (lf 864774696573861912) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114897932) (lf 123158724870216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145189) (lf 7231862342004387381256) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 1008913529116033048) (lf 8707908146763358076998) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8855355975473992138780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 1044920334828765192) (lf 16309199059) (lf 16309199059)) (node (lf 16175194345) (lf 8560117989505461846028) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026205551489900678) (lf 11544059948) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 10603839518) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 936838887815544859) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 1153056754067488782) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597587) (lf 3277113) (lf 9076897045045469675542) (lf 1597587)) (node (lf 12148121765) (lf 15033720928) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575395639430) (lf 117659824472116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 1108015261108060268) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 8560181064089500958776) (lf 7453250302387237781643)) (node (lf 12819226791) (lf 116558433779736) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 1080980466318344270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 9076626821371245559816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108257235091) (lf 918820090991370268) (lf 9076861048134287851600) (lf 117108257235091)) (node (lf 100617327796375) (lf 6715389548831227346974) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509764628) (lf 936833944040112140) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896691) (lf 1153051256375050252) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893333) (lf 954870335466537012) (lf 10268893333) (lf 10268893333)) (node (lf 8389107757) (lf 8855247897879028072492) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 1062940781927301158) (lf 1826971) (lf 1826971)) (node (lf 141304157438144) (lf 7305793440084505690132) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 9076626836764408348708) (lf 13221568645)) (node (lf 11208532105) (lf 8855139800492854706200) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147973) (lf 12214452278) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 140754334695542) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828892453707914) (lf 3424633) (lf 1153052358839484472) (lf 918828892453707914)) (node (lf 1974465) (lf 9297870667660967264284) (lf 1974465) (lf 1974465)) (node (lf 53331750412365) (lf 138552693194836) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 1153030365385375752) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957683957892) (lf 774708756708950046) (lf 1153052362329145452) (lf 7822230220957683957892)) (node (lf 4362543159) (lf 9297942726354516951070) (lf 4362543159) (lf 4362543159)) (node (lf 12617996332616565440534) (lf 1130531059349127182) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135041812513849524) (lf 7231862345302922264590) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663780156267462668) (lf 954870336271843392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 123156845821996) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1130512371275055172) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 8781695095570539806740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 9002947946860493013028) (lf 2617434119)) (node (lf 7181017131) (lf 9297933715856727310360) (lf 7181017131) (lf 7181017131)) (node (lf 15638012041) (lf 9298113881832055013440) (lf 15638012041) (lf 15638012041)) (node (lf 16577798375) (lf 8559955857719852957704) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988614) (lf 734173610880778264) (lf 8707908145663846449220) (lf 95668115988614)) (node (lf 64324987297813) (lf 7896026204447548293148) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 698139315229851656) (lf 6510223433) (lf 6510223433)) (node (lf 131957436268718) (lf 1153055654153191432) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87421443301511) (lf 10940039198) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526425) (lf 100066161770526) (lf 12953526425) (lf 12953526425)) (node (lf 14430150857) (lf 140754333892628) (lf 14430150857) (lf 14430150857)) (node (lf 7986913385) (lf 7674737325460087685134) (lf 7986913385) (lf 7986913385))) (node (node (lf 8191210140077751713934) (lf 13422362691) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 1008901980485697582) (lf 1597507) (lf 1597507)) (node (lf 6376054815) (lf 1130531063107223622) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 1153011674626949142) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 8707800033984021921814) (lf 1138821)) (node (lf 10625756967207314882584) (lf 639043) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 8412634141899923931268) (lf 105565196386356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1062977065811017832) (lf 1925349) (lf 1925349))) (node (node (lf 10268778629) (lf 3375457) (lf 1153035864956862502) (lf 10268778629)) (node (lf 130304812884133) (lf 9298023787849274884120) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 1008918473160114252) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 1153011673687425032) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 1134990677303123992) (lf 9076861042636729712710) (lf 14161207443)) (node (lf 31339772698647) (lf 1080949679992717340) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 1071941932593037320) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 1153030365653811212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13745439023113) (lf 107214061289518) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 9298113863140357341214) (lf 2056371) (lf 2056371)) (node (lf 778267) (lf 1130531060825522212) (lf 778267) (lf 778267)) (node (lf 141304224653501) (lf 1153003977911222292) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7231871364596804927524) (lf 1409359877)) (node (lf 1368103) (lf 16107462768) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 131953475846196) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 140754334613612) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167620109) (lf 3244399) (lf 8707800052675719594040) (lf 5167620109)) (node (lf 16040452239) (lf 131951596797976) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898083468) (lf 14362001486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 8560172030501967134728) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339658901) (lf 954848888547205148) (lf 1153052360450097232) (lf 99516339658901)) (node (lf 135801968320663) (lf 8264916051025648255006) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 1130533258238197772) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 6051198666989325418510) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 1135006070465912884) (lf 12416393365) (lf 12416393365)) (node (lf 12953559197) (lf 100067101294636) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 140754334040102) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 1153029266679037972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 9076680879959936892964) (lf 11074183301)) (node (lf 15637880999) (lf 6641539518842936737816) (lf 15637880999) (lf 15637880999)) (node (lf 114912455614601) (lf 123157516910646) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 1152998479547695112) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497675) (lf 3187075) (lf 7674737355146901635140) (lf 2080497675)) (node (lf 12282405043) (lf 8855211860285916020764) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 138552827412566) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298226494919463764140) (lf 9002947931467330224136) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47830836387863) (lf 864777994370547742) (lf 1153055660998295662) (lf 47830836387863)) (node (lf 3825639449) (lf 7822230222052832739358) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 140747018821646) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 8781388847497343172622) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873428) (lf 1135012667535679552) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 98967723868206) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 1130531062973005892) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 9076861015148939018260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 1153049058962374692) (lf 10134560903)) (node (lf 11745452171) (lf 7084360455804573614104) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 123158187999296) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 9076464691784659927048) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435940877) (lf 878296495538143256) (lf 9076861041537218084932) (lf 5435940877)) (node (lf 99517816152213) (lf 7527136358968959959068) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 738675560167014408) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 8707538819708075819020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 864785697394393132) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 8265006123018195828766) (lf 499739) (lf 499739)) (node (lf 14430052505) (lf 1130512368188047382) (lf 14430052505) (lf 14430052505)) (node (lf 206716105818168) (lf 8781587005880947834894) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 6509813789) (lf 954875276826345539) (lf 6509813789) (lf 6509813789)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 1130537660177088582) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 8781478923887937257494) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 1153035863883120662) (lf 1138823)) (node (lf 1368227) (lf 1135023662652096579) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 8855355988668131672116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 1130538761970434152) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3514795) (lf 1153051258119880742) (lf 1138699)) (node (lf 61026049810471) (lf 109961363914776) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 9298113888429124780108) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 9002758780282980319240) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004497941) (lf 13087473688) (lf 1153055658313941062) (lf 29139004497941)) (node (lf 34638307581975) (lf 116558702215196) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327672045637) (lf 1107970729612066824) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419314385) (lf 9002947933666353479692) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 31337759301641) (lf 819754099167117364) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 9298167906335885885470) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 1130537657895387172) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 8560027921910960783380) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 8781397866791225835556) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 16912449603) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 8265006136212335362102) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 140754334629998) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3441009) (lf 1153035866164822072) (lf 112710479093899)) (node (lf 12953444525) (lf 6641539521041959993372) (lf 12953444525) (lf 12953444525)) (node (lf 61028197556295) (lf 1135039055815114830) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 9076680864566774104072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136316053) (lf 1080949679992627228) (lf 9076861061328427384936) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 6715398556030482104350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295802005) (lf 738668406630473742) (lf 14295802005) (lf 14295802005)) (node (lf 8389566517) (lf 6789077437138304417806) (lf 8389566517) (lf 8389566517))) (node (node (lf 253979) (lf 13087703092) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 109962706092076) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 1153030366190682132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3391821) (lf 8707755005684329529380) (lf 1105927)) (node (lf 1908901) (lf 7895918115857467949080) (lf 1908901) (lf 1908901)) (node (lf 14027399365) (lf 109964048269376) (lf 14027399365) (lf 14027399365)) (node (lf 7047274567) (lf 8781289765007005958152) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301985295) (lf 3416479) (lf 9076689904751377694788) (lf 5301985295)) (node (lf 16308953267) (lf 7084360458003596869660) (lf 16308953267) (lf 16308953267)) (node (lf 7583965263) (lf 138554572243056) (lf 7583965263) (lf 7583965263)) (node (lf 62129856897071) (lf 9003056017858387312648) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84022336846697872777953286) (lf 107212987547678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 9297969747952281223198) (lf 12416639157) (lf 12416639157)) (node (lf 16577716439) (lf 1130504671472320532) (lf 16577716439) (lf 16577716439)) (node (lf 13798700558169410289718) (lf 9076545759876487626766) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080563215) (lf 918844280247222339) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 100067235512366) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 1130537660042870852) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 6125057705276382412822) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 9076897052742051069988) (lf 11208351879)) (node (lf 59926403964965) (lf 98966247473176) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 112163608428616) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 7231799291609604079624) (lf 15503777959) (lf 15503777959))) (node (node (lf 106505) (lf 864780748853870616) (lf 1153055658179723332) (lf 106505)) (node (lf 134702591025301) (lf 8855301932278463594524) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 828747552714588168) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657386792662171728) (lf 6789140486433576091660) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 7896125284738862252062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101141145) (lf 1130538756467507222) (lf 15101141145) (lf 15101141145)) (node (lf 1007731) (lf 8707908115977032499214) (lf 1007731) (lf 1007731))) (node (node (lf 532511) (lf 1135019264605519939) (lf 532511) (lf 532511)) (node (lf 1728707) (lf 131953073193006) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 1044949473161969744) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 7674728322658879438870) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 9076861016248450646038) (lf 1204363)) (node (lf 10773132750418740527108) (lf 14228676692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575462789314) (lf 12080234548) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 1130534364192292972) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3342691) (lf 8560172056890246201400) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 112160387203096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 9298167931624653324364) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 7674674271766769500168) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83417800140907063963435012) (lf 864780749122306076) (lf 9003056057440805912656) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 9298239962830412316700) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544200348022960848916) (lf 698136016963354636) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818464107210014928) (lf 9076842996352382992396) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3825410057) (lf 918833285130903604) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 138549069316126) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1130511269750145062) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 7674674278363839266836) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 7305739405685070168100) (lf 4630814725)) (node (lf 15503515783) (lf 7379400274593406222360) (lf 15503515783) (lf 15503515783)) (node (lf 12101532530700077023300) (lf 8265042165009354391606) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906709733) (lf 140753864188020) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 3424627) (lf 1153049060304551992) (lf 112711552966797)) (node (lf 16174817455) (lf 7822131141761518780444) (lf 16174817455) (lf 16174817455)) (node (lf 100949364644900102929465358) (lf 9298167936022699835476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091565) (lf 8707754990291166740488) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6641530511650192507012) (lf 1135014318951071772) (lf 9076897090125446414440) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 7822203200455068467230) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1130511268139532302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 9076473702282449567758) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269907) (lf 918839882200670272) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1130537659237564472) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 9002947938064399990804) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 1153030367264423972) (lf 4764803079)) (node (lf 1908873) (lf 86871619387416) (lf 1908873) (lf 1908873)) (node (lf 13490495625) (lf 1008911876090347584) (lf 13490495625) (lf 13490495625)) (node (lf 7986798663) (lf 6789068426640514777096) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 3539325) (lf 8781587035567761784900) (lf 783713206178758790)) (node (lf 64324987412501) (lf 9297969746852769595420) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192781) (lf 698134917183275016) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 9076861008551869251592) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546408279848181766) (lf 1080971123556745246) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 819741998834958366) (lf 12416639129) (lf 12416639129)) (node (lf 16577650839) (lf 1062934734143586324) (lf 16577650839) (lf 16577650839)) (node (lf 135805928128694) (lf 9076626824669780443150) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 855771350710796430) (lf 954873077803057219) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559295) (lf 109962840309806) (lf 17248559295) (lf 17248559295)) (node (lf 1826911) (lf 140754334285892) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7674584207470803320854) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 7674728331454972461094) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 8264961083723387158552) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344237589254090412032012) (lf 8855392028460266979400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161893) (lf 8781325793804024987656) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023080049508360) (lf 918817891968114712) (lf 8781587036667273412678) (lf 1225023080049508360)) (node (lf 9002857885867424759972) (lf 8855337961075482624028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069898653896) (lf 891797947497889800) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363565) (lf 8560027917512914272268) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6715326495144419672198) (lf 1080958476085649452) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 112160789856286) (lf 1548443) (lf 1548443)) (node (lf 123159665246360) (lf 140754333909014) (lf 123159665246360) (lf 123159665246360)) (node (lf 2072701) (lf 9003083042754686468110) (lf 2072701) (lf 2072701))) (node (node (lf 4362313753) (lf 117653516173379) (lf 4362313753) (lf 4362313753)) (node (lf 97926681115941660810297348) (lf 8264961099116549947444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474257) (lf 1071971067906097179) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 9076680872263355498518) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 9076689879462610255894) (lf 155655)) (node (lf 532505) (lf 138546787237955) (lf 532505) (lf 532505)) (node (lf 117111747289221) (lf 7822284277342989189172) (lf 117111747289221) (lf 117111747289221)) (node (lf 827427) (lf 140751447654427) (lf 827427) (lf 827427))) (node (node (lf 9740205143286557491204) (lf 3490139) (lf 8781587019075087368230) (lf 9740205143286557491204)) (node (lf 15906218149) (lf 7822284261949826400280) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 131954818023496) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 7305649318299359805448) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 1080947480969371672) (lf 9003056051943247773766) (lf 12013707411)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1130531058946473992) (lf 14295916691) (lf 14295916691)) (node (lf 17248952559) (lf 8707691942095406694412) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026205551422750854) (lf 11543273516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 7896161313535881281566) (lf 2056383) (lf 2056383)) (node (lf 761883) (lf 936838892849070116) (lf 761883) (lf 761883)) (node (lf 114852565098911132447113276) (lf 6789077440436839301140) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 1153055655092715542) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 15033172035) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 1108015258960576620) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 3244397) (lf 9076689898154307928120) (lf 1155085)) (node (lf 11745419407) (lf 117657945423896) (lf 11745419407) (lf 11745419407)) (node (lf 8707800064226900869260) (lf 14227767374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 1153022668803866632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 918841536836894748) (lf 1153051260938453072) (lf 99516339626131)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916741) (lf 1130517865075179532) (lf 14295916741) (lf 14295916741)) (node (lf 16443662547) (lf 9076870017950147264524) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893321) (lf 1008905279020490804) (lf 10268893321) (lf 10268893321)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 1130534359494672422) (lf 1728715) (lf 1728715)) (node (lf 1157563658807279808) (lf 7674728321559367811092) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 7305793448880598712356) (lf 10000375941)) (node (lf 1515687) (lf 9297861658262689251352) (lf 1515687) (lf 1515687)) (node (lf 110514274869385) (lf 116560447045686) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 6789032397843495747592) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 9076897063737167347768) (lf 7527046286980775231620)) (node (lf 131954281660588) (lf 86871887822876) (lf 131954281660588) (lf 131954281660588)) (node (lf 62127843434573) (lf 8855446079352376918102) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 8560226073697495678984) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957885309060) (lf 783715955963707422) (lf 9076897092324469669996) (lf 7822230220957885309060)) (node (lf 3825655833) (lf 95668115193886) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856248672278) (lf 1062934733740933134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1103514964915290292) (lf 7305649321597894688782) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 103914386137229) (lf 1008911880586788928) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 131952938975276) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 936856485035114564) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 9003056024455457079316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 9076734923155465437220) (lf 4764917767)) (node (lf 7181033515) (lf 94568200896536) (lf 7181033515) (lf 7181033515)) (node (lf 8560226109437932765320) (lf 116561118134336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 8707529810309797806088) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 711652308504789016) (lf 9003056050843736145988) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 8264961085922410414108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965257) (lf 1130484879457419272) (lf 7583965257) (lf 7583965257)) (node (lf 131957436235950) (lf 1153056753664835592) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985504407) (lf 10603749406) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992472) (lf 7527136360068471586846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14430150809) (lf 1130494776001740822) (lf 14430150809) (lf 14430150809)) (node (lf 7986913337) (lf 1153030365788028942) (lf 7986913337) (lf 7986913337))) (node (node (lf 2080612377) (lf 13423370312) (lf 2080612377) (lf 2080612377)) (node (lf 565315) (lf 1080959575597367342) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 1062958374113345606) (lf 6375989279) (lf 6375989279)) (node (lf 3408159) (lf 7305658333195195957270) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 8781587010278994346006) (lf 1204357)) (node (lf 303139) (lf 1597518) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 8265042163909842763828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 1130533264412213352) (lf 1990885) (lf 1990885))) (node (node (lf 13490004101) (lf 3408225) (lf 8707908129171172032550) (lf 13490004101)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1080976068271784012) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 7305658325498614562824) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 1153051260267364422) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 10469621788) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 8560226075896518934540) (lf 16175177961) (lf 16175177961))) (node (node (lf 31337759301653) (lf 11678277678) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 116558836432926) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 1062939682415673380) (lf 680011) (lf 680011)) (node (lf 9445872513900345131228) (lf 6789140490831622602772) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 30239724199943) (lf 16107044931) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 138550545711156) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1130537662861443182) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167751181) (lf 3285391) (lf 8781587028970692018232) (lf 5167751181)) (node (lf 96218744414351) (lf 138548666662936) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 1080987063388209230) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824868412175078228012) (lf 8707745983091911983112) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108525703317) (lf 954870333855924252) (lf 9076897076931306881104) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 8855211861385427648542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482325) (lf 1130537656284774412) (lf 16443482325) (lf 16443482325)) (node (lf 7852679221) (lf 8559955861018387841038) (lf 7852679221) (lf 7852679221))) (node (node (lf 12416393353) (lf 1135014320561684532) (lf 12416393353) (lf 12416393353)) (node (lf 16980123837) (lf 8265006130714777223212) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 1130511270958104632) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 1153029267752779812) (lf 13221666949)) (node (lf 15637733513) (lf 7084261376612771282968) (lf 15637733513) (lf 15637733513)) (node (lf 15638012103) (lf 131953610063926) (lf 15638012103) (lf 15638012103)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 3219847) (lf 8560181070686570725444) (lf 3154239499)) (node (lf 12148170899) (lf 94568469331996) (lf 12148170899) (lf 12148170899)) (node (lf 5436465225) (lf 9298240000213807661152) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007367613317292) (lf 9076734907762302648328) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47832447000599) (lf 878307491057238046) (lf 1153056760509939822) (lf 47832447000599)) (node (lf 4362543129) (lf 7896017198347805163550) (lf 4362543129) (lf 4362543129)) (node (lf 16577650899) (lf 140754333843470) (lf 16577650899) (lf 16577650899)) (node (lf 7986896983) (lf 9002749776382260445198) (lf 7986896983) (lf 7986896983))) (node (node (lf 990895282651873420) (lf 12886237248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 819750794927980590) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1062957274601717828) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 1153051256911921172) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 9076861023945032040484) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 7379508360984463310872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 131954281152576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 1153002877594271752) (lf 16040911015) (lf 16040911015))) (node (node (lf 122889) (lf 783715955561054232) (lf 1153051260133146692) (lf 122889)) (node (lf 134702322573461) (lf 864776895597117468) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 1130493675550572552) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 9076473701182937939980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 864785690951942188) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 8855301933377975222302) (lf 516147) (lf 516147)) (node (lf 15101239497) (lf 1130531059885998102) (lf 15101239497) (lf 15101239497)) (node (lf 206715971502136) (lf 9002947934765865107470) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 253977) (lf 1008918473160097859) (lf 253977) (lf 253977)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 1130538759688732742) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244321) (lf 9076626829067826954262) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 8707908120375079010326) (lf 1204359)) (node (lf 1400995) (lf 1135023667417153620) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 140753058881640) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3162467) (lf 1153056755678101542) (lf 1006739467)) (node (lf 61026049777679) (lf 918817892102406168) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 116561923440716) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 1153012773199069192) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 1153056757825585222) (lf 46731190542357)) (node (lf 65425170161703) (lf 117658213859356) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995510293) (lf 1130538755527983112) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952553) (lf 9076734909961325903884) (lf 17248952553) (lf 17248952553))) (node (node (lf 1677893641) (lf 864790095440904244) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1130538757407031332) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 8560036929110215540756) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 9002758795676143108132) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 16913031292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9298023804341949300790) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 1108019656671526939) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3457393) (lf 8707908139066776682552) (lf 112711552835723)) (node (lf 16174669997) (lf 7084261378811794538524) (lf 16174669997) (lf 16174669997)) (node (lf 61029271330887) (lf 16107044942) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104396091621) (lf 1153029265873731592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516339626117) (lf 1080971123422527516) (lf 1153051262549065832) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7084333437505344225310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443416725) (lf 738668412469018638) (lf 16443416725) (lf 16443416725)) (node (lf 7852564533) (lf 7674521152677973508110) (lf 7852564533) (lf 7852564533))) (node (node (lf 221203) (lf 12214362166) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 8265060173910305767468) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 1062950677531951160) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 8560226080294565445652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 8781541981979301953572) (lf 1006706695)) (node (lf 15637880997) (lf 8264852997332330070040) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035269) (lf 918839882334961728) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 9076437670186895654920) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3441021) (lf 1153030369411907652) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 7527082315773431414812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 137997836312584) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 9076842994153359736840) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84023517438318590189256710) (lf 954849988058832926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107974297) (lf 98966650126366) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038103) (lf 1130512368053829652) (lf 14967038103) (lf 14967038103)) (node (lf 135805189939383) (lf 1153012773601722382) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572064459407374) (lf 918844288233209928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 864786791201767470) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 1107993270875504708) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 6789140491931134230550) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 1153056755543883812) (lf 13355835527)) (node (lf 59926403915789) (lf 7084369463003828371480) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 954873077803106376) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 7305586267904576503816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435924489) (lf 900803493190197272) (lf 1153056757691367492) (lf 5435924489)) (node (lf 103915996881045) (lf 9298023790048298139676) (lf 103915996881045) (lf 103915996881045)) (node (lf 131955422757064) (lf 1130504670667014152) (lf 131955422757064) (lf 131955422757064)) (node (lf 1657386792662138960) (lf 7231862344203410636812) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118208171532423) (lf 107213927071788) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 8265060166213724373022) (lf 1564861) (lf 1564861)) (node (lf 123159665344712) (lf 140747554906134) (lf 123159665344712) (lf 123159665344712)) (node (lf 2072827) (lf 1153049057485979662) (lf 2072827) (lf 2072827))) (node (node (lf 794655) (lf 13690830915) (lf 794655) (lf 794655)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 1130531063778312272) (lf 17248821471) (lf 17248821471)) (node (lf 3260709) (lf 8560172038198548529174) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3473717) (lf 1153051257046138902) (lf 1335435)) (node (lf 10773348923200854310916) (lf 14362001475) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 963880284776317062) (lf 8265096207105371308084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 1099008061853302892) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3178857) (lf 9076680890955053170744) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 963853888912998424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 123158993305676) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8560117987306438590472) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 878307490923020316) (lf 9076843033735778336848) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879316) (lf 1130484879725854732) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1990771) (lf 1153049057351761932) (lf 1990771) (lf 1990771))) (node (node (lf 10330428896601853558792) (lf 98961281540148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (node (lf 141303419248833) (lf 8560117993903508357140) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 7674674287159932289060) (lf 9463472261)) (node (lf 100617059360903) (lf 7526974227183351070744) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101424440460528091144) (lf 109963377180726) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443580645) (lf 140754334679156) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 3252619) (lf 8781713129760258621496) (lf 774704907278172292)) (node (lf 1581229) (lf 7895918118056491204636) (lf 1581229) (lf 1581229)) (node (lf 100949364644900102929432590) (lf 123159530176596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 8781541966586139164680) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 10940022812) (lf 1153055660595642472) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 7895990176750040891422) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 1130512367651176462) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 1153003977508569102) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269899) (lf 105564055650368) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 117659287601196) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 1130538758749208632) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 9076734914359372414996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 8560226089090658467876) (lf 1543626759)) (node (lf 15637880969) (lf 7084324427007554584600) (lf 15637880969) (lf 15637880969)) (node (lf 128106595131529) (lf 1135012667535769664) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 7231790284410349322248) (lf 7986798631) (lf 7986798631))) (node (node (lf 86871016292486) (lf 3383707) (lf 9002947964452679057476) (lf 86871016292486)) (node (lf 31339638464533) (lf 98966515908636) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1130480481410842632) (lf 6510223437) (lf 6510223437)) (node (lf 131957436268774) (lf 1153051256106614792) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 87421443301523) (lf 1134996726899245086) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526453) (lf 8264961087021922041886) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 1130537656821645332) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 1153022669206519822) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 1080973874818842696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17248559293) (lf 8265060175009817395246) (lf 17248559293) (lf 17248559293)) (node (lf 6510338135) (lf 936857584546742342) (lf 6510338135) (lf 6510338135)) (node (lf 3522841) (lf 8560027923010472411158) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1153029267886997542) (lf 1122313)) (node (lf 11611234445) (lf 100065759117336) (lf 11611234445) (lf 11611234445)) (node (lf 100344827885064449117683724) (lf 116561655005256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584161865) (lf 9002686722688942260232) (lf 7584161865) (lf 7584161865))) (node (node (lf 1204243) (lf 83568118751256) (lf 9002947965552190685254) (lf 1204243)) (node (lf 9002857885867424759956) (lf 109961632350236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 8781388846397831544844) (lf 16175194349) (lf 16175194349))) (node (node (lf 7895918115861830975622) (lf 1080971124496269356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 963857187447881758) (lf 2056381) (lf 2056381)) (node (lf 123159531028632) (lf 1130504672546062372) (lf 123159531028632) (lf 123159531028632)) (node (lf 14020088513050675347548) (lf 9076870019049658892302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6509797401) (lf 117660831105102) (lf 6509797401) (lf 6509797401)) (node (lf 97926681115943859833552900) (lf 8855256909476329340980) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821457) (lf 1071971068778758224) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 1153029266813255702) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 1153030366324899862) (lf 77978150488493595035746308)) (node (lf 794649) (lf 138551552344142) (lf 794649) (lf 794649)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 140751448268880) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268778631) (lf 3539291) (lf 9002947947960004640806) (lf 10268778631)) (node (lf 12684992653) (lf 8265006119719660945432) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323595) (lf 138551887888456) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145161) (lf 7674584199774221926408) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161191059) (lf 1080971123154092056) (lf 9076843028238220197958) (lf 14161191059)) (node (lf 31339772796967) (lf 112160655638556) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 1062934733338279944) (lf 16309215443) (lf 16309215443)) (node (lf 16175194321) (lf 9076626823570268815372) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 8265096195010743402526) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 936838890701586468) (lf 778323) (lf 778323)) (node (lf 141304224719085) (lf 8559964871516177481748) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1153056754604359702) (lf 1089541)) (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 123157382692916) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 1130538762238869612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167489035) (lf 3342701) (lf 1153030368606601272) (lf 5167489035)) (node (lf 16040452263) (lf 8855446045267516456984) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132620) (lf 1008923970718318670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 7305793433487435923464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670547) (lf 85767142006812) (lf 9003083079038570184784) (lf 117108525670547)) (node (lf 105015642742935) (lf 7822194193255813709854) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416787) (lf 1130531059214909452) (lf 16443416787) (lf 16443416787)) (node (lf 16443662515) (lf 1153055654421626892) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393367) (lf 1080962877555081268) (lf 12416393367) (lf 12416393367)) (node (lf 12953559221) (lf 98967589650476) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 8560172037099036901396) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 7674728330355460833316) (lf 11074117765)) (node (lf 1368201) (lf 85772107743256) (lf 1368201) (lf 1368201)) (node (lf 14027399367) (lf 117659958689846) (lf 14027399367) (lf 14027399367)) (node (lf 15906676901) (lf 8707493781512778776584) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707908) (lf 3506553) (lf 1153055657374416952) (lf 918828892453707908)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 123159664394326) (lf 5436465229) (lf 5436465229)) (node (lf 8855504637150434525356) (lf 8707800026287440527368) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 810734798842003486) (lf 1153055660864077932) (lf 1237015)) (node (lf 35737953542169) (lf 7084360459103108497438) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104419007622332438) (lf 1071934784895041550) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9298262528114529304756) (lf 7674584203072756809742) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 846763051944411276) (lf 1008911876090257472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 138550008840236) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 1130517868833275972) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 9076843000750429503508) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 1153035864822644772) (lf 4765048839)) (node (lf 11745468587) (lf 95667712540696) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 117660629778496) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 8781316786604770230280) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739465) (lf 878288798956634136) (lf 9076843027138708570180) (lf 1006739465)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7584096337) (lf 698140414741495816) (lf 7584096337) (lf 7584096337)) (node (lf 131407344877742) (lf 8707502790911056789516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171548823) (lf 13087522846) (lf 118208171548823) (lf 118208171548823)) (node (lf 516157) (lf 864777995108745246) (lf 516157) (lf 516157)) (node (lf 15101255881) (lf 1130504671606538262) (lf 15101255881) (lf 15101255881)) (node (lf 7986815033) (lf 8560226076996030562318) (lf 7986815033) (lf 7986815033))) (node (node (lf 253981) (lf 112155421147203) (lf 253981) (lf 253981)) (node (lf 581699) (lf 11677581358) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 1130533262130511942) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 1153012774138593302) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 9002947939163911618582) (lf 1335429)) (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 8855337974269622157364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163))) (node (node (lf 13490135177) (lf 3473761) (lf 1153049059096592422) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 8265042148516679974936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 13690847308) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960491) (lf 7674593206973476683784) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 10939990040) (lf 1153052359779008582) (lf 1220629)) (node (lf 65424767508503) (lf 8855392004271011168284) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 1098963530357309448) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952557) (lf 8707800028486463782924) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910025) (lf 11677491246) (lf 1677910025) (lf 1677910025)) (node (lf 2056363) (lf 8855401012569777553438) (lf 2056363) (lf 2056363)) (node (lf 614427) (lf 1130533259848810532) (lf 614427) (lf 614427)) (node (lf 9445872513900345131196) (lf 7305649324896429572116) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 7674593222366639472676) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 16107724912) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 1108016358472204398) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3375473) (lf 9002947957855609290808) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 6346391615862070296604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1135030259721961550) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873101) (lf 8781532959386884407304) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 1153055658985029712) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 9297933719155262193694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803989) (lf 1130538755796418572) (lf 14832803989) (lf 14832803989)) (node (lf 68727329415253) (lf 6051207674188580175886) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 828746454143238280) (lf 12080930868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 105564659515436) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 1130512370469748792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 8560181044298291658772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 7674737337554715590692) (lf 13221798021)) (node (lf 1515685) (lf 711652309242986520) (lf 1515685) (lf 1515685)) (node (lf 13490512009) (lf 138550679928886) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 8559928836122088685576) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 3375485) (lf 8707755023276515573828) (lf 3154370575)) (node (lf 16308936883) (lf 7084333436405832597532) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192783) (lf 131956428636256) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1153035862943596552) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 918821190502998046) (lf 1153056760912593012) (lf 47830836371475)) (node (lf 11511056563710617616408) (lf 8264952079822667284510) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14430134423) (lf 698140415546802196) (lf 14430134423) (lf 14430134423)) (node (lf 7986896951) (lf 9076536752677232869390) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117414155484147122316) (lf 12885450816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1130533261996294212) (lf 14832804045) (lf 14832804045)) (node (lf 3522835) (lf 1153055654958497812) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 1153051257985663012) (lf 13355786375)) (node (lf 1417261) (lf 810731501045317656) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 138551351017536) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 6124994647185017716744) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940873) (lf 810737553325326360) (lf 1153052359644790852) (lf 5435940873)) (node (lf 103916265447573) (lf 7822284264148849655836) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 747682759421771784) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 1153003977374351372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 900814488306475052) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 105563719991326) (lf 516139) (lf 516139)) (node (lf 15101239449) (lf 1062934734277804054) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 9076734911060837531662) (lf 2056315) (lf 2056315))) (node (node (lf 4362330137) (lf 1080976068271767619) (lf 4362330137) (lf 4362330137)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 140750777180230) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 1153022669743390742) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 9076843001849941131286) (lf 1335431)) (node (lf 1466531) (lf 14228414548) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 112162266251316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 140754334580840) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3195235) (lf 7305793459875714990136) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 7822338305145354944536) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510062301325) (lf 117661435084876) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 774708756574732316) (lf 8707908152260916215888) (lf 46732801155093)) (node (lf 65424633159703) (lf 9298167905236374257692) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 140747891343368) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 1153035863212032012) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825410069) (lf 864790088998453300) (lf 3825410069) (lf 3825410069)) (node (lf 4362575917) (lf 9298239963929923944478) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 140754334023716) (lf 1810635) (lf 1810635)) (node (lf 141304224686305) (lf 7231952420594004721684) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 9076545771971115532324) (lf 2483200005)) (node (lf 12282355879) (lf 5829873772398985314328) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 105565330604086) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1108019657007087732) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3482023) (lf 8781695115361749106744) (lf 95118293049477)) (node (lf 1581231) (lf 7526983236581629083676) (lf 1581231) (lf 1581231)) (node (lf 61028197523471) (lf 16912449614) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 7674737322161552801800) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108525670533) (lf 1134996726765027356) (lf 9003083092232709718120) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 7527055295275178770462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 1130504671069667342) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 8781325797102559870990) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286299) (lf 13087719478) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 112161729380396) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 1130533261190987832) (lf 8389402717) (lf 8389402717)) (node (lf 3416479) (lf 8707800032884510294036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 9002902910864219226148) (lf 1543577607)) (node (lf 1515657) (lf 8855148807692109463576) (lf 1515657) (lf 1515657)) (node (lf 114912455598217) (lf 8265060184905422045248) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 1152999579059339272) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3473789) (lf 8560226106682844512324) (lf 96217938911371)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 138004682096667) (lf 62127843418185) (lf 62127843418185)) (node (lf 61030076637231) (lf 1153049057083326472) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 84023517546408279848181778) (lf 954870333990141982) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953526455) (lf 7084369466302363254814) (lf 12953526455) (lf 12953526455)) (node (lf 16577650887) (lf 1130517865612050452) (lf 16577650887) (lf 16577650887)) (node (lf 135805928259798) (lf 7674674275065304383502) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 105014031999119) (lf 109956397858883) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832738461) (lf 1130538759554515012) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 7231862349700968775702) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 7674674288259443916838) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 7379517368183718068248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 1080973869248528456) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 7674521149379438624776) (lf 1908841) (lf 1908841))) (node (node (lf 663565) (lf 900827138058944536) (lf 8560226107782356140102) (lf 663565)) (node (lf 134702322458773) (lf 105563585773596) (lf 134702322458773) (lf 134702322458773)) (node (lf 131956429430988) (lf 882790748243132424) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792527921232) (lf 7305649320498383061004) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782210711) (lf 1008900880973979692) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 8855355976573503766558) (lf 1548467) (lf 1548467)) (node (lf 123159665344664) (lf 140747891458070) (lf 123159665344664) (lf 123159665344664)) (node (lf 2056435) (lf 9076861011850404134926) (lf 2056435) (lf 2056435))) (node (node (lf 6510092319) (lf 13691805772) (lf 6510092319) (lf 6510092319)) (node (lf 46734412161093) (lf 7084369478396991160372) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1062963871671484496) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 8707745990788493377558) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 9076870023447705403414) (lf 1597579)) (node (lf 10773348927598900822020) (lf 14362894422) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035937878814244998) (lf 9298113875234985246772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3211625) (lf 1153029269094957112) (lf 13624270987)) (node (lf 11745452199) (lf 1080947480969461784) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 131955086458956) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 8781478916191355863048) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86321931657363) (lf 900805692213452828) (lf 1153049061915164752) (lf 86321931657363)) (node (lf 135802102669479) (lf 138548935098396) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308434414017740820) (lf 1130494775330652172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913395) (lf 9003074034455920082956) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122774184073) (lf 107214463942708) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 1130517866820010022) (lf 1827019) (lf 1827019)) (node (lf 141304157569248) (lf 9002839851673342902292) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 8560118002699601379364) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 7895909108658213191704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 8265060179407863906358) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 140753998102555) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095354028164) (lf 3277175) (lf 9076861034940148318264) (lf 918820095354028164)) (node (lf 1974445) (lf 8264852999531353325596) (lf 1974445) (lf 1974445)) (node (lf 1712209) (lf 9298239993616737894484) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 9002902895471056437256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 10469531676) (lf 1153056760107286632) (lf 7822230220957885309074)) (node (lf 3825655861) (lf 8264925058224903012382) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 936833944174329870) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980628) (lf 6125057700878335901710) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1286173) (lf 954868685058244672) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 8855446056262632734764) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 140754334187576) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 1153035863748902932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 8707800041680603316260) (lf 2617368583)) (node (lf 1044936279761125512) (lf 7822194189957278826520) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15638077641) (lf 12885540928) (lf 15638077641) (lf 15638077641)) (node (lf 6912794663) (lf 7305577260705321746440) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 702645109250031640) (lf 9076734940747651481668) (lf 95667109314694)) (node (lf 64325255864357) (lf 7084369465202851627036) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965261) (lf 698136016694919176) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796782) (lf 9076870015751124008968) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834835) (lf 1134993975838007326) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 8855256897381701435422) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 1130538756333289492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805122822326) (lf 8707745986390446866446) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999903581552459926) (lf 1135017065582231619) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559289) (lf 954858784151945262) (lf 17248559289) (lf 17248559289)) (node (lf 6510338127) (lf 1130517868967493702) (lf 6510338127) (lf 6510338127)) (node (lf 3490077) (lf 8781388851895389683734) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1677795335) (lf 3391835) (lf 7674737338654227218470) (lf 1677795335)) (node (lf 15906218155) (lf 7379562404179991855128) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 117661166649416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 9076473698983914684424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1543675923) (lf 954846689523949592) (lf 9076734941847163109446) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 7822338307344378200092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 936833943771676680) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 9076536751577721241612) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900690) (lf 1135001675037114412) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 1008893184392675358) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 882795697320525860) (lf 778333) (lf 778333)) (node (lf 14020088513050675347516) (lf 1153052356020912142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 532509) (lf 123151745400899) (lf 532509) (lf 532509)) (node (lf 117111747322053) (lf 100067638165556) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 1130534362313244752) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p32941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18343a146cd803602cc8b746c98d9a182c364529388c217fa948c5cb09e21e5c2ff528f8ee2170405684830d5209e4946c8d7101b22dc4064c638e661cdc631528b8392040c8b75289840e47fa943c89d11964a163fd88410462034c91e528384c20a6a940c64d045114ae29585ae8f6f134c3db527f8d221b7a93ec097017949ee3918740a4f319243a041e186f60dd42f481e0929302b4787423f87a20f4c11f48f3929223cc0f988e2929307b41028948a4ef0f3c1965275820605f2938c4d324e149ce85490ad0dd642aa935d25724d5217642988d310b949c606986d51ed5322e26984e709be322a937c6530caa41fa10ec20d006609d410e526d82060502935cc6b040a2aa2934c09701bd499e04b80daa4cb025c060475f8eea1e8a3adc75b0c2a1d7a927d24f24c707e41038b18a49f2aa48ffc201148d049e093924e94af19c411f4a43a3fe07e452181e714ad47f68fe81e714b5497e92f8a8d24c307b45b7525f840a49760f98a5aa4b707fc523525983f22bda92bc20924ab081c5465253840e08146354a41a3f22902928c75114f929561f68649081e174c29c915494832afc52081e714a92afe0f681f9157d493e2e99154949b493c928820903ea2932928d24f14aa07cc543524f83da081c1028b6a839b06dc0e64af195e20824103820114712ad655a820503e607fc51b4ab5956a28e40f38a4c956b07b40fc8ab4a49b025c05f524b837a06dc05f5249812e0372923c21504d20092922c6610db9490e1868232a4830a44370523f802e189a91ec65f24770f9c20a4f1581f23c5291cc66b0db948de1f38067082d48d615580e2a4670b2c1c94e4f81e2393a918c04d027948be37187c2a45b042c2a7850aa45723343e252298dc62272432d21110c9489e00a801b01b9489621c842d19f9488e28c922191aa21b6462886ca43f0fb422d80430819487631387770e5216ba90dc3e7041e1fec42082330ea2105a90cc4590d1130be1a2834d185d485e1df83d6918723543b587b98f72230a90ac3e507f1484e3f7921191962102907c20d04392a260ff81f915111dfe3b8877ea41b01ac0484f85832a063c0cd8f848efb1dc43be4d4f9a9e339c0c48ce29a9f06540c78d4ea4171dc41cf877ea40f198434452058eee481237dc6fb0c861e1c90386c4a4130f94317843307f1481e3d082b301c5481639285aea4070b743188037043d480639e8790a353040c09e40c783be0f4c07140c38186002c063516987a245a2241c3a30d521e0a0efc1b903bd11f623e8583090545862e086a322c11f9e8d487e6a3ff290c0f68ac0a3fb291c8fdc1ed158947e6103820103ea28da578caf1148207fc5434af183f2081457847938baa1e4a0a2c7750f221e4c39186430c4d04fe09f800d02891ebe02684088f5b001c3d787ac8d2f1a5c23651f78136122406051f58c7e101a8f9c631043947561f791d48faf14d42bb47b38f661f5a8f8c70701c547be2ab8420a3db0b4c1c951eb85960cba8f4c04d0281479e1709062a3cb006c0be51e382060602411c8ad104547661f791d8a3c30fb4108804f004922a646588a8a3bf1934027840a907b222441e47f1919a1fc28eec7230eb9476e16b8364a3b31564223841c889311248ebc665239947562ac84470841474e0828392a3a3012c17b81408ff3155c3ae47b58f6a1fe2051c1bd01450a8e151829f0725473e1f7841ca39b0fbc20f51c987de47223f4c4b90f761fa28e5c6910db94726339841ea38f084c11f47df8b9a1f7a8e2c3b50395216e42d88dd111504de09b81270049470e30d87408397174c0e551c18cde108e1f78422a37f0fbc3398422a34f06dc8d351bd842619cc11f51bb8b9213ac25151a5836e46928dcc8dd10b51f5645687d4914b22f445251b78b96173458251b58e461cfa8d9c5c9094546c62e591af876646b63ba879290e3233441d485f91ba21c23ddc7bb10bd20264698808a357457444648cf90e223744674879912621e28d4c7b910e946860db91a0a34f175c8d2c3ab0399468e41e88890fed45662eb9158a34317648cd519f9076233444f519d837206f406e519b877207328ccc733073e1e028cbc81b118a23528cac6630d11464e3048758a323185430d86dca31f182430586dca31b19a43ac48b58f7622d28bac3a122e9462e0f38b70a31307fc629518783e62dc28c2c0b90399460e10a8217072545ae23585ae903f1dc48b547c180e2037218cc7c1103e0c62457c8af07ad460606c81e0a2ff20bc40cc8d3103145f61f883f30b5d45ee27f851ca2f313fc2a2515fa2be1bda8bbc6a504f145d62e286a50f0523463b883490e660f5c3bf88afa2ba20ba3dbc77107461a9437988af11621f043db885b11a21e0c2bf915aa2e70ec40959154a2e308140ff8a3aa2df07340e483b1028145b61648318a2d717143c05169837205940ef48958c7a1a2241ac64908191b963f786e391961fea071c6e30c261b92070c0e10026038a3dfc7bf1069205e3df88168f571eac44a8606a2cf0a6c457881191ba20428b2c1030049458e0dc81e0a2c31bcc3c1915f9162457646988d08fc723743f147eb91261faa8adc583097545660db80bb0fbf0ed40e647bd8f7a1f7a8abc61b0c160ee42ec915503961e540958744839706dc09681caa2ab06dc0e551538daa1bd28a8c4690941) (ReplayFast.packedGroup 6 0x48be82e807f04b248ba99ac31f0eb548be12d904f1d0e40f4029922f00ee01c48178f4725ea066c32f83e7254a021414882950f961f24830882b11121c0c33088491006105c92192f90a7a419418286e10c361d72917d2f5207a014c7ed922f266a40ba917c193245d4cde32b84b7247548be042922f26654cd6039871ca6670c2c97c532b83524c8e01f8090a63f1c8c3ac530187de1994228841ea5473e4481e906305fe0b8453647d983123e4203fd05d00fe181612d8e868c030fb4206449d8ba60722221d30320bd0bbe9338f4683af232c3ec407fa0ba0bbc98f82ef03ae4cac81e824b205e47bc832807f260212720ebc259207a075c177930126460924042902f0f922224401933124863f6c83293010cca0fbc30286010aba108422190470c6a418c391875d060a0cac8178059254608ca998c6050c024a1e185823286530fb4024928685df0bbc0c381d70c52066c81e80f3031e065477c8fdb1f22040c997804525e2050482382f306514cbe29985350652411a996c55b064205fa990c2f3263b14d43a2528585420e4a177d04f25ea4a12174c2ef05d20e4a942c1d70c024c8402d80850f86232c9428f47263a025c95f5243841e490a995c193263d4ca634686aaa64f0aec06f532581fe05620ebc1d726470164990c249205d4afe0798ef8893b1974107831704661fec46587c3010a064c12c903c83af075c8279301093a4194124902f257e4c7e98d8fdaa57f1974107831704661fec46587c3257d4c6e33283ef26354c0633283ef005e4c0298dc44d2555479630b86190049075e02d849d20ca092481792f31fb64b3424e906500b6092481792f31fb6083c32d8d891b0a03b40798f471df2025c98e8085030e066c0ca903d1f2201140e2810303ae4c6c42341d787ce105c8f2853d03ae037c0c082a106360e4a98ec20f0f924c6e444880304624c3614880dea3cb0f9c20b853d23ca0372979c3e7062e4adc97c92dfa5be211a38ec0ed1e8d127698d849d04b240f4124902f00b21c7497a805925e51c763e287cb0f9223344158889112e2124401871d24794a1e24f840a893b4a1c98d448d893a12342d75305810a00ac7c85287849240bc02c905f25ea4a1c0428187033606540c7903d1f223f6c9869304a5e7066c04252878f924a1c444830525e54c6e82791ef87de198c22691eea6330a8413f809d04d90ca631a9062864b0c941948392a62f233444b8606a62b14e41798744a6271c54833531185e64c3e0ca8f90a61b0c840c78fdaa617083c02c92438cba490a984c6910d8d4c1e1f2802f07f54bce40192f8a3c706848f146f98df21984370471d8cbe083c118829107ce1c72978c3ed25e51c7633192f10c361c7430386d720c21be437052c7a58e1b0a982c55b23c54c0e39187870e7d4c068238443083d48ae915883aa5ff083c32e831704654bf683192fb8e461d5a979c04d25e54be6107865f04654bae1f392eb082d4bde2ad875aa5eb009c017802b1f22411c29983ed0c7e4bce22c840ca50f198c32f820f07ce1f143e587c9250e233441588890e06225c424880320c24bc4346871d0c0d4bc61f3820f0cbe08cc20b83050a7a1d72943c65f041e0f9c3e287cb0f9223344158889112e21244018417046214f41489286a5df197c10783e7231a1d6c30d853d0dbe105c14892ed908e4b7c11852878eba186c38e86e10c0e1a348305235a50e48d497680ed08623d1c03a904ea46b4a1c91a92ed9d0e49be96190630ed24b8291ad05f00a603b47a3807300ea01c4817926f209e4a84465889d0cfe1ba4375923520c14a861f3820f1fb61fec42092a1257a105c182906525d714f43ad5285841e4a12974c00900324b9e324853108194ad6299813ca50f417c0299047250e3a1c017843701da3d1c039807500e240bc937904f1fb64b6c0c792b4a5cb0a1c13e8392a5c721c4421528780a601bc035806d00d249bc7ed902f1e8e4a1c00181d302a64b8612b903ca533002400a853505e605020a9c20f03220c2c0a9929904654a1e823806f209e01a47a3806d205e01ac7ed926f20be014c94352df9112200a96ec59f09414a1e1078429250e4b6e107842907ca19fc37486eb20c24b6c3fe8805119a20ac44b883b10920fe420b92b70d3e14f483286070cd21c743ab52db841e08cc95e8231060a41941488669231a4b6630d86dea5af0a24060846f093e411c01783f8a5ab0024009862b20be18bc1449047093e0302969c6690ec24b4630d86e68aab15542a785aea59f484444e52cd80563e44081802f208e0fb495d80271b1236140768f47012e009410b8215038a0e4c0eb82a924cd071614381c524f94b2e3c392c98d8a4b1e30d873ea58b0b5c3a251c980f64722961c6490a62487a41ac3ed10694b0602b81590006021295fc18f01094af618b92aca57700b40148ef8a5730f9c20b8155252e211295bc65b0a7e105a95ac8a125670214958c8890f910cd6337806f08410cce199837f06694abe01e9264a407083490152ad841e4a82955c55908414aa6006800902f54a9e004817ca54b083c11892a3a45e0212950c65500c608ca94fc3ef08354a7610780ff031a0c2c119929b82b24a664009297915a1f6a181c075083d0bfe181837705fd4a562ab841a8307115431f868882ff060c00a817e8e93040c09d47438e92)) (q (ReplayFast.packedGroup 6 0x1f6c823862f1b0a40bc107876720ca0fec1198511860a4bda1fdc03907ce1ff440288cd105620ec42483fa882b00e41f3889f113a2334465883b10820fee1fc83fb082e105428a85110bc2119c2c888750a89361612380028fb7000c961845b2545110e7c8903d209e000c2218247205d1b36967867e888701fc32983e700064bcc422876920ca1ff44029063119a20ac961883b1146411c317803925b60fec82f850d2606419a20dc5a50abd10362eb86cc80073a1c03f8003084a10dc2189047209e0fb4206805300b2015c8178fdb0ce64aaa206ce8700fe000c21b904707da10c48278425088614cc026840d0c121924831841b0aae4d02221ce8700fe000c21b90470862413c21284430ab20fb49a344439d0e3e446c2807f000610c482784251fb603fc0c58ef90a7a155c832844302b21f6c4568801255a47248174ef980fe3a1c0018431209e10dc8238425243601d49748f4720c618b477c521b80fe3a1c0018431209e109421b904707da10728eec66f25293be691a80e70c8a0ca477c4d85a07a3a1c001842500fe10dc82384311b0a413a8cdc88d10d7234c4354d8587da01fc3b4876720c6419497485570cde108244bc6eb0cfd1f2615292688d17041c2d74537a5b21d5a295c5370a55110e18b92cc800701fc74384430a7a000c2ab90650ab23f6c3b3903d048a40bc95e83170ff6200446588ad0f861f6c0c792c088873a1c221868b00b24b3234fc20f052a08c2345c68b25723f6c2218e8700fe361434f90650ec6419c8319313034e040c29a82f30aee050409f87430bf201148cd469f8d16000c95c8fdb00f2110c743866f06424b2c90d468b80064ae47ed80790886069c743807f0f8a1f2c3e49287119a20ac444902f112e20ec4518803041e1954119830523c606047c8800d0056477483283ef00fe1d3c3b1906720c61a2c823844125cd1a2e03f83e50c5e0fe4303867f08de1a2c374869f20be190c97851dd80f2478c7c8807f0cde41748ee844120c6411c316851725770f941fd52b9a57641947438443257201fc3b19063031e021490d802b0c2a18249908f90a5773a1c95c80030cde063c90d52b980fe1f244448803250e40bc95e933d25594a1e1228443888640f290dc00307de3a1c03f8085005e00ac95d90471f22110429987af0842127c96a923494af083c11944438886000a422c20f0caa4a1a221c07f0ece419433792fc80073a1c827805b088601fc32983e714ae14f420b884111961f0c90d88471112200c42188cd1076000c2ad884520ca1d8c831906707be0914817820f04660c14988836480073f6c743904f00b6110c03f865307ce295c29e8417108e22244018245205e083c118818f00050bbe34a931880070a4403f865307ce3a1c02d84171082232c3e18843119a20ec042802700064aec95c934b03a2033c177521b830e06ac9824a57a09e110c96b8fdb034e295c8328e8700b601fc32986770ec6418c122902f2436232c3e18839108a06547c882f3020614d42bc91e908c94b5e52b9065209e110c743805b25e64b36122902e94af413c2218a5706421d6a965d1e3261d4a861079337052a4bb26c4c29124d1295e8278443266a40bc7ed8e87031e3f6c52b84431d0e016c03f865307ce36240428027005e00ac95d90471f2214cc0d593150aee418c316906707be17e40768f472542071404b88cb1072227496b867f0f2a1ba43d04a5780fe1f24444880326764ab2422ce8700b60f9c966808500124d2c95d4443a07a3a1c02d807f0ca60f9c33b825f265a14f420b884111961f0c2218fdb00ee4d3a221c07f0ca60f9c743805b082e211445687db1082232c3e188471112228442188cd1076084c0c980852582009c017802b25760c1418790471f224d2c832853314ae0ae415882a70ed24184221906320ce1bac32492cb20bd4d3e0cd92cd80b64b329a4c32b26914d3603b82130656295a996c07f0cee097c996903ca6973a1c03f801325aa4b5c91a534980fe1da43ae872320c54bf603f876925f94c0e32193028c07180c33f52cda59a02129a3c07908394d163b49062a687164443ac875118a22029a0c76320c94cfe19092f6a67b4cec83253158e46192498a533b860a1d6a99cc76720c9110e03f867f0ed218a431590630886419a996c7690ece418c8328723263719c43ab53139f2200ac97ac19501094bc63c386c2a57f48ac042529d884a473294dc079263514a629485aea0bb0fbc03c855d08411816031929c883f0fbc20f407f8c0a4174332807f084a0fbc94d841f80de107a94dce870c0a4ce4302807f084a475c82e46058c0a3a1c12d905c8c0b1814827807f084a4174215904725d2418c95f866320ca1d9494d903ca57f413c03f842b208e417431f84250d124c4c82e46058c0a4a6e12c905c915722f4455471d80b6062c07f871c8fa7069c996471d862e14fc94d92f88c0b4174302904f00fe4174215904723ce1f4c38e522f8a6215e28f3c63f245d1f4e82792f1205e417403f842b208e18fc81e92f500ce10947c8819926761864331906524861ff446687d3257e0fb40248097081a0094286853101fa479c08e533ba09e417403f842b208e18fc2128689057249a495f52f184924172917c53325e1209646e882506e501fe03f922f00de3a1c99cc0750e394cbe997921f208d) (ReplayFast.packedGroup 6 0x3bdc7788ef5095e0184329905d11ba48049088efd0ece0c1444e8eff22af486c37491569de703ac7794efb81d63bea90cc44f0499481e1828180a3e719fc90d862d1e864b0c7a6424d848e09327efc03523e522ae82b86db8e4623322bdc6352575093612d92a51e9215ec12680031e5e3cfc36d8f450caa018c12b8f41108a4b2c371889d25aa3cac01f84d3243619fc7a186290fff14cc30046db866a3d3c3b382571e81180e7ee8fd31fbe017c14a86ef04621ffc37188ab113a180c36d424d80064a949038f3f00da45bc1269218a40f15ec9528f2f00064a049039287246a479c79592c31e9a3d1432f825d1e820bfc0c682e10c0a104c5375207a4323d24903833525863d3c3b18f4ca5c3010c96dc63f08154b662cf85fea5af195432f9050a50306b49528f41251615ec94092d7049a3d243b38f4f0ce21d5c3b487231e994b5e7978f3f00063d140d48f2b035a3d0496a825b1e914b5632f8065108a1da496587fd0dc63d34438889d25863d0c01c921b098a4822967c3ab22a94b361e681daa5970c2c90052c9813602fa95cc2cd02194a060019281251603c491a52b78dfe1a22940c003254a4a0412d9218a50301bc8b09280a55b2f840a88bcca557198c97d52a581e2000a951c5d703914a867ee8fd50ece3f8294cc1c90bae102294ac5e903b94a3e29c8834a51701bc8e7528780de4582940cf49035a4b0c7a087691e9949be23580a2a47b0c2c1868fe08af701ac8c0800d034a05f40c083d10af6458a91acf45084e3d0a916d19f243548a6329923aa43718bc33f52199e9210b47a252079e9210cc7a152019fb647d696f9046a3e711d49045175a2ea3f6a8efc645081547668c79206a3ab17d42d751bd87a246de2f49162a33317340e45185895e12b47a5518180d645de0d28090a2eb21244028230a2df19cc21051618cca10828abc66925dd054e32a8152a0cf01649525065836e4a2a831c77122c12afe0db916e87f30f941fc45378cd214da46ec6572541234e1d1928e8df71a4437d48c58ef2455a45fc3a322ed1f6e1f687da917b018c99848bb80ce4bca45bc3e7256d22b60339332913708348f94899840e2afa241c7710905224e3ba9200912318fc90c48898bae46123c2c7710f09088610682208437083410d421f841a087a0e1c1b103850ff61f283fc83ab06cc0ea4235841e08d220bc3e7082d08c61078230845f083c117488787a64602442c77122e920de3b891988f031dc43c0441987ce10623c1c7710f05040641b8100904320dc41047e1906e1f823eec8370fb91f3e44987ce90c3224c448485991262182415c89310b11f2e41587ca800f222400348479112211a42bc8b710ad213e45b884e8f9b22dc3e64721918a1c82426c8c51099206e462881a8f63234c3d8437391a60dca429c8d310a5209e46e8826910722b445f47ed917a1fb2390c8bb0e41181e44d8606910322643034591910e164243fc8810b2121f64418590904f21f42c847cf910a16423d8c87f0b210dce413837282031f3c08040078f62001a830c7870c864b2282fc61b0d89417632f8067095e48ea24ec1b70939413e0d59298a08f019c97c433587de0cd2181c3ef060508fe109823ea07b0844940421d8c660872817c3f324593f6e033923c8d2f0fc434b47938eea1e4a3d7c3ed0f5d3e4603c91d89df30fb48fa4d8780f247523efc1b70fbd36162e491b6821b06ec086426d842a09b2236c3f108d9071e0db81c6839306dc0e441cf836e073a114c211045110261f68408881f0fb4207469b8ef21a6a3c8c7750f211e3e3ba878e8f1b1dd43c6442187de108216ac21705a9142e1f9850a83bb06e40ee41e38372078a0edc1b903b51e563ba8794903f0e9440f440b87da102a203c3ed080d360e337905c85df085417748a380f646f244bc3ed23bd21d603080671e7d1f6e24a840a84670e1c1c0832e8007000c827823300ce3614817407f82ba0092001c00300fe107603583ef089e156420e407f90ea000c03f806d1fb601943ed904e90eb000c03f806d04661f6e339844f239901fe3ed807e905316441b98829110921061f7853d083901fe7ed902f207a01fc03182330006110c99c47fb80de1f6633591cc8887113c1f78557066908ce001807f209e1f641198429208e4b0c83187690ec621d481e423384661f6c81e42338fb2051c221807f209e194c0018d871b061da43b3834520c6228c96190470ff640bc11992f907f63e423fdc7fb00fd1f662218fdb0fb2413c001807f112e2102465c53526050ca632283288af717a42bd4829912620a2451c00300fe18b431790632586411a221d04f000601fc2218897885249bc823444388862106001904f1b0a40bc11992e0900b20ac40242339df201fc32983e70ed21d9c831906520ce14d4391930320be08cc7ed8845100a20ac42488a3082e19fc29e86eb119a4182119cef9000606a403f865300d6040c2ad8233119a232c830889d112d1fee3b390650ce2156c9a44233841e0f9c3fd88410466105c182853d03013d1e23584a687f300d405683f89df3000c03f86290c5e4cba743c1c10235110e3ed8442919b19a43ab4875a67e419241dd2290cfd1f6e12b80028a2b027c06f4443a07a01fc8278003088610a482392c32689110e81e8f9100fe413c32980031b0e360c2218fdb034a))) (q (q (ReplayFast.packedGroup 6 0x1094547904322152a3e0538edb151e10ac02490eaa087029c76d8665060640c2820c07124d140fe053819b1db540ee1489174a073029c07c8edaa06f029c76d903581f2448a819c0a701e63b6a547c0a71db61094217842b151d40c60768f76a05b029c0c78eda8d9b1b3491d502ba42a467c33f502980d245da7eeca3b22913f6601c82dd043d3f5e031830b14ad3e3e28e8f8d90da21fa0b0c16102193d063f8889f0cfd1ed641f87b5043d2a3e89190eb0c7e1f6a51dc661256d211631c920f23464aea053c0a71fad15f651d9199151d04463829148814f3e340538f7700be083c7a08fcb0afa116c227846108c643ac885912322660f9401c862f20ba210c43887f124123f7c95d846f1e4200f442280c101261eb40888251043e41b2422c26f0506226c836457d84ae42fc7c680a71eee017c7a08fcb04b60944899906d0caa480c31880370fde1fdc3f886e3107a227c7c788450cfe43ac80d92bb242a06948a4850d0afa137c2fe91229f1b029c7bb805f1e823f2c7c6912304ae42fc7ee90eb00720944836863905ba087c3f786e304b644cc32a8845085208c480d910b052a361c33591409f1b096c12b9133217e10cc7c790ea9e833d04885806f089e4caa7a0c1a9007e091c8488f412656095c035825b04a242fc199901b226641b445686310ffa1fc47c6842d0852448c875928f0a66451420482df092a087c0198f209f1b0c2c0c88a769e83116c87584632266118489180a71eee01843298425095e48ec4218849100a1fc4317825704a242fc823906d067e00ec10f43f98fe2087a143c06f2601029e034825b048e095c8999091217e3f647ee90eb2052029c21984292246442c9958fcb239e3e4429e86052035029e8148fdd21d60944836825b22660a1c79080330c62095c85f8247014e3d041fc803f22461ba47c650299fba43ac212808d014d3f7612b90bf04b63e3c8994fd38faa1fd2053c0a704b644ca053cfd307ca0a1c3178f21006a06a40d681a51f9642fc80d80ff048e42441078063108a1ff443887ad014e48527ecc6551faf091c8484fd380d2024412d8247226642441438fd31e42006c0348461089e448c8858fdf1e5620e27e9c2871e42094483680330c62095c85f8fd322463f7c41f87b52406087c7e582d705be45140d48fd58a6a05027e9c2871e42091c12b825120da0fe43748033217e01a4230863126563e367e592030fee20f490a846f09f63d162fe914887f300cc31890910caa486c44f88710fe20fe49074287850e448c7a2824704ae0944848906d0caa3f4c87584331f193f4e85f8f8fa5861da48a24f4d82560ec47a4c5d722a90a1e04b80691e9a4504328803d08c20244123909104ae09447a490bf20da3e3c87583ed0fb6125430892af249a10240128287024d3e3e0348f8d0852442c0d281a9239e406c7e5853d0c093e3601d86310cfe227c43887f1242a483c237826f255d3d267a491490dd23d3e2fe84f89e9b0aac06f4f499e8a11848914f4580d21bbc8a08f43855649a27a0c041007e00f48368fcb1e423f7c41f87b52406095c85f4f3f884a110422390eb22461bbc90d44ab8caa08c2252c4a50b2e12aa797c6e31e56411c00d92069e57197c03386e3261a08c277fc02502de036a77ed22d1fbd14be329889f113a21c49089209098e48ea294c52f0a513bee34a8ef09def0b2c17c40cd848e033229cc539081d3bd630986c29de302641364d358bae4b3a699c5ef0aed232e23992089157172c3c6487586360602301c063108909363358422819b096c12684250006095c06686031e9240c481f8875089e414243ac4af2595180e0668257049a109400188751e7e3d041858603089e3d1243ac0cd049a022400188751156193c3298423205922ae12b902908b640ac317805d084a1d9c3b49037206a113c391902d119a12bc819923b0dde1b3243ac257084a116c43a844f207612bc45d92012676410a43ac65500ba109442288030dc6211c44e905d089e411490d87670dde41643b488ab20a9033612b824d0112023c2128003019a34d46998f2f1e7e3d247a08655089e3d1443a845b1e8618bc3b38603060a06040818f2b082a47cc37787691df9180e3b38f4f240246143b486db1e99033612b824d084a000c0668fdd1fa63f5402f865511963f64257905d2402180c9088305247a227422d91571fad232e12b808923824a82066c257049a0224047808d084a000c77892191dea232c828903120920f9c257806120ba083c96b9201108621241828805030208c407e81031f2600e406687ac9197000c465902d205240ac25780610ca648ec908889d24361bbc3b38769206640dc36d90349197000c96b88cb207640e4257905d0c5e48044219211060a21c444e81812436006c08186f11f1a410401c82891dfd232e02f80031df606041828a5710061b8c77b8847113a4174822921b0ece1bc482c876920b6414c46590569df7017c00181031dee295c1189243060a0a5477d4effa42a11bc0604efb80061da477d905d2422227477e921b0eb6412a77ec0030de21d6c83a907120da1bec8394efb8eb6416277bc7fd10061b8c4388847113a41748228f8f0c5e486c01c87670de24aec82c876920b6414c286930320ad3bd622d824c9de717242504ef184ae0934212800324323bec779845b01d6) (ReplayFast.packedGroup 6 0x1c405387c50f861fc4371920f043e0e7412482591e86424485f8f21208e08c416c8271061247ca053c0a71c4e105412c84b5217d0446088868700aa105433086290d11029e02a90310d0e470488584150cc2029c81c8eda9fbb41b402a8687082a19047ee4fcb80e24592343c41508b21a1a713c415014e3b6c016825320d9212632f82308a43209c43485208d0f10543438685084a01543309031014e3b6c875802f0556096412990bf20da18e4370861b096a1f1443887f12576412c10f850d258a451225ac423014e3b6c81f80848847410420ac055014e3b6c20a805300ae016402d901b2122442c3368848882b40b48369133206201540538edb2066442c335807523824a7420a8fcb0056108c3e28871096a448c7a18f211fbe110487544b580aa40c422391c08847029c76d8085243212d220ad157205a41b402590312066442c03a80550cd6108c8e091331c4e388c82490bf0ed245248a28441088e15442b1864b05ee474498e84150036186c23690450949480608282d4a2af40cc8858055206201d433591c10ad6108a824d02d049e41b2819c0a71db640cc013802f005600a48758fcb1e4241240d5902d20da1934824853305e241145475049a05a41b43269133217e1da48a282f7050608a2822c229017604fa819d02d20da40cc1209090a06744cc0538edb086240b483690330f86411437188ad0969411680d903100e2029c76d80551e864122819c0a71db6455c042502da26640c406480550d9e029c76d8e211c4a00b4819910b00b610c48228073212248048168084a40318c401687c50f861fc4371889b043e12ac1ce8261240d40b68188071205a406a822d04520623d0c02a5033a062015403a903324014866818807500aa19ac21180a71db6064c2ac901aa40f195402c84ab14ae0b241e191f2a4033d0c79051f386e6204c14d505989a6137c82c51c180ea1f622bdc5170af50fee18283fb14ad21f63dd887ca37f186c3a25185904a201c13c514185ae06ac09f41118222015210dc2dd043540c605390311db5416690a92e31fb5071632681c4a07310bc215912321d61c040c150378bd6458a81ac4250d113dde39382d4954f2a7c2618aa68a8321cc2a04f3f809210223ffc4410ffd2a3e326804f081d21262ac8422892f00bc04244158a6a1d0c3c485af02aa4814083850a83af186c3058744838b013c300405580aa41120aac5510a9616ba02aca8f2266029c76d8055084a10e421884372246442c8758049092a125c44b84090c521824324906d0a1a14cc6c39145005a3f2c80d82e3031603fc08ec11d043d01560538edb02aa01547bb80592122014c3e44155838a2a3c899815520da18c442484152216450432880a71db602143e287c3256221c43f886e31142226c10f867f04de1ba437791232292075c8488245217e0b748258fcb228a01148e08f3f0bfa43ac27d846f2429075e8a08a8f226619442558a5705220cfc16283df217d07160538edb206a105488580a71db6063c7c8901a82ab21240538edb038a3f2c0aa8f7700aa075c0428199096b093c85f41d782aa40dc7bb4155838a3f2c02382111092105488583ef151e44cc0538edb012e01d401280fd2492074481c9059010a1f0c37181d7096a14f40b88155203541660538edb00ae016480d909102e246fa81cc0a7032a3b6a0e2c415221640e40e28f76896b01d406f8423052219cc25a41c5808e0fbc1088075012e00940828e271c46492406f83d3038a4a1281cc0a701da3b6a81bc0a71db60154547913322821f0c371824121220a542554849882a442c0538edb005a00bc83690eb0c9a40dc24bc43f0fb510560538edb00b6450454791330ca238847128497004e0124023804521d641b47e5862f109219fc45092b1082a3d160c580849093029c76d805b10924ac497a4849951e44cc8a486e90c5e200c3fb8fd9113642fc13783df058a091414884b58956424224bc0a71db640c40538edb2072448c8c29141014e3b6c02d8a8f22661944424923b096a12cc20b9039224602947108e25092e3f2c0ca80850f8a21c43f8905921d61254926926504de0ed444d915520da174c326840e892f450454791330ca2029c76d805b1092105c29e923b096a12cc81c9123014a388471284970a6a47048759059107e1f2c04281871e8a15da8e0c453251d41663179058892f45040538edb00b62a3c8998651109248ec25a84b3082e40e45479133228a18b489180a51c42389424b889f10e24164875849508a6271629987ae892f2a3c89991450c5a4504328867f0dd21da48a490bf038a17f41ef84f70f52125c3ca4849a072448c04b80a71db6016c42487cb238202140cd818f032a081410390bf20363f2c0388103229217f41ef89c5139200928e0c0a71db64616016802f20da43ac8bbc64d08a61f6a8abc24f207e42fa366c6510dde12b436644558c7e11543ed5073809a4a3a3edc0490fb5416695d92150b7613fc82bc47f20ab215c43e504b85be412a829c07923ad414631c9214a09718dc10f504981e63c82547ca8f208b40cc790469b88d21a6a821c2cb066141060538edb00b23f4e1249090823b3f4c08e4a8f84b242fc81f91410492424432c80a71db60164129906d04b242fc54782311fae0a4414a901b20823dda547c0a71db600b440192b1010a)) (q (ReplayFast.packedGroup 6 0x35146c6805f052a00ec9bb538b8dca483a9c3c4491c1606e49c3881ca497012492553879a7e37dc21884291a0e373401e924b892a492a224cd3f1bee06e4224825b1bca341c9c3825b1a0e039e694919d01ce35129c4c42b24754e1e22a8dcd0856207269fcd3f01e2351281dc1bb037a084c03d80249a7f34fc81d5377a6ee483a81dd19d00e6368c0dc903b270b0aac070503b9bca197c033919d00d2341c21781b91c3212b481d80e09a7f34fc69484bf270a06f40dc80750562036a9c2c5ad036e166c0de80c3017a01242505383836e06f414180bc9a7f34fc07a8d06a6fb0a949be4d3f81d634fc6a253818ae615a494f537f8c5619fa9bec1bd037201cc0724d3f80d24672691cd3f1a46039c0758cfe9a47336c0778d229a7f337c68d80f51a7d4ad60dd81b725694dee67d842d26ea4da467f5379a6ea340a9b3c65f0c09115e322804308ae4d9a7a0c6311e811be634886f89207240c49781e512b129b60cc82dd14d94dbe229936ea3871994344502da3861b12385c63b205a1b1a0c1c70b0c76124c363861303054dde3728230a6b7012c9ad537599f610a467b5373a6e610dc21c8dc4a6e733fc2198cf6a6e3114c249936f8a62101a9b6c05b082d4dae3229366863f0c7c3ac53698c8a114c9b3c493081547960dd81bd23c946fe237850d05ae46fa9b2c63b0e16117c344536383760e0c1c481b902fa06140d3832ea6c306e440e535f86c20be2992c477086e48526bfcd7f009e010c6754d7f99ee01046bf489380ae062c99246b78ba20ecc44946af8d5e1adc313535da3420114989417582e205d4012535b85ee4cc29acc3ed07e212829abc5b5256d4d561e885eb02ee077a52ac6150c121d1235ad1a10bb20ee48aa8045081e295435a8794a6a70f440b281daa6a317ac0b381dc90ef12e43dd8876a69f17ac0b381dea6970f440b981daa6931924839860104f702e40e7427784f60da413b5347879a1e9a9a2d0d71d8a10ac87b5341884e10d474c533f886a10cc76b533da1c23ad421c90e8a67708e419947cf8ee21f3a99cc69308d94cde3999146a66b0ee43c852e38bb24b8a989c5d926254cce1cb92eca663192c114531d8bb24c728c3c12d0939205e1d88816890716d48248482903b20748c38c528f9f1f3c3c1532f804a187c236510b8692442a996c5cd22e54c76095931387724552980c3b9234212643c950918b964c0240ec81d21214bd638691e70941462e05281c6a267098446950918586321240ecb712266424497a8bb323162bf41d581cb0b9a12d48aa812b182231f4052810f263a30f4164839d067e1cdc173881d1036203446a8fdf190e1e6c98893130d3a0f2c9768bdaa63b0e7498a8c870d4a3f7c46b880d25da4c6615b8bdaa62b0eb43cd8308a6271e6c0d583e0a6230eb48d6530f874e0d7c1f0530d84c2035414d53098e6213fc947d28f11a9205e09581c68fc3035425dc29b102e12ea057c3a1015e1ce43f088db25cd4c163cd8791235a4c0e32191bfa37e1b1a980c79b23594bf62e08782a5f309848c247298e52142a97bc3a707c1207e461881ea5eb2a4c0f68b70a5e71dc464347eb8fd620523dec3ab07c1070e40787bd03854bc62d985f0a5df192c3238794a5db098413c52e78d5217043c252e3877246b296bc5c109054b5635a91f720614b161dc81ca86e30e5c1b8882f07ae0dbc1b6827905ce206c4054371901220641b852b788ce11fa952c5e70bfd0dc613c837105cd4a863219308a53b14d42bc528f90da1472943c23d24ed42468488b70a50b1dac2f88861118d41b61db906ca503088c17c523d8c8a18023e7c7cf11b122be4578780a46b08e4196522d8e724522848c1f3212148662d284a6a40f39bc23c51d18b9a1f7c8aa80450162047c0125149873e4522836c5cb20d947062e69154a32f22bc8225165898a454a8abc505021942468488c52a28b1efc464506d8f2e41b2848c3a9226642443cd918b22462bf2848d091226645141d4918b15fa072c2e69155021e04ac1d48309187a30441648c7d190e1ce41cf85bd067e4526173881b11aa1e028a2c3a90f3a32148c58c8715fa072c8ac84b50b9a31f463980a522aa1cc42de84df0d46043c3be88d511ae21b442b847f0b1a1472899c1f51905448e8d085d9051246b2885c7370ed543ae23384ba8d9f183436750bf89be418a848c1ed152541b635d91aca093236443085f0a08b16f441b504185e61d0a81fcd11031e35c281cc5e922d140ce337929ea06348143a24319828e0c623f4c5e502a2104c3f481d4a05b184c344501ba32e0b9a7f2d15d106d3f7e2de87310f013f76398881e9fa704e48aa4f218d522c6a76dc86d0a31149e29385ae9d1b1734967486385922092057c39d0b7602bc08c81c2902f205c4314e6f90562362713c8d50f721db2712c46d0b5d388602691de8d9f186c36146878a6a1d0a25ac5cd234911465dc8c8d015e2c2a211c5cd0399105603c91ce86130f241ac83e085b30b64184806700ca39ba184c2d91d1a018c73a42d980ae016402d8fe484e3067c93a411188a24a1a053c103034601147ea405580aa40c420a86872382442c053865f1fa5029e088901b00aa40c434391c1221610541248259014e424485f87c30dc622b2088c1111fba389c02a90310d0e47048858423082a03243678e211c4a) (q (ReplayFast.packedGroup 6 0xabc196829525590ca60c18d0308a2039a018c449084a060c68181bb037a00c4318862d19d6343c97491e08063112421281831a0600c4687832919fe10b467d87d5a5d24732228c7671a2e3724679432981ce00c4687864526e100c6224842501ce0ca466d83f50306340c1bd83890e5600c46bf804d009e338c21fc30105c619f40db81c115b100c63958449084a039c1948cdb07da060c6818e231a1619441bd838926f648f421f8cff0dde14cc671803108a20a1481e859b849e0bf2228cce3207633bc39581bb06f60e240de8ceb06020b8c4d3821f004a1fbc02980750dc62ee2224c1831a06388c685865101ce06ec0db81bd0b3633fc3778a4108a2343c316867f113e1fc43fa8cf707da191457d8ceb181e41840128449126225e43ea86c6981f1bbc328867f113a1b8c00480530d9a33ec81d807519de2ee634f8cde95f7060c68186ef0ca219fc44e86e3037606f48f0824f0482014c6798cef0d9a3f5c67d807919cd1fd60c18d030dde1944316867f113e21c407391411dfa33ac66d9035234511460c18d031a16194467f86ef1482114467b8efd2436336c44f88710fe22bec3fa8cea95f706dc0de935b008e338c062803908de48223fac1831a0618bc07386430076482495d91bf043d114607386430306340c685865119fe1bbc520853108a21fd2520c1831a06039c14285a31e8233aa3fac53103760dec0db8389037a41cc9748afb18f6338c8f08119022a303c9af8a9088a333fc68581b7088233ec2568bb916161f540db840f08a2012466d47d5893e02a466d459b81ce49fc2cd8289050a168c66d8ceb0fea1fdc3ea883d1a2e290468791db0f0e186c7ec873f0a6233da520c1831a06345c01981b90ec61da46898cf30fa649045208ce719c6061c17180ff1d0d40d6013804b20694186013804d043e0b8c67145a9892616a22cdd2b319c6166c6798d170306340c07381b90bfa0f7c3d48787103a343c229862d19ee00e48ba824f19d5166e0c18d0301ce06e43b48d0f1a2e17f4830859b10394ace0c18d0301ce490467987691a1e14d48308d16a4ff060c68180e70c521914323864319ee33ac687803b22ea338c3b48cf3248306ac68b8a41836e06e42fe8a40a28300ec8ba8ce3036e21c43f892bb2096087c286914119e5476e07386430f0e1b14361826f050a11bc2498ceb1c3233da8e1c55926c540d62bd8ce29bbb1d8c37d8d0e907720ec11845a999ee11bc24c8dcd006a336a2d1c1831a06039c1378289050a336c67580331135060e073863b0e1a168c33090350306039c38685a30cc21a448e18cfb049233bc03392411bb9060e07385a30cc21c3493f82b1238633ec2d180e70e1a198493f82ab19be12bc67f824919de019c14888490ffa094c67586910c76060c67b903523b5168e68592b30b46198c8e18cfb049233bc03380e70e1a18ec0de81b90d12109412c8cf30b5233fc2568ddd25960a44673807101c916a6073866326c9168e959824919de470c67d85a307060e242d481bd0372344c06e807119ce0cdc2af83170a7e311a959cd0b238633ec1248cef071a0e0c66f82af052a12dc5f352ad8616492e0e98b32a47f039c022892ea387039c386863b089a470a8edc03b10e21fc48288e2908de09bc6834e198c723862451c3311145468e0db81bd051a02f270cc03b1c31237603388dca2eb15ec17187b49b1b36343624fd9807618e482892bb08de14349634e29807618e49074e23a396039a70ec019247d386690a91a3241d382e6f281991bef4acc3fb4ddd8cbe45d26e2cdc5085610d46ee4dc59b8210bc6e24de58c723f626f0c18723b537363179214887f10fc9b54dc98f0e36d61ef87a09b47012424f80c49b1b1e1c68b4d6fa6fa337a153c6fd054d356e1448499018524be0db81bd125d351602692b4854f19b4153927e9a3703b40798d1a8b3715c42cd4d3f99b603a466f49c99bc210ac6e4492f851202f248ec91d03d207dc497491d923a07ac4e44959836e06e469f494d929a245410189589a7f34fc4a681ff122934fe0f381f3123934a614a84b7255a2ce2683c70d0c761b1a44cc1b703722ad22cdc1b9036e2902224c1bb037a187430f802481cf112469f8df71ab6341c6f2805b1a8a37340738d8d0076112421281b70372166c04288991a7e37dc2fe8e288b37039c6c684491a7e37dc22f8e0b1a0e37943298d451b9a18e401d842506f6166c3e292b110e21fc445092bb242a087c33f850d08de0b5c39b86e91c3a13dc3a185fd2359341e2248d3f088e37da073cd290082341c004804701cd34a669f8df7089234a46adc4611a0d34a607993831a51351669f8df708a6112669f8df7089200246d18dcd26c236d46a2807500d201c46f28d071ade10c470584550c7e479c9748d290c02356c70e82530052143407f818b1b1a047631b82e3023936d66d18dcd1a7e37dc92580e91a51368e0dc881d0892002400c8d3f1bee0e0c1c48da31a0e10dc2158e0b1bca199481d80790e2e096444a8db5065a38743b286891c4618343fc4da3889201bc6f2842904b6382a224c4491a5246740748d448fb319249b744498892382c69f8df70372492c6e687d9007a341c21b881c8fb311247058d3f1bee4e1c6f287d91c3219441f7924b1b9a18bc0dd81b7037a479405e903b004a0c0c1378da30422) (ReplayFast.packedGroup 6 0x1cfa9dac5090b5d4ad61d8813525691ede36a80d30f6d4ece17c864b05f94ec603c81808b1b214c435847b0b1a14623c2c3a304f24a343c2523587a248d27a0c2cb1e814e869d08cd0a75f0e8c7ef53ad814a469a13bc0ad0d5209da9d0d3a119393bee77d8392a75700fc09e53a98baa1ae43ca53a58b7e4e929d3c47319ed4e9608a8522a7470f348b153a1874633cc9468dc0a73f19bc3ac45458ea213fc0a88544a73b19c43ac539b85861e7a9cccb1901522f0a9cbc2f326254e5604f9050a7270afc3d35391875e4c4c179938ca71f016452b538d8bb246841448794a50f05a494353898c2e187436e5387879a0f829c1c37f07c13d462cf80b101453cc67a8830f1e614dfe2148eb6a6fb0b2c196537b89be11fa9bcc1df00e2458a9bbc3af026a02dc0e35375a4d2076a9b8c73f05f54dbe01e8090a6d7198c3ac536580d249a29b0c67d0de94d7e067814b1e794d5e28585aea6931b5465842eb85d60e4a99ac2cd07254cbe0358180a5fb00340c052f585821e7a91ac17324694b9e0c092e1859a040c17c52c787361e0295bc69d04f14ad611282f8a5670994368829aa55b0e04147412f825e0be23c9c6b90f2549fe0d381dea49719f437b482b905611f203fc16300fd49060ae9156a477133420984b8a2eb03648ba5209a5ae39bc7ec427b826a09ea8f2c81723c3458c04b9050a3bb1cfc17e51db824a04d401251d18156215c7e94a7b869a0d0c53d4fd98b821aa47ec51c382ea077a8dfc46b20a1468e1a18b5ca2eb035c012516f916a20ca8a0c6a5176933be166802498c33a1c63048878bae0ec4677888922aa221c2068125004911a6234846b04d9448e8aa9061039942461e083bd16b9418602280c0a0b307348aa804524c91d7630686090eb941460ef916300e2037a81ec049081d40ee00d8180a06b02741364bb98ba62ee27ecc0ad1fa7131c95b4dc18d5237027a0c3d107253bf616589309d0f0ec46774e238d46137c8af8dc89bbb16942504dc98d464bf26e0c0ad04f1368e23f8d8d9056203a6c3c12b0762073a6bfc3b122a935be38b92f48fd30f143f44d1389ca4162297c4270a5d00c621680309a1f1c3c6e44d0b8caa4dfa681c3f1265d1b3621686cc99ff10cc77e415380c6054a206c00b08192be63248af8812b18dc04a4cfb80b64e2243ac4c326ad100e2019374908b0edc891421b806e086a3b9c03b108906d60848874820306d408047218ee61c823e4c0730f9133de01d90509093019c424457b807215ea138c06b04e133ce1d192e699df174c7e947ff809a1ffa45bc3ef23b9019603288b699d70f348db48d187362342444c1b71111221e0dc88868a730eac0e5428d8c8e0a32176c2ed0a711146324845099cf0eb48484ce38bb24cd266fc45d25c1336e03d916e98f7013c81e4c75879a4d3a607c1cd26ba03025dcd155039a025c09b4afb846e49da57cc4070bae4d22520c3b523a1269e1d881ca92f317a43ce85fe8b23119c2dd8590926305941e8832c90ef458c40e47f587363f7a3d6c615205d19ee27c84a28cdb1b043c9428d808e0a34114449b8916126c2d745a980f611042ab916e847f08fc0ef45a38bc213fc43b85428a7304147bb44ab80b212aa228c04d0a7111260358103033e060221fc5fd0f3d100e21884371b81060e07381b7037a0a246d1409585c6087a013c0e7004e1c3c68b405d85ae1d0a018c0670d99009e02e81831a06039c013800926f600c430986090c9e0254316867b1a1e29046c6409580ba060c68180e7004e00249bd8cfb0062185c201809519fe303c68586691a26377468b440380a6193c3fe8843113e48ec20b867f0892342c25b86d519be08c40398cee804f017467d80310c12060c68180e703760dec1c481bd23ca009c201937508524784024804d092635fc66d8ce326de10fc68744038062009c02e8cfb0806193c04a87fd108648ec20b8449233a342c25b8cde889319b43348cef1a261d4482340958062184c30481831a06039c43887f10b52168c363402799fe017467d81831a0610b4201803123ca0254013440380ce01846b78cee812b06f40dc84ad095e342c04a8cde804f009c02e8cfb0062184c304864f0306340c07381b72476210c43887f10b461b1c2378dcd19ee35fc0268403080a18c410f8ce315f2046463a432990e2373204ac2ab01c90176018805d0cd6342c1c1866f1a2619cc677838d071201d403c8cdf055e339c19b8295062e2f4a02ec0310cde19cc8e180310cd60e0c3378d130ce60e24673833700ba467466f405d99de0c5c685838d070606e40648295055e492a018c1831a06388c6858449084a00c467b937326f20f941818cdf1b0e339c2288ceb041a00ec3fa893100ba10842ab83291a25017602e81831a06194407381b7037a002403d904f19de338c14a80ff04621ff43f887ad0b46025466d8499018924c62288449030600c49bc893100f6097a498ccf3006211240c193791a06109421085570ece344a3fac1831a06343c3fa876919e51fd6687803119ee1144675803b089210940c18d0326e64de41818cdf1b0e339c02e862f1c46342c32881bb036e0914677829504621ff43f8821f05ae0b8c67181ab027600248e64451849e11240c1803126f2340c9b98d8719ce10941818cdf1c46342c1c68383071206e4679824119de))))) (q (q (q (ReplayFast.packedGroup 6 0x88601d8220a7a700549e9544d874e509c1f051c3879a470aa25c79b0f214b1e46192c686d71cc42e0877109fe1774978888b111a21ac8ae85190f021df41b58471104d51261d687990f25231e19d83d690f321e446354478cca4a7a34dc6b10d351cee35e873b0f294a3e8228739251d4e361db938c8a8b178c2a2440d836e10320eac3c503a914161ad8504a88b0eac9c352418246490204ac0370129510e0168002a60b172c9824f2f80e23cba77fc0711dfd5106a20891503fa239aa20c1eb03e22382a18c559286150fe1d18780a87b006c09e543b8eae0cca0b0c12102c150e604c8392a83f18fca0f54378a620bf272ac0f901e23952a1acecd01da3dbaa19c07724e950c603c8420a85f004c00480bca07b127c81e542d9d2e10a474c542ba13610ac851542987661e52a13c37f06ea0beaa12c01b001a0302a11c107027950862ec8794880311941f684010c4d3d060dc8f40a3b7476c8aa541f809218020b0c50902c150762ec91a1012e303aa0dc63d0c820bea9abc63f0c012bfe2dc85b50b662bfa167c3b1026a01240e342cd859a0e2c1679356a833175c250534d8422084c12f423f8ce24d3411f4aaf81562aba0b0c2cd02c114b6021840a8a4f14b4293541790d61462a08c645080d40f6322903ca81f02b40548ab6a80b10849fdc6150a15207e398881ea7eb01c4039937c99df0ec40db918319de0e4a9f7c6150c121cfa9b8c211042e188c3089370992716dc2da85b319254ece17e872323bb4ecc8ee503b802640ea0eac5e302a207529ddc4d724954eb6310860f0e894a8667192a125c54e860f98b4e847b05a411e8332a733072c3a24e458c961d02612ce4527de3092722c733281d382e0178e0a9c0b174c0e640db8da6036c31346478c8e08a258bd0b11fd214fc8504ad7816e04a40e348d391a603dc07c8e4491a73c040798e9a903700f492647e380164eea3e7c00b0012037206dce1d003e036a39acad703fe301a2c4cb1703fe31a2173c33f218d0a5e39a87cf108a1cd43e7931326ba338c1dc81b70eea288c51388d31552047c14b8c6b03e62e54a0282c4852f2f0c39a87cf11a62aa498e8c27073a46840529313021e4b8c34e8ce30e560ee41848ccd18962e5416481b327f60adc5f8826125da033c8c28807101616243f188111036075414b830b05cd234e10281ed18d633345ca47cf8e6a2c640f381f903fe2e545548c6b079a0eb43c2c36307c11cd66678cd10f0a31ac0ff820503e60e6c58c8aa9172a1cd48ac91c5193a32f426f85c10d4642fc9a48bf107a64d3c65884f7198e119c2f08e0509fe1f3a39ac78518d607cc5ca8205155207fc58c8ccf19a2289c5e186a5058a32c49048c9d1e9a309c9fa873511a11e1615e939919a2333c5e186a511a614e465e85bd27421e1413082b717e14e8629c873119791e1666893a1275a1e12469caa903da2e5415b9399079a333c5e18cd117e2098497b8c2711a61ccca088c9ca7330af458c81f91552079c5ca83cd261e309c6689399056e333c5e186a50b8a2fc413087330f095016a0a83d3280a0bb40ed839304d601faa0ad313023e50149a9541381be076a9fad35328264fd2a03c5d70252501a282c15f0a09504e10b837705a222248ba52f786ba4bdaa08d1a7014a4efa8e1c5eb2385503e3988c1ca81b02948d0493192620a949a9477f8d4a1dfaa05c39505cd502635288d0a80f02e40e45405a6ba45d2a01c289058950061cd8782a7ff18dc90753fda79e4dba90ec66f243946fe2cf91bea7f70f14625477f8e661dfa9fcc46126554b4630a92d0a78f206417351418016006c0a04efba6264d740a04ccda5c6338c1dc8775036e0f349c391a126260d5c17682b7057a3bea64dc3c906ae0f825e0c5850f052efe5df8c9b17821a9c6664bbf977e1a8c8a04bbfa78e2efa336c3b70cd94fde1db8392a7eb08dc9f9c35b12610ffe2e784a907fe129a9f8c6490e891b4e00e801701b519e636986790de91dae3a8876a85ab0b541c948a78036005406f458b900a229a1ffc3ff09f10dce14d84bb1026162c1b953ef8e6e32ea431c3c310c540b69f7902d180d4fbe1a4833f18654fb6169832e85cb0b2417253eb889602429f4d34f0eb54f9e30c861f0db94f9600d800d017d056e00d80be82af1ce42de8117229100160ad800502ad47468e88bf0a7c70b441984735877a312a396c72d0e6a181a9f0c6650c4d47469a48ccea05b0d0c5fd4afb8e4629543ac450585a22bea281c2ab05890b56282850305a90a7e321902c853b474446b4233853e08ca14cc29d06de0a62916c5c5023248b29efc6090e814f7631e8740a7b74ea43d3539787664e5c1f053d998961d44663459b8b360c0297ed3cf25fa03029ebc631043d4f561cb8278a7a7002409e53d1809a0be29e7c01300120302112c01f002202f2097c225025d4f361d9873d0ba21e529e5c42519ed29ee9e58a7b18654f2e635834115514f2615d879ea78f1aa464c53c584a60bfa9e1c26b016649ba139c2730efd4f06352878498b7316c9048c569193190c3624821904223229dfc3a30d4a22fc946877ea77b01a492452778c8e1b12156c2ad24ed3c6e30986c49e0f05cc0b780249e073c0c78387691e353c0e3b287631e054eee00480dea72f4e5c67153b9879a478213dc5d7076209ea9dbc7232326) (ReplayFast.packedGroup 6 0x1f0c958921111423f6c3b486d51a16387a6aec02900563472696c7691c592a4621887691c02357470f845303321bac548449f8c9a013c08181a30a66103c0e28453093e1da4700449f8862359444e87691c5a1bbc07a8d0b1a5a127c70f4d658dc648448238fdb20ba0c14256818100e235226aac8410ece520c3268d538eee1dd46b84d378c9a21043bb87751ae209443b48d108a2319341f6825110821de42d583910b421664108851119fa4874690c7671a2914462888d211bce19d43878df09a431444420864d07da1de42d583910b421664108921d1a4219d438794789a431d9c02a451185b234dc4208d2128d2193c16c8d9d00b21d9c6f68d53113a1b8c2888a569aa7342c2128769038a14c46f54d21a8d21ba433a8d211bce1bac6f4866928e13486a34864d07da1de42d583910b421664108921d0cd61d9c71886eb00a9210616c88411b5a34846d78d3780f2156422091ce9a4334841298db29a4321046d694690c9e094467a8d9900b20b642188d531aaa36c46b2889d0dc64844118905d052234dc038926901ea34826b2cd0b1b6e19d43878dbe9aab10c43bc87751aaa342c6db82850e2249da6aac43100b222743718231052247c46dc88dd1a6e01c493480f31a41354e37486751b6e1bc46df8db119cb1dd421f48419b32094467a82d9108236bc32f842b04a636cc6a98db911ba34dc67280710856197c02c889d11421b8c9088f2b2562411c20b801b092e0c1429e81870301354e317825119ea10ac32f802f00b2354c33f883b113e227414888712422373491484c723e236c26a9c7750dd219d46db86f11b7e36c42fe87a5056e038a420c2d904a2210467a4ce5a4361ba437586751b6d210607c8f911b611816337875685b309443bb838507160cb412982d919ea36646d98d670caa18146de8ce51aa636b44208d55273e36ba420c77724361ba433a918d108236da6aac65500b2227445086e324224ac48238417029a125a6a9c25119ea094c6d98ce500b21de42d583910b42166410883ed0c9a51a490e86691b5e36e46a9889d242248a425680f31b6245dc6904d53a8d219a46dc85a104220fb42cc87790b560e44326921d1b5e013c1288cf504a636cc67287770eea35546dd8d53044639126aac6550c5a00c433f8db10dd64da46db4d5398f60df43ba838b26b614c49d94ce5886e10c46d68daf0cde51a2302c25105b233d46cc80591ace094c6d9837d07164af440192b10c0a33942128437086236b46d7947b18f650dc0e24ce58ec636ec9ad8d5300563d12302c25305b236cc6cc8d67257a1ff4438825119ea0afc14282831b6e34843028dad19ca10940e2853128bd33963158d991ace4af4371889d0e961954a43867f1aaa21063758db88c0b00a4315932485b3094c12882d919ca35946d08d6d00b21974985819310064ac46b98dcb005e0214212945d086a37d491c82d70c0a35ac99894648c0b00240258d591082181291cd30b1002208c1868775069e0f5470b87190f4135ce12987770eea19343b28e111ae314c439f4d6b84a60a0c6b4c0f31a4d35963b382d88ceb1de43ba86749aab1de491c4ce584a609443b38d048ff31de43ba86e90dd6342433ac28524ed0b66129838b070a0cb4128877705b219d49cf8d148ceb1ddc33a939f1b5119d602c86750cde384c6b986030326200c95884971bae355421281c50a62520a24bc437092d19d61f787790eee0844313864b0cea1fe4a4146758eee1fe470942d984a60e2c1c2832d04a21ddc33a946905b2522ca44945d0ec2518429e8ce51a3f10c421b8dc299cb09446728cfc85b30b643bb8d1f0eb2345268fcd691aca347a6b4c7770eb235ca6b2c30b0326359445686031bc535963bb880110064a5c95892c1010a14f401787611bad347e3bb94728ceb094416c825307160e14196864f0cea36846788d651b3a36a42188d1f0f8648449754d1f832610c407980851a3e00ac1418d5126b6518a33ac25105b2094c33a86691c2634546b98ded0862180c0c988032562355607980850ed234bc0158e3905064d6c6af467584a20b64129838b070a0cb433a8d55061633a46b6875b1ad610c4304864f0eee1dd429e8417108621c43b48d710e7e14c42868d690c5e4c1a6aac64f04a6094452b880110064a5c95888470eb614f4a488de31ad633f430281931aaa4b042128437291e370aa48c251082e109467284311ada517430281c50a663562672c42504a2341467484290c0a33e4672948f8a660712a46cddb08563462a45cd151bda10ac6eb548999e236742158d9aa90f36646b38daf117636f29b5c77726d5521629a873ea90352046de94838ed238e2a40c76728bd51fe3b38db0a8fb1d9c6d6547b8c9a1ffaa3ccdbf0ece390aa3bc559082951d6a3a842d0866370aa3acddf0852371aa39c7591b5151c63b38deca8df19ac373546d8c121d5aa35c6690dcd51a63bc877704220fb43268626a8cf192ca32c7651c21518e3b48da6a8c3194c32a8d9ca8bf1d8c6dd545d9bc6372c2158d049ba718bc3168dd2a8970eb4a25545b8bee0552a2cc13d261e050a45ec3ab038d20ee32a883a8fa3077c40e47b38bd20f340ef411b81fe063401b811b0fa21ecc37187f7117a087aa2bc38907060cb2a2ac6e51159514e0348090a46f197c91b54518cae1eaaa27c2e31f35)) (q (ReplayFast.packedGroup 6 0xd441e4832c846b130c241406580ca45f411a83ed1bb20fbc6f781b7037200640088903063a15b440e842b0122345a18ec3ed1bb206dc0dc8023002204f46b0851712ae24b40f28900846b0fb4032917d1bb20fbc6f7837b036e0e0c0dc8235063a06a40d58d1707c210ac48e857310390c761f68dd906f606dc1c481b907e60bf46b0853b06be145c49689c303d2255a11ac06522fa0dec3c883ed1bb20fcc11a8d610a76145c50a83018e66268a11ac3ed1bb20fbc6f781b70706008c00881a90346050c68b857108561f42032c38b06fa00ac0328235060200ac6cb83ed1bb60fcc6b1853b1abd0c060158d97035636fc16f89b2846b0c040d582fa80cb01943ba87311469019650d83ed1bb600ac6cb803b0c6a0df41c5806505ae0bec11a84250f6a2a4211ac9e507de37c41f68ddb0852523412e8e1680cb26cc0158d97041a0fb46ed863507de37c430e861707c6008c00c862105be36fc6db84250ac62a443ab8839107a390c37192110cb61c7c03288811af6060418e83051b56019c11a8fdb05221b5c3738e329b6f1dd46db873313c136de1f78df107da00640088091291936be1f883f31c7638f42d74dad911a17c24b0c9d103fe25024acc5cb0eea0fc41f9895892a32544506492992c224a2074c0e901da391a69fce5101e63b9a68dd19d1a3634fa6b9d1590d8925860f3895292a31b544a882b3132125660dc8d7292a327441f883f312b207cc2d785e912cd24ee00c801f01ba25444b081e712752546008801f017e369c351895103ce24926d4c967019e26426d3cf2301d23de24f8ca351b4e27c4354897c9b4f1a8c35289729b3b0b249164d9b879a40da6ccc7750f4135ce2f485ae9ad70f4c9a74d6584ea35926b4c59322a9240ea2089029acf19647eb4d6588ee25ca4d6ca150e6e26b26afc51705c6268a6aec77b0f3d35562e493589aa712b45064d2f835a02422a9c5531a5d354630b860f0d1134f621b937e9a6f0f4c0ef4d2f8c2e18843ab4d2d8bf217d48be4d2189a213744f44d1f9c3a037a68ec6090c261b1a63dc05718f53366318867e98f700b40c980848f070e8c35285b70f052ee61d58bb8985f40e49f4494d808620d248ec91d12992a4601d92ba94ef172ca2548cb895e12b46a44841a0a220720ccc2ab033120fe2588d3c896734443b184b290471dd438c8db48ff333946f847cb99ca38ca390c05910751c4e700876307f6380a23ac47513d1018603084af24511b6e465919f0ca61bc490d46cd89fe3e348bd46718e32339218fc7770ce20c7a355c7750f3d19d66728e2a8cd7385c325c7631c79181663c86d5190916462fe87750e261e7a2becd1f19fa10a467c457ba44a34042188dde8abb378c6e584271be9144634686eb0d5514063b38cf489670fec68a449f841e1c7c18b8607100a08d224bc7790cd61c1c36e402b848200aa21fc55b049f1ddc98d402b849e00aa1fdc77707f5105e3bb939e87f719bc2ab8756869f18bc21b930685b31d8c02a4285886e371a0ccc77928dd00ae129802b10820b643bc877704220a140cc83ef0c4e192c708834f0aba1d5a1a7c7651c250666129802b050a51a46d0884104a2378ca2e82f71c26519c0cc42f78eee1d5c3ac853d060a0c1a142c2850056094c6d082d90c2e18240cc866f0cd235a47078de304a2011c141822905ee350c46e8425085e51743ed8df485ef0a0c023837d0b320844038809723b649f20ccc02b04a636841428841070a0e2c1978e13061a4c2c400882303320b0c70b87190ebe37d43bb87750eca384439f856f0ada14c41fd84351b9506663bb87750eca385c70887a11c8a0bdc1ea82d71ab206641a743fb985e29dc1a18a7e860f47d491b4285805609441298d048203156c3ab40358ef21ddc1f793e08057210416c8251050a00ac678803519f1024e023828324c900d6128803519fa156469087770c0900d632a825108521d9c68a803524361da43fc8d110ab61b6c68640358c5e10a403387671a2a0f9432a820f19aa051c3b7889f113a228443886e3242208c452b841724520a4418283070a7a17849698d0d11ba12cc36b8ce1262e01c49348f2b0a0233740498035000e4aec90a85bb0b2221fc080857b0e410e4608181a3030100ae142884105b21ddc3ba82110ece1da421f864b0e7e391428682f707f600ac1c88437260e20e441f86e30f96125c2ad875b0eae0c14327866f271e367224bcda91abe01640cc849687231de42d583910b4216646eb8dc307de48721fdc62f0c56376c6e7870f0ce900ae218805b05b20a1442087670ed210fc3bb87751c8a0bdc11182d70c961cfc28683fb1aa2366c0158199257e4c1a1fdc43100b6194c20887670cee09442d0838507f6127c37482c30e3219fc3af8465113a15842b78f2f10ed127e33a849e87f7194c0a3876f28f2376c6b18cd90ab60fec3ad449f8b560df42cc87750f3e1e842f785fd0ac215b42b783d522aa1284061849f060a0d143ad857d1abe0704697449fa08e2004411819b069d10fe3bb87751ba638e471e8da70ab6233402c87571c5a19bc6f586cd1c021c6421f428590820a143268d5328c50a1669b851128d2193442082d90eee1dd46aa86690ab635c4a34864f06fa0e2c24f859b18f60afc14282831a5a35746b2818703322a4407a8d1c9acb10c402d808520ce) (ReplayFast.packedGroup 6 0x42ac3b3855300a90f8e16180e500461e7c25b437b8ed20f7c85540c580220fb400f92e3224a03141bd83e31e2d12de30e860f0d8e37b2201c011003e0304231861d0c1e0b0c36380e5080627c4250cf0f01e63b1a201c011003e030430e860f05861b1c0728023144e46842008201123110064fb80ad0402249478740e58046348451340658b42166430b80e50802117c2c88717112a0192200c4b701ca16643ba83f107da100420184a9044a0df42d083850b32008c51383ef00320fb48aa932b0afa1f440d1820711ed100620080e5096e1dd430e860f09da1b1433a44018942039425b837d0b420e142cc87750046289c00c83f107da007c34e84a9044a100427680dd040e45540ef81a3120e243435288ea88030fc41f684b70b321a74254822506fa0064200932b22a910061f680e50b421dd41f7857d12e2278435289dd0e32100225bc4a101ca12dc00c801f264d12de30e87750c1e1b2c4f88674894312842d083850b32008c5138011003e03048d29163122912861f780e5094212dc38c8df0896f0fbc3fc44a181ca128425b8ce51a9912de38c8d4c8943283418084b701ca1f2c1f68301096e3744276847508521c5c70744758b420e1443b44038c3a183c38886c481cb0c041f784031bfe377c0728d41096e2832072c0e507da1dd430e860f0b320fc425086c50c2e188400f847488071dd430e860f0b320fb41f880e509421b1430b8621003e283420184758576347a201c30111961b9a072c30107de1dd40118a270c3a183c00883ed003e1b2c06080e51bce386c6e78df91a5612b423a40e58022007c060802b0eea0fb407284d10006371c6b28d2487c709d44b940e5940e27a4354897480470c0430e860f07de008c3ce879b0bf217d42fe82bd0d8a35544f880e722fa379c70d8d531bf1008e18083ef004617dc2e685c90b96006400f82c308060af415b89f101be44348a18f7919d61892011c02307c6339c07284028dfb10b421c8ea68807187430782c3057a36ec363402387c6339c34e8a77075a25643ba80e50c1e18842f9917d07060f8499080230032100c2b9856708c205f437e8d4f11c1100e12c80190022207469783ef07da009c20189c88803007c1c28401057621021f1c2c307c51bf60fc81e711cd1b9e18083ef1bd220fc6ef440187de0fb41c2837d0afa09641f043e387c6039430b860f0032004431084010be6019439f856d112a0244373892103f223da373c3ef07da15f46ec917c88030f8c072861d0c1e17fc2d085e9126a1004361893a880324d4180861d0c1e3554362892912a2134c89543e38c2e183c31085690ade15cc3ab873f0d1201942f985e913b22072072c61d0c1e0eac8aa84010dce03946b986c281cb1bf41f185e70046256400c860f0c4229dc99087bd0792061430b876101c91bf630e860f0c420f2c15987bd0d8a4c8453b46e78756455425a860f0022188400f86e7080228bc00f801901be33ac4c88a0d1b521b541808f7e8dcf0f2c15987bd01824c846968d5488030b0420040e5943e0392312c4b712a6033c4c540e58032185c8e3801f01ca0c041f7914d222a409c7c18d29212910060db86e722fa17cc25a8011003e03042f485e712060eac8aa861707e218846b7840107b20f243b089a31bdd100600884b5003e0304312861d0c2e0fbc31083ed0f7a095c20089608dcf12d4008801f0b420b042ff84ef01810c0630e861727121b9c37e8a27107217341808daf0ef638b44d180649c5b1c149c443018602244c37e8a270bd227440f789669ba716f427f8117251d36be6d78a349b9b0f440ef4daf8dfa289c41c85cd2712007c83683b90dff1e5c3c9912286031bf451388390ade4cb49d68daf0dfe338c51a83011b5f1bf4513857313c90c0637e8a270ade20e499693ad0b9a1bfc1808d2d8be601960328dae8dff20e437e8a270b9a06dc9c483ef07da1bfc696837d0afa06a48aa43018dfa289c2b78839265a4eb41f783ed060243cc8978427222527661f68dd31b8606b46f749619b9a207241cd3891072258226ace2d13d213544ec4e2d898613244ea4e1fa90a0be237ed3890412274437e89f71c3e004400f87050582261c06084dd015a3c5a41cc61d0c2e1b9a1f9c3ed07e604b441c46e785761b9a37ed38907e20fb44ad8e1f0dfa506270fc7072711256e1008940926b24d44ad81e5120d37be6f78e1f227e1d9485d4e1f8ec61da48644defa18e453c3b3913c935b0c044d64925926a1a9c4924ded93e244926f5cce30a6a4c4a6ecc4031c29287e4db8751143d374e1f783ed21c24404214911e9b9b36dc6e1d33f267915f62be945c9b7b07d44b34dbb8c3a183c1f883ed044a128c25285d50d89245610081f5122936de1f783ed1b6e4d142148db988623aa26dbc3ef07da432c69e90f69ac3215c4474d5f8be23f944464c0f8d724b8a50ac4d1140d270e0db85d722f926ce1a883e092071e6497186bb289217641dc89029347183c31087411d0e1cfa4abc741266d24b639b917a923b17641dc92e30f261aec6074903803e303a36bc6d728563a72480c7990d764c42457c3b90e8122061dc81ce9073174c29d47b59b921a8c46b885708f91b5ea168431086e425a32dc7a7052d18d61cd88ae8ac70e7c8cb43e38eea06dc2ec917c86031cc4180437ba1c211dc78b431d8596))) (q (q (ReplayFast.packedGroup 6 0x5e424a8e09087201e20bcc5a1070a05e43e841998056365c01b87770eea087c04a82d724f238f20bcc14f00f60fec7218559245e192a0a7c0070b420e140d387d080f701ec0a781791f2235ea0bcc5a1070a051c3e8414f9c12032c68c814f1a62032c68c807b0056365c6ed863900760fec7218007048a09646d58e170cba05e423780ef2056353437781991c6505e61fd8e43000e09146d5865d04b2385c03d8ddb0ef21dd40bc84731c560a2436586430cd505e60158d970c7200ec3ba8e1918e240ac13786e90d4a1b24715414f81ea3822065c257000d01ee6ed800700f6385c21b82571a3101ee12c800680f3107c68c4007800e36fc03c936b1c861d943018e3c80f336fc015877706fa1dd41c58e170ed251e471e8759276e18242f6400780f201ec6f88cdb000e385c2ab9478800f01e403d8df10ce6001c1c2838b23de50c4198407b80f201ec1248e1680f736fc0158d97096e346401684310c6201ec6bd8c7b0f8a1fc42a9821e80f701e4195947880f30c146df802b1b2e12dc68c802d070a0e2c6d5832f065a360c6f890470ffa1fc48258e3d0aa6156c10f92ab0c62385a003cdbf0056365c25b8d19005a0e141c58007060a01ec0658dab065a05e403c8df1208e1ff43f8904b1c7a4aac2a993d71c2d032e11c800680f70e141c5832f00ee0cc2003cdbf096e34643bc87770b42169c003807b00ee37c46bd80cb1c86157c187853f187208eca4684311c3a18fc70b40cb8eee4e72003c0071c86032c20b8df08197001c7218dab1b7e1de432f80cb100621247eb82911af601c46a6829528d638ca065cdab0cbe001c7218dbf0056365c25b8d19005a1ddc41e80cb1c7a412c3f786e310923f5c6bd80710ab635343b082950cd238ca065c775276e4ba49b5850d1bb60d3c70b40079b56014c6df802b1b2e12dc68c802d0ef2490c3fe88030fe2211c8258e3d000e01c403c8d4d1be2032c46e905d1c66382412f87012489001e6df802b1b2e12dc68c802d1b56014c92187fd0fe2412c71e88032562200494b830d071e0e146bd8c7b0326032c6f880751a9a03bc7048007092e14f471982af000a0a540688bcc81974ba4a4640079af636ac029802b1b2e00b4106838f0b420e1403a8d4d03c603bc70484971c660abc14a898916662f3c0a780cb000d04063bb838507160cbc19686630201180e015877706fa1dd41c5863d1c3e4f722f6d27b0a6a0be22a9c02b1b2e1dd416b82df05ba38f43438d62896f154c12d8e17048e36ac25b8dbf0056365c1c2838b2656358c90187ef0dc6180c6bd81a5230200340218ddb085237c42218559065e06022a9c25b1c2e091c6d584b71b7e00ac6cb837d07160054004808700de01ac6f88d7b085222b46ed87fd25d21fc417d92031ac613262998140896f12dc264825b1c2d135601f806b033e0242264c02b1b2e36fc3bb837d0eea0e2c2648d6305f2480c3f786e30c061da46bd8e3d28f2156ca36927a899308ac6df85a1070a0e2c01f932b230201a40378d7b065a35340f18df106164b2c0688b58896f091c6d544038d92191425144019f0a396c0c48e7087e3003495343ed82564a02008c0110c2e188420081b707e2100c2b485cd265a4eb43ab83ed207217a44ac8a1f22fa26b471c43ed87da07cc4b344038806289a23bc731228d100e10483ec8803256c51380110ade15a41f68941143607a44b3903912b226dc50f8a350686207a1f9c86d10a90fc674380110c1e18840e588af07e5004600889d1040a244a1f7d313253a338a1f6c01113a10f8e2cc85a10bfd0dee93f93868603164c8284011857a0042072c69d10e9007e1e4801e80470d448f5401f86a2410a00cc1b50725004607282c3060200441d583630046289c3cf93871b79004629c83ab0032004400f91a10bb24c740608499275a1e52180c02312b6289a112c5b71abd03162db8065a0921e0a00cc0e50032031403280230c3a185c3078621003e08946dd85d70756270c8aa856b03460adc68f92cd0bd908960118a2707da0314180822507e2128c2c9801f122a0f3415d9050860300640728023144e0314a24806507e20fb42eb83ab2832270c2b8917322aa0dec18086170c421d6430787470046289c4d6912d03ea287c63a896686f70eac3878308860313444cf84d113f2043c26881f50b6628544a9928f0bd613fc4fe40e58046289c10389128033279416180191aa203946db4019818a0b0c00c8dbb265634d2072c023144e13242708a02818b008c51380c509aa0dec12d83ed01ca0f8c86c83ef21f20314763842b06010f8e30e8d0706f71874307837b05861b1a1bdc0e5018a0fbc1f690f921b2445c214830193aa25c4008801f01822522072c0c50046289c18080190022007c34e837b07c610040728db7056e03048c091a1122a0f34a0944018f321c6a1f1c2c313e10dee06286170c1e0b0c34440e592e2275435389dc818b0fbc1f680e50806119406282510005031630e860f05861b1c07283e3018a100c072837b0802261c008801f04ea0304786440186f603941808011003e100423b8275096d11de18083ed21b6004400f897308ee12de0608f1088030dec37582c312fa0f8c30e860f0d8e03940118a270022007c06091a108010dee30e860f05861b1c0728403222e039c1f1806506f644843c4917d07be) (ReplayFast.packedGroup 6 0x19c42bd4285800e01748e482a50ce2091c2bd847484cb13fc131c5bd251d092e021840882f300b402b8084820316841c287d080bb017412d810082ef05dc0bc8ba10d462e8a0bcc6a90d4a304a0bbcc15174a1a9c614410180ba00c40bb8cf50c060924688810126d61d9468a417780ba001c01882490b220404301936b02ee03e4700417782ee03e470141778eca03e46d8405d805600c4003824b04be16841c2805d0fa2341402e817902ee372c21a86711be905de1c2838b02ee37d40778d430b520a94451405d80ba156466d405d80ee084c0158d8b1a0a00b46d987751bc6016c0bc8263030e02143e288710fe2412c70882651b9618e402e930684cb00ac3bb837d0eea0e2c839864905f21d02131cdb302f23414132826282f319c40bc426580560df41c5828504ca41cc17d82f7809a1322132c02b1b1636cc1be838b05f20992142c02b1b1636cc1be92e1020609965368d5884c700446828de300b600ac6c585a1070a372c2be8e0b1ab2040c0798d27008a009404b8876849700c41258263048e00ac6c58db31b424834006803f008635646e58de50fde1b8c132932f0ab6384c9218067083a378a132cda1070a0e2c182832f208e360c6f142638056362c0188db306fa0e141c58d6d04c60b5c17d82f920e6372c123863900760cb46d08063043e1fbc3719243115a384c20b8de284c7092c0158d8b006236cc13182df05ba38446ac803f012200fc00a8fd484c7092c01882471ada36cc1c2838b065a3684185819114d1092e0d280070ce216841c281df0496098c6fa80f11a85098e6fa80690572499c07b8d26849700c400386710b420e143e8824b1b9635b40158d8b1b660df41c581a925860be46ac8e11006e0b741318de30056362c1238da128aa412a131cd6d1b660e141c584431c260cc41878bfe849735b46fa802b1b1636cc1be838507160fd40cc84430352384c19882f91ab20c3c16e84e517f908ee5af86a516c105de07680f31a86349c0bb8302845f024401f81ce845b125493241778c121f6a018c0071046001c01582f7006218c4315823b1a1e363a018c031000e091414282f7045a0c1c02c8305005608bc0bb889f113a22843f8921125620f7c131824b1b29098e02c802b082e1d6c29e92371b02092e016821f1bc202120bbc6550eea05da117c2f7000e09141428031060e19543ba822f113e05de0bb867e845f098c12582f7048a00c41838655041e08bc98b4263850a278a125c74f045908be003824504960a14018822d060e0c4418a83390ede1dd464383df18a60e6c1eb882d105e45741178bb305620afc5ed8c8504ca1b4466b8824845f098c3508bc1104908b601882f7050a001c122824b00561dd41168d911b4a0f7c32a805914ae1b8c3d0889d0dd23362116c03105ee0a14003802b0eea1944117805914ae08b43718003113a0f7c3778d0b0f421c3c6c7430781f2367a117c2451b3e03e4018422d8ca2295c371889d0eea33640bbc6e91b6900c6008825705ee0a140038245049600ac3b78d0119e234346768cd507be1954377863119b200c444f889d19fa21c43f886e311520c1c6708075063e029404b832b0002018c10f889b19d209bc6c18d15045a08bc61e829124ce0b140bb870f0842342430c93a71dfe012467c422d873a08b418a82c90db21a3c3469184865700ac676865519b2227c3f8831f00ea18c46c4883a863f00ac67687790b5616643ba8cdd0066087444d8d0904de1c3c20186c4860f0a5402f883a85ef096417b428584b20a1417bcdf504ae03e4682428584ae0bdc14f8285087210cc67c4285850a340217bc57b096610e4389429f8eee1dd43248d7084970f7c3828d98847700ac318862d1b250666a3a855c82f315ec6fa8d05085e378a02ec21f0a1a01720a7c737043d032e6558bed0daa332203cc60517b5001e003807904b2385a03dc6630ead01e603c80cb1a3101e6003807b063e36ac03c8df10ca600ac6cb85a1070a00b421882f70c1219a4719814f26da14f43ad83210fa1053e0158d970ef21dd442188470fe2228444d8cd904de1ba437586c51c5501ee03c8df1000e390c0658d19086201ec6bd88bb048a36aa03dc0791be2032c68c8431029e00ac6cb802d1c86194c318867707ce08343ba807b1b5608ec66c866b03321ba41828179208e0c1c71587fd100a1d343f88607190e1a8444d423b8862016c329889d0dc64844255936d245214f40698f2f1a99066603c8df1086200ac6cb802d0ca618c40cc8c3d0ea208ec9b69213241d08ee13786770cd610c40158d97005a194c31883e7041a1dd43a8874f26da210c42387f1262e228410f86a119b20b5c71586e9053d06663ba8c8682f300ac6cb87790eee1dd432188c90e7e09bc28685310ee6376a03dc245000d01e600883fb1c86001c3bc8777070a0e2c03d80791c2e199494d863f23ce35ec1258e1d0c4e358c12e8dab066e45840078d19062e18040c5856511e101e603d83fb1c8619dc0bc80791c1210e468c92c30cd501e603d802b1b2e18c403c8d6303321fcc45283fb1c86125c719832b092a08ec698432b8cee1f64335423b8056365c318846f092638ac13a851080f300ac6cb863100f616ac2cc87ff0a6619143d78e2b08de01e469884a704ea08743f988a50a22125c719407980f614cc3d787ff0c12)) (q (ReplayFast.packedGroup 6 0x95c32a86a309be388c3da906f21263b7401d8221040a016421b8df688ef0f742e691550c22188c3a084770d46266433a8349218e06ac32a44778c22188c3a09147040a180c0e5860487bb184431189b90d460f74743860e87bb184431189bf0e7e11da195c0db0c4a0b141ee861d0dbe181c4b586a50c22187c36286231c560cac307c95713290cae0078215002e007430787010655181e37386a50c0e183c10288e88c0f184431189690e82181c1a490c703e608144a188e90e270f4c2f4927e8dcf184430f86c50c4638ac0f982050dce1d048a386030ade1812373c00f042a005c00e860f06560f4c47146df8c3a036c338c2970c9708244e6436d86920e6c468920b06da406a30ec0db0e250f7606d86250c22187c362800f003a02f41ee87a90d9625ac48d86a5015226f426985fd1e1d0f7636586110c3e1b144b5891b0d4a02a479140db8c3a0f7406d82b70756007400b80df03c21b9c14b40db8c4a18741d483ab07ba0adc308861f0d8a003c00e80bd0c32188c06d864b1b4d18763fc86712306168415b861d003a41444b146718c3a06e44b1461d8ce21fe40e88017003a037410982150c3919c60e887f90c3e1864308862301b6263430f86190dbe033c0f38671230606dc49e46718ce235223fcc6230c22187c1e686190796036c1ed8625057a1b144b1898d019e3de435289828c1f0ec4095860f102d17561a48634864f17543ca4323864e0c8c1c947db8ca633ea3eccd6903bd1f4630d86c68f9713fc2f0846710511e26304840a8eff00248e747738b6e1ccc46188368edf0ee4a104761881618043afc491090a14942d74759801a00240c0428180560a02288c62b0a21185e2198d3c892f185c24b40238792008a030c42d00c11cee2ea873a844318e41104417891e105a225c44b0ff50c467a683108ea70eb49824389a0764bf219bc3b1066d0b361c482cc8e9f0e743bf474d8bc248ea3a3c3a31b8104be1b0812e8e371dd49fb47138c4a1e82338c6d514111896312867113991896312820914451bfe19d82c9281519c63128671144607d44b146e7840224f2312c01d0b961b9c1dc862520da1bfa380c3d311e51896380890f040a1892380c62507aa1b9c1dc86170e261c041e9938d05891c0631281f312c51896312879b1399189631289cc8da70bcc1b246258dce338c1dc8617096a19c41e583d90e26189438086d3128a07b447646d38c3e186436f86d3145649c450447138c22188c99693988e031864308800f002e1c04275868901224d32382c2af05891c0630f861119ce0af436346e78dce258c0f3893c8dcf1b64338c1b90eea19c236cc6cb139918963cb8624842f0d241a189928267084c10b821106720d341a4832f121e04cc4d746cb83fe24f2357c5bd0e624b1a099c37505f204cc9b841578592055a350c8830ea51a3e2ec88808d0f149424646758e662662301c6030b531ccc2d44673886640aa338c3cd075a460a334c1971cb10dbe46b88db101a1efc9ea836f07ad19564dc820511f1192e32581e712ba1a944a1464b926e1a9448b40e981d234fa316c3c112c5189e313862d1f5a10d47d1462d885610bc7d246279cbe39742138e608c4306cc2f286208c4b003c00e906d0f260302310c46720ad18769f382ae8c2f06dc3ba83b92305183e007801d017a3d24060460792d21ccc4bf460591de1ccc484460393521cdc50845ed86ea0cb22d4c7311341169e26290ea8b2302b40558acc89b717bc26d8aa71531136e26784db152902fe0098009017d00661e685e926f21ecc67581b90eea0eb4673879b07c20bbc00c457d82a20cfc3a883c522d915ee3b885bd0f6115761e991b689930f4c2644553a08a46ac978452f8756173421191550a031ecc2598cea899317a48db801103bd0a2e01680592716295a140c28105160e4a25bc42d09d2219491444b3812e011400844aba2c60dd40e644978b9617a41dc915508464d748db81df012e004223ac63902f248ac548447380ea473a21fce5528691076024903d081e19243ca44178d26026c236401180223f2a1fdc01117710e3e00891c2866f00448ed432b802233ba18fc0111e0d01fe008807e862b0044a0a43118022221a187c01122e90c1e0088a4082eb00440ba429f80221aba09bc011026d0a160089246828b00440a2423f8022189a012c011004906661f3945082034734309846c80bb1e7c14b405b8a6615e2018c65f00ce344c2978cd8800f001c018805d00b60404338819928ee06641c2838b065a105c11f829f050a380c2198dd6850b0a14219947e850b0a7ca3e423f83320e141c5832d082e52020ccc38b0af619dc0cc92c300860e148c0832d29021ddc11f87590eb618242b0921e847f1dd43cf82c30ebd040602d805d0cee00c4015837d0b420e142cc881d10ee1f449bc825f0202069490681cd001608fc15b80de847f45c453f81f915d1040601e902880b7091c018830f060e0a14003805d00b6040421f948080b74724338829f005616841c2881d26f208fc02d8d7d0ece365202dc3111b6234046ef8dc71aae016c705431181f2140468a430f860e0a14018802b06fa16841c2877507160c3c17d853527de0c440398876862316848e3881d22d24d542bc430f8062017414283070eea1a1c2d08385103a4de411f9480860f001c02e91c9048e) (q (ReplayFast.packedGroup 6 0x7e4485462390de213c30e84810ad215eca2481f907ca0f9c47a890509ca189230fc5bf090215a41f283eb0a36146408a872b14ee242a30ec61f08de12042b4857b11be247c311843d1096213443588b30c2224e4673861d0d3a492a308c3e507d61842311c57b0c3e247c26689268c3f172424085e70af6187c31184bf0bfe1e6c3ce89df09ca28a2311c61f09021724967810f065615a41f286230a3e1cac53b895f03da242a311c4810ad215ec434886f2372213c311879b13be10f4485462389020cac2e485e70bfe4c04502895f0bca188a30fc4810b924b3c0879159065615a41f283eb0b7a146c437886d109e235436586d90d8a10f40d9861e8db315ec40e46cb8902179c2bd84bf0bfe1e749d7897b09ca25ba362c43d11c91ad626389d68c97215c052847a89af1e745164481939e07a60f4848088770fac1f386c483d307a44fa864b0e8e1ad43078a332626043c21d8f4d0db110ee1f289b114161cdc21d84d70a3d1ad635a86d88c971b64325860f0d6b15bc50c464b8c9628b435a879714651ad66078a328c9707a44fa443b87ca0f9c33e84cb0875150600385ae88174a7c8e786090012102a1c7c3b50fbe02c48aa80b7071d12060ff893e83f70f941f590450e72488a0f4c1e907ca0fac1f48a2d03fe24fc2a08a190b7607ec4b281ef12224cb44d8860f0e6e28cc28c879725c64684437869d014a12020fdc54103fe24fc0f48a2d03f611bc2f48a19143a15ec1f2860f0af228cc996916926261ad44d889b50eb606ac1a48751213915062b786d88a5f14bc2a0443d87ca0f9c041843c83f715a448886cb0ac215ec1f283e707d2278c50c808309b216ec0fd860f087a24fc519884b0f2e192c97146cb83d228b226bc86b109512ce20394110c921e3223cc04300de02420f4c7010d9611e426b81e903de242a0f4c74708f21c0436584d703d219f41e0932d13560d243738a13238a260435384b322de1bda373c67d07ca0f9c2dd87410876213442a447983d21c043a3847909ae0f041f283e70cfa1b9c34e93cd13620e541a483d71066213c21d46e78e0207a41f287b51162214c37347b5a7761d1a23cc3e507d60f9c1f48a190cfa16ec21d884b10a621ac23c85190d3a1cac3b7477f88f20fcc28c47478af6278a373d40d08f91b2e1f283e90d9507a60f484d68c4b19f421d44d783fe24fc37391a1014a259424b83d307a21ba4237857b09ae189427a86e901c64c4c1ea8a0b131e26d436a8343215a4e440d5836489af0f944f1898f130a135c353839725da20ac40746e78dce28ca3a0c57b13be135c1f283e908f211ec35380a50fbe2602373c57b07ca0fa435185c10736372446b88570dce11e2386c77f08111c062bd86e789ae13144eb41e983d224fa325c69d0c951b2e1cd85c10d951b7e2e683b50fbe003c8aa457b8ae615ec36cc20512211b2e35192071b911b1629788730a8519d646b848190ae120230cc5c507ca0fac39885188af719d44e78a330af61864358c5c507ca0fac7ee8731244515ee2bd86558caa2592345c5e90b9a17fa33ac9cf0af62594338c79b075a0f343d983e1034e159c00c4655865624fa325c85308f118b682a847a8a431dc41f283eb07d216f439885208c4b189426384d313dd18964f384df1401188e1f383e901a212e230fc6070bca23f2307c3e507d61cc42de92230fe915ee2b9857b1221181e2de86068af7183c43581ef0af618641f289cf14ee1cac28f93a5021e3a3449f461d87ca29dc395851f021e3a344919449126518662b68a188af7159c2b6860f143a178c50c81b307d60fa42bd8a328c231cc42de85188c1f159c30785e50bc627ea307c8730c0a2872303c3e507d60fa43b887311db621fa302c3eb07ce052c2a146038e5629da2c0c3a7246508ce11982ae8a3f147c2c085228b5316a406980cf170116a65f280d116810a2e18b828a8a77121434591e88a5f0fa41f587b08a031ac410a447586860d1419f8a6a82b72d5c0fa8c32827b01140ad813c862717a418781de82f3197c31c802f08ea05e43e287c310e21fc4371921119ee38a410f904710924db467d85bb073a098416483130f951326249941089670e5c1eb4477877250721fdc2611fb236343a3413b804a04ec0a080b11c090f761da81cc801f003c259438f801e132219bc00f0a010cae007852e8023003c008431f801e0fea18ac00f071d00d600780348623003c19b430f801e0c7a03fc00f00fd0c1e0078314853f003c188423f801e0c3a0bac00f02e90886007829e826f003c09b4217801e0c1a0a2c00f02890856007823e804b003c012421380c64bfa108cb83161a07a462f41338b26077a06dc59d0a75008638a870d25c500761d98744802f4cf46e1911f086e3b3a007c0db0586192c51186251462003c48782051399003e007932d0db1003e007856f0b51003e31289cd0ad2003c00b856f142d005e2de86190c461d5c31686350266085a007c9cd0d9617a40dc86110c46036c30f8619004200742e6856f0ae615a4003850b0b5e003c2ff8715002e45540f082b91a3d005e0d581a92699003e0078017004200742778d0281b728ac06d86251461036e31280db0f42036c36c862501b60cac137861f0c22085410883b522b21b0c14786710c22187c36183dd07360294109821108ee0b5c743932d26e2) (ReplayFast.packedGroup 6 0x1141e88313012e46da297d313001e4682290c5d912011386006850a86f713849b040198bd20f341d6879b06f6006228dc5c909de25e2267d313023e46849ae8603016601fa25cc79b272d11f61cd906286630edc3368407282219243c7413382660804198443d8daa0f1c98643e5879a17ac1f28d9a83c717ac0ba81e2846b45fc37f41e9877208d457c81e90d1d02e605980b9004910ee31e863b0edd0fae0e58375269d0fa604d8174846b0134839923d0edd07a681e876e826707a45128133046a16fa1f3c5eb1b360f348d0931307cb003c0ef4235846a081c488423598ea07d44b24133826628720fdc5df0469073e2848171024a4ae20a3c4cf0be104ce49f833108fa12e40998147262617741f283eb021e04b429089eb0a3621ac44683e70be1051e23e84b90bba04cc1f283e909ba16d48d080a50a5d04ce09981fb028e073c2ee861d07ca0fa410489bb09ba17c4241888d12da214c1da918b08f5073e0a381fb026618740f489ed03d2271c21e8a0f0ba6073c21d86a9238a25da21dc3e507d219d4a0041cf83d2029405681cf076a25da0a3c1fb026618740f483e507d222f4052814713da10ec308847a887707a429c8607141d051e0fd88bd0a7204cc30e8771087618742a1814707cf13444f34147828e07d44a74147a59e164c1f383e909ae0f348b181470192168c4f345438bba22f405283e507d2189221dc5dd014a0f941f583e707d227ac26e847b10a2217c41385430366051c2bd41fb826618741f283e9021e04b409585c30c1e029421d85dd03f627ac312c4dd0a5d187e4298dac83f710ec2ee861d07ca0fac28d886b111a07ec2f884dd133510ee0f48a0f13da10ec308c4c713fd170e095812d03d21844096812b0b86043c30e861f0412270230fc5dd07ca0fac28d886b111a13742f8460f825604b4099860f0b8727ac2e1899a8c1f04ac09681e90c1e18463088a0e8c1f46942c9812d09ba183c0fa836b12a9183e1e681a303bd04ce0f483e507d60f9c4f98a2109ba17742da860f021e04b4509851b087621a405280ad10be26042a183b5028e08240fa81cd139604cc4af460f83d2288430f88bd0c1d187e0f48a210b6a177426e83e507d60f9c1f480a508f6214442f8543028e08240fa89cb09ae257a30ec1e90b6e17044f6452183d2148450785bb13d918462e189a48c0f215443686108c0b01fc26b45218b6616d44f544b988fa148419881f5097214e419886050412252a302c53903d20f941f381cb280e461c1bb83750166490403f802503b601d403487a321aa3b0c24a80f9220112e650c83310bba181430385b70bba175c1f283eb07ce0fa47a694070412170c4cb8947259e469408780b309722672303c95f1426181c307c2091395181ea0385b30bae0f941f583e707d24b3c8d2810f0166281425cc51b00fe134443492cd2372032425c460583ea0cc2301c3d3047e076a2e1c5bd03f5148623e85c3289214e4989810f066217741f283eb143216cc28d886b111a148497845c383d228942dfc209139d11f623e89108af7135c4aa452f8a5e17c2099c3cd026514be6b0847a8a43139c2688a0088a304dc24e441d8f4a0a5a207c3b90bb21074347804d08a2103c322876e8a330c3c22444d7879a04cc9674481a33617c223ec1e9040e289221ec1e90c1e271a198ca2503d310f450e833108fa181c24081e90af60f9c1f489e3127e19541d58a0b01a21fa42d189b502960c24488443b87ca0fac1f485c28663187426b85e308760cc40a589108663120426b85e3087605444da83c9028e07a42df81b108fa0d64184931506ee28cc2978330887707a42df81b109020f941f583e70a8610ec439877110d628cc301851889af2594303848103d20f9c1f48ceb0f6603240a385a3141511f6303852109021e6c0f4857b13c628cc49f84d71fba181423e4521890207a40df85cd259e043c30f861d0caa06cc2f185208c3f12043cd8a328c0f12042bd860713c6139426b46078af6278c25f848103d2187c2ff85db0bd2282c4b284cb098206cc51689f52892181c519461f8b921ac2297c7710e9614ba302d15d109507a60f489cf0c0a286449f81f90ade2442297c3eb07ce14ba302c61d143206fc2bd85391d0e187c3cd84d71466195448889e313620d2c33e87330bc6181443c876c8c3f3a1c29c85cd259e06fc21e857b07ca0f9c29a8deb0a66195448889b11466052c3998ff9082a434230ec43d143918663cd866c8b8716ec23d83f30a3511f61f283e70c4910f624085690ac20f9430e86b50c9611f44f588fb087a212c435861113e6187c6c28a7712464b3c395810f0a3d11f632586b5090215a42b083e507d2186447f843d1096214c2e1892b096a029423d847d0b821a746738a128b870f941f480ab0b8611ea30cc6b509020f941f586c50b761b2c437851b021e3a3436c86190c3d1b6630889388d97192c35a84810ad20f941f4884f10ae10f423d80a5015612d446f464b8d6a187424085690ac215ec1f283e913a623d44ed85bb0d8a277c0fc8611123e21bc32584b48d8b16ec24083e507d60fa46738a770d3a1cac3bf46b58af6187436286b513a51b1630e86b189b213344f3461d8ac218742b488ff09021ac4495832b03da2552358c1f911fd188e2f3879d09de17fa30ec61d0d62187430f85690c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d5418d83b522b204ec1e9826722c6077c06b852f02ea02dc9bb81c707ba012c2cc828f07260ad4367920082770c6c17385eb07ce0f340ef81711b3631d42f7813b07da0cf209dc3cd26f20ed406f91e1001604ec45e46bf8daa2a821f6c5eb079a077c0b8937903724ddc14291e1234a22f42cc82e8867b4bd4a2240a38162028c2cb83dc82af0cf40ab42e7841249549a7837f06360fac9aa85eb041217bc173939306c20ce41049159076a1afc15f8743181630dc1648c9318c631bc6368c590d4645248a3810f2806071a173c3ed0bde0afc3d386bf0e86302c61b8c6305cd1c9e1a490c68d7f06e42ec91a125c6338c20b86bf20610fb61da83ec86370c6c36cc20904022bda18dcc7525110a3616a881f0f36067c32a8cc6833f207c16182d5104e338c40f85d92622190c407853922e61d1452a91a5051a0eb4989811f033e1d1c4269303260202e48c88573035606a434483e104be0f2c03986d901961c9c18d484d85aa209c422407b85a601ea420d12301320e4c3e8c2ed24021dbc30687d0904f0b5440f879b033e1d1e3a38cc6901f067c5c881ed15491c9e07c8e528bab005400481408637032c0718f6a833f0b542ec881f075a0f3496791a526ba209c2ed819f099e1ac41838603279e0e420cfc8270636207c19582d50bb20f3496785d5234a032c07187270026025c059937509ee067c420472785aa176440f91a526ba209c8b98727101e0c6c1e692cf01c6032c1d685db0396061c19585d500fe0094966807500e601a42ba81ab02f1203e998828d0edd05e6212825f08be11646fe8dfb21b6403487d90851d9205e40014727903e0b543ba85d9079a4b3c9ae83ad104e176c0e59173234a06dc058884500fe203c96683df271a4b940398a551eee1c9ca1d48419ed603b47644827903e0cac312480f804a040c082937504ce1c6a18dc2d50bb2207c8d292cf079a06dc1d6877528921e64480891d08ee4f3c1f08099259a0e4c18d91e28bab17544078cc4903f207c4208c66903f209c40f82d52342213c059884d10a31e5c48e484d85aa207c428884c909f0b5440f88511096213c1624851904e0b5440f9159234202c46338205271a211498985e90372172c3ba8787154a231408f846d240a16bc962850a806300ec31c8030909f41b41f7931308ee068c94a484d858a212e1e98496907302dc012480f89a6329a3fcc0ad0d4e09e23ecc6d525051f162ef80d30f571b542d3477f83ea080455e474783ea2e42358c3d304ce0ed43fd85db0c0608fc03f8f5122c5176e0ae811f0fb10ea68bf940a85ab332c35882d505760ea224fc60d20bd0ea6664849f0bb61ac43a382d50ae60acc1d442d58e8e176c358877f05aa146c3d542d58e8e0b543d5c1e717210b562ed8747093e0b54664857307532ef463f88850cfa1a94272915e85ab127c2ed86b10efe15cc003903919d60f343a383a90f8a0b546118c470f56367465c42d5a07217a40dc85c920a2027c04e82d50b5d1f162f485c919d615bc1d483cd0372414404f809d059a0e4a3bfc7f9057a1ac23a3c6b1056e176c3588747162a176c24f86b10a724cb43a1932d0a72203c07086d91f021e7407180cb1ef51d1e1958b148d63319c0ff8c67093e176c3588747108217a41e9916303be035c03f940716291d1e3bf8747162a4cb442591c510721f123bfc77f071e2c52425c1f316fa2dcc9048b28853b0e942e286a3053a3722358cc6703fe319c2ed849f162a1ac4420c1f317211f160f987c48d634cb435885e9207220fc42085bd1971210640786350b7e0d0c5fc483f8396461c41dc37523c120e62de85c1192120ae1fb847a904f319c0ff8b1490470d0c90b46078d1615cc27a45db998e080458a81f51722127c40f83d50bb61ebc303481f998e0824633480f98461ce465c47fb876a2b5a3e2c5bf16991f0e1d587fa8eff32ac5de9209192d176e63385db198d1876442928d117d176e10085db1629001694b80048bb707d424f85390f86176c59e8b29170a0e8c1308fdf0efe235c8d3880d014a22fc1618b8e8bb707d43e1849f0a720f343fc91a71e9a47842ed861d0f891fee8b4878f26a51fe65de8c9722662fb23f4c36328891f2e05c91a68f872e4424f85390f8632ac26885df0f8b308c2a98cb88f8704a440b812b0c0b02c430247b589ca492a3d7c5d7234e501c96780b3023e01fc30147ab988e0cfc611458f8b1e47ca36cc6d9167a034c5be478f8b2641623bfcb3d16e644cc5944129825202dc45e476d868a3fb224fc49f15491d2e3bb91ec8e8f0f045c8438f8b9a0e3a270c4e10c01127e10286b4826704cc24f472d82661cb23a0c1330f55166e165859a8dcf0ed4189436781a61b541b346b5954a1ad437347018d464dea373c1f916290d9e35184df20c61bcc1b4836722cd1ad635a86e68c0f325c65592090c0d1b9e0f68b908db3033c0688be08d973cfc3d791988d6b1ad431246c587620c4a35ac32b18cd1ac61df8bec8ceb08fc9e1465584022c52312c625198d192e2ef8a9c8c93469c444812701660c3c3014625840e2a922eac4d10ba918762688caa8c23177c655460f83ea081c529460785662ef22eac4e71951174e16589308b870d0c86445bf8e6617522d1cef1072515ee1a485628a87007ca19802287df17a43cb929107dd0c4e2e6842322aa) (ReplayFast.packedGroup 6 0x15842f385cd0576159c2ff881d0d9612fc0708e8d021e12d405285cd036e24745508aa304d211e40d985e508ce13042dd8d391a7618b442a84fd10da16bc28f84170e62339c55642198bce08641b44133a3fa2a6c14d85610b9a0a6c2f38aab15462a84233813307df17fc10cc56709e904ce2dd84b5014a1e6c55686a30e620864099429b95360a6c1f983d507de1ad423e8ceb058215b40648aa114ca2a4c233874d10ba3f6223ec4bb23f90fbe1f7801915590fbe25d847d07dd12ee14d83f305762a84533857f09762ab22bfc79d1bd50fce54d829b07e60aec5508a6709770fec1608a6487e70fcc556847d803247f21f9c19f1d1a043c25a80a515462ab455085bb19ce29dc34e872b1fa60fcc8bd429b95360a6c23e429d853a2a8223ecaad057a299415b913314cd11ee364901c87df29640f38a4485372a6c00c91fd0f36211425a8a7719ce190c3cd85cb075a448c36380990d22248c14d8aaa86d3172c3cd85fe8537247453285eb14cd09de27f886481f72a3407d8aa91536496c13b836924ba3a1c2e0839b14e60d2441b88db0f7e485c14d891f14c90da692d827724ba170455183690e62207c9aa8a7d077a0d0c31a43698b9a170455187310fea2354436917b021e46648aa8d7f014a0ed45398a6506921aa41b74277a4ba17a40dc8aad24b61dd42e5879720da4d748d083ef0bfe11dc8fb8555252903ee54d8a8d155203ec555892904ee0a6e92d838f14cd09de494829101c6137c35f847d077e2a8492d8aad08ce034c3ef83b5014a0c4c53e834304ee207c37b921706d20e5414d84bb14e6204c2bf8e8710a611ec2b384788def20cc45a91650cfa159c54942778a7a1d443ad90c127220d9210cce6f0ef903ee5548929121a03ec54c8a6124122a7a07dc90d01f629744158a8081f72a6c4868a650736372446b88b5101a1f34351892b14ce157426f80c90dee19dc056827706de03ec10c833900fa0a9412f492b85220b12486caad151a0b14425925a90571dec48644c18b76119c260882a9253296c479c1f3151917ae0fe8aa0898b17ac47941fd898a17940fe492791920062492c37904d6448a491c3cb07c2416412282ae924328e4542811914d5247e9048aa0923b0cac52d47738ea21dca48dc4d1191124663cc8ccc86a70d4c9be491786a23bda481c26b1205245693693e302811db63a8876c92270d1c2f84911a6ba49b4989490f8ea22d8a3ddc14d02962d8a308c5dd0c2107c63dd817191fe081c0f8890f02e224441009209148e4d745564911840e2a82487c0d714c9243654192091515242e35384f7224924262ef8c5e920f2cb43548b96846f08dc12f4903879e48ca47ece27106d1f869e3888c83e307c43ddc207153507c60f885a7840e299a0f8d25703e2081c47f83e7155a035c47e41fd84c20f1c23386d50fc107c6481925723fe07f40f88ac51b3603245868b1d0bbe1b542d387bb111e2c34261c4c30bbe16d42f84905840e07d452449038586495a47fc20702d523f68998a6491f71a9c79047958d52334a380c26127811b6e0568aae85eb0bd423645818d461a9c597447995260fdc55142f58d320e4a099c5c10e01018e031813285d70bd417542dd8792160208dc2dd0235111622284788ce70d743a1436f872e0dba32ec62f0ce504ce32e8132823b0d143b54037806e047235dc4270db50a7e0db829e876f0edc35d879491f30efc1e08b4491ef177c59c48f5822a3012479c17503bd23c61cb921687db1fd48d583ec91df2f143518bc691db2ebc8998c588d1f08a402580470d1d23ae1e489b2887710ec344428b8cba0a2a474cecf2026062c7df44198cbe1062473c763225d23961e4874a91c70b7ca2748e18ece1da489648df8e6e2e2a46ec59325b9141e283849a91a318348c948cb8b7216cc58942699196033c13448cb9706034c5a248c98fc60c561e685eb0372077c18a809f0aa922fe3048ef4917706ec8e948b394ce033c0698a4e84d303445f340a384d2028a450c8b311422d9a459c0d101a62cd2457c5951bb922a695491a8914716dc2dc8af49143033c5ea489b8e66308244ac4d109c6139c63b48878086477a441c765226122060dd93b490ff02ec36084a490f30ed48aa4877819e03445ef46b38d6621be0eb876e88eb21dc23a886e90ef11d41a6834914d121be53a834b17ed21a66318c090e6230121eec83907b92196398851c901f139c40742eb80560baa42bd3450c2e36e48654509816214221a0c34114fa0cec539484f89c6134463c480f89ba327a1a3c4d1101d0d061a0834717fd142605b81748037006c2848e24907302c441c41618b660582426c5b70b6a3282413c06f27d5203e26e8c8e8e8f02448c0806903b90a161c09379050905c62f583d322c6077c0b8823e8d9f134426e8c5482c316d464a40d78402058406b833d83ea2b1218dc5ef1ab905860b082b30635058618d80d7040e07d419e816114b505ae0fa8a5a82c34ddc095835f02c2205c058802502d6021c0d7433d83ea081c06b8a5b03ea0c6c8ac80d7067a14845bd853903ea2e340fa8b9903ea2d140fa813b17050cf60fa80d7173607d48ac80d716f60c6c06b853903ea2d545c6833d17050fb62ef84c325e10cf62ef84c30aa50c6e06b82e783ea071e1048b6e827713742ef87c510b64bc206bc1b90bd6)) (q (ReplayFast.packedGroup 6 0x1474135872b07260c6e671876f0e1e1f42131c5b303c605c42eb820904c614f463a934f26aa0c6c4848baf18be0dd461b8737073a13448aa82c9067e17c408787e084c708240f185d70b6605c40cf861109fe133c09487730dfe4b3c0878263196e24b426884808ee705c426781290b664c4c0878773111a17c427384d1196a512462f477390d624b2267c7af099e302c37fcc6f0ee6317a347cbe70ee62fd2241cbbb067631121fdd19b1259039642980e4867709841ca833b07f623c437f882f0e56202495b876e85cf1cdc173431b981631d461141e3905608040f186d918ea2c520f1c8a306362bfc0b885ef0a7a1b6458381e326a60d640b2848283c717740b8868f0252030c29e875b0ed616440f187991e51228e15b86d890ab319463a8cb88ed71d44573431b9196080418d406589ce019218dcb130db21dac18d477389a2154a3b5cc7528920b542ee81710d1f2b7458f86910aa50c6e36c8c75162a1b6418d816506b24d4c63a81710bde16e615b84838fc6229c0a1882486371b6415b812903c7177442a81e309ce1cdc19f875125090b9e19f876a839f0cfc3b9417182e216e42d985b505ce0c6c0e784831d0e081c0fa8a50890705c42dc85b30b6a0b9c18d81cf23f10c6e1038a3d1d0e2a5a0e7c2e7039e3a1c94441cf85ce05c446582d70c4a073c69942e782e216e42d882d722e607d4173812915890b9e0b885b122e616d42dc8b0706360adc0b885b122e608242f782e6863705c42d8917311950b9e34788a282e305c492b831b05ae0b9c15c8128863705c416281710bde1e9c18d931d1e9a1b2417383d3269e203c27b8611224a08246378c5909062082173c17105cd0c6e36c817191860c6c0b883a70f7e3a1c69948c382e24a2218dc8ff02e30e9c16b835f118605c4094938705760c6a415c201162505c64328f4d11861dec0fa82d7056e05c42ee8b311056244a461c35f05ae17bc461931d119204a49e494449193230c0fa931d1735230e16b8865056e04a2432c1f504052176467854490b3230ca1f424184820cba40cc3b106c220640158ef690ab0804573482b911a45745cd92d716f520661b083b10596141440c9287256a0092412c575011e06ba410c8ef176d1b6e36d940f164920660de89028837506446e841a8fd7205c7a69425279e06121e2c3c514f91b76016821e881b454436e43118bae103418845958b2a48623e1d13f221214fc80c477f84860bea35bd013216606347df427b8d021a1410a41e384022c720e7c3d3039e09ec11f93c303c5189609488fe81ab035423c460f874e23aa115cb890f062c9a0b8c12902e2183c16a931d0efd05c611581f5025205c406b81eb173644cc598417188de05c498e8202845707d4094822b16f63d3410143ed97061b545cc422b825207da101c201158907de1038a5a83d72f2c115812903d607dc3128f4d0a7207d459b8b3b09ba0dac59e88f701ae120c59041f783d608ac09486b703ee080c55889a71e9a2cec59b83ed16711ade0fa8b3483d708ac09481eb17e918960fa8201156107ae5a281eb263a2b42115c90502530824094822b17962f6410087eb15a1169e4538624845704a42d3413b8c2a4f7a094c22b1042206435b822b105645648e28c1b1856305c09d8c20814704a4051807f259903162ee8ac715b22b6c27380c48d6f08ac412882b104208ac40c83cd037217bc1d587e90f3e1dd498985d908fa4d748d083df0d6e1f0c42046b7879a206411586b701c60eac2ed853918ea061c2f780b3017201fc28c92cd00e601d42ba817918361b5461548378c12471a415c2c3104902ae05580a9174120961158209181520861008adc903308ac1038a728d6f139c35b48158fc6514a28cc51910274d9496647e580e64d2a312c09d004908ae312820904021f941e68c7506be4c3c14685dd0fd60b0c58e82bd159a2c3426880d30daa203440a822a901b218442c915b0be108ae9418299078608ac77e8ae68fd70f348b9859323c91f9ea0b88728fcb2bdc98e83b11e9a072c6378c5918ca1374899836b175e035c16a47cd81f203c477292af1f05189610082090bde189492a8207148e3a1c1f385768e7b1b5462f4625a4aa081c1d385ef148e2ab439e86250f7f0f940f8473d9d0e2a8c2db873d153613741b5473d9d0e2a8c39891590bae29946bf943f021e4c221f2c5d7259e0f940e646f78ea2313a365c3430d5d192e2ee864a8d7f32dc36a8cd28d6f134460c46af8ea21aba35ac4e709a22c2a348c4d116191a3e1d9873d27b61ada172c7e324c909ce164839d105e09cc40c82e48afb15f4410876a84e71dc4416882f104a4574139462d82be4f8a086c377021917b60068009030917ae61290c68bcb040c91845c187020e1c1ad832c8aff13fc9a185448a3f512463544fd86ee17b2091c2d10246455a260c4c10336064473d44c19d3e063c7f544bba6922fc2253c4a5094e1014235802483ab035436a81d50fd64a0a23ec3b90bb24bbc34744798a8a1f9c0ea441794aa4bea1fdc819105e23c21f9c7e503a90a6e2dd8da284330d2490b41338bb245cc96292e32606338a07dcaa901f62a6c099821905360b0414e8a6515422ab41fd82bb14cd0a7667587750576172c464421995360a6c099832b0432291c14e8aaa843308645564133953647f414d81330f3a) (ReplayFast.packedGroup 6 0x8dc5518127026e08ac30180d9089210fc24c87d70edd08ae5508aab14ce038c36a83c31c5e0dca072c4c3040e05e41158a9b154216d42ee853d2342029498985ef0be215dc29a888d01ca1dba0bcc2bd00c903262ee853d09864c4c087935d234207d4103827d0b3a45640598aab14b605c423e830f09ce29cc9668aa1046e032455185b3026e299c07185190fca01d436a880d11720dec549835702f109f626185dd23420294103827d04562aac54d85b5154217c4445888d2372214c3e2887514ce1a9c2e7427d8a7a4c4c08783b9234206dc0fa80650a724c7408f8359107209f49c6816911ca29543ab83330fca2e34253823716a9130e0fa820718da2a345b780650d62167462f8bd918b2130c42d87c48b9f0acc53245b387561922114cc750451154e2ee85528a47148c558437986f249ba2ced15900c9163e083814084f70b4c13d457d86b618b441c8169267507c60f880d700c914ee1b682d48a47034c55c451d85820192271c76b1629136ea17936e89a33dbc79a853f1ec5133e035817c894f139c26e8b7686e7034c130858f06e51246490847f11e912063a88c3683b7473c20a807503b511fe089811715dd10163b887391f1d0ffe1fb881c87f7164c0e643ed8d2a21ba1f5d251154906ee0dd812914950f961a18bfe86db17746af4347856601920a3c5bd028d0cee1aa85d28633173c25342778b7a09da18ac73306d9073e1ca81ce862304ac40c42e39d0e0c42115c4db01f508a61d587be84330e5410c420387560f920f5c1eb179106ee16b862482bf124429d4143862a366a00dc1bb0035046e229876081b72b44062c6d5161901960fa815f00ca031429c820280cb07d408d81f500ca03145c6406580ca0b0c0af406583ea057c11582e3045216cc062817106320e8c0a188d910c2036c032833b0bba09942a9810f09ba4b3c2eb8b7680cb0c642d9822905c615ac16a85dd00c9036e2d980db16a10c66171817102be08ac11480c5172e2d4c15b8b4304c20c6419dc56b05a90c661ce84e70b66177411b85f1021e223496788090bae1fe45bc42e382be0b0c06282e303ea2e62171c4e702e20314114822b05c64c4c0878237060f15ac0cf42e383ea2d52114c0c50452207211bc5b30bba0fea114c1f502be0b0c0af80c50b662e64114888f116a138c5cc867d056e1bd411ac3ed168908ae062886481b7036c5a4422981b62e0a112c737067e15f20fdc235039f0ef446341c78d4a32820b0c35b046d057e0fa80c5038d051e39c90452442148a0a1c1710f061e04115873916a104c60d785710285048e0af81228237031459840db8bbe051a062c0c502c2036c29c811a81b7031440f80db02c1046e63a865481b70fac36c40c58236058406292c502e221340e78ba701b604c20e7c0c502c24b1408d853904123164637920918bd046e0b080c50a724b1408685710252213c10485dd044a31ba06dc4dd176d0316062811b068d031610086d90236030c062816102e22c1c06d85910ba21e6478b8711262104c62ee8d5f178d046e06286d9289205c410080db8bba2b7458f85b70d22357a062c0c501b6058429c813102360824636413184122eba08dc4e702c214e42f792c50f4a1b24485820918b1036e10080c5101e17745668b1d161a2c1c2da859108ce1a9c30f847e818b05840628539021a0b12062c2010db20f34062816102e217bc35a82b7025246fc573816526a60d643f1927d07fe191c2e78571060e13e40d784a30006091c96188e3210e3eec857811b201d031610080db018a073c58f40c582e2031206dc30502c206e40b885ef0eea036c36c83cd075a228c8df87850f0e0ffca17937502ba04c47bb943900fd04c61e6800b080a41441d68571034e13e49c3878711b9036e29e83050eb605840b885ef114604a40fd86d9079a0eb49668131237e036c39d927d04520b8c183c5cf0ae214cc33d42e38bde15c427c88951f7a000c171912c83f7228c09483050a7a1d6c36c83cd075a1cec06d82290262068c2f7857109f222540d3800311c644b2098c3050ed5036e2e7800b0262101406d905083c71cdc896416183f60c1c240816119862eec64a913317d505860f181fb060e120423b9313021e4d4c9a8819f0bba4684052812902c232545f58c450676137416483c30ea20cfc2f892cd0632222a19dcbbb17d6311419d8c6489031204183812903f6330c65285b70bbe120e2688d5e8903078c8d080a52626043c183812903f62fac240819f10aa4d54241448183f6078c652830717d61344a0391a1016601fc989811f017205c423e81870bde14f41048c6528924b3440980e30fd23304039807507be1b540bc85748637137448d430783f6078c086817104c6330c5dd8ca524123252131c10d07a606e43ba93130bb20c1c1dc811f224609ac1c98f7706350436a03810d02ba19d403f410d87a6180c0ef811f0bb6167408641fb83c6098c10481fb18ea4d446b58c59175e2f6423b913318dd07ee104826303c6067c2ee81fb025212042d983470d1e17c42a9888b18de328465b91b90f8a0b0c669448183c6098c104819f2626043c0fd81290bba16cc1a383fb87f617c20fdc4ff0bba16cc0b883470be22234435848103f6154c15b8c6e83f705c45d38c1b182e07ec616448187a606e43ba93130bb20c1c1dc810f2246))) (q (q (ReplayFast.packedGroup 6 0x17a40db92c523424d743cb906d0d16338c96a92e281cb029c01690390656120429e875b05ae028c042c08501b3456416240a38f4215bc3a18869229d0216053832b058a4c4c08f91a1258a17343ba853d0bd20b5c0db86b3016201fe23685af0a161c949c6402d80ca00b46688065014e4b141ea8053072a0b5c29e808500fe07dc816921710621ee4032910b197901fe989810f23424b141dc8775072a0b5c0db83d102ca4d4c9ba807308ee1ae49d488c50e56295477892fb07260ccc163833900fd02160329313021e4b142ec83d500a60e5416b853d076e1cac52a81fb25f6312c8d083d10af901fe1d4921680a7019432d402d814e00b40328cd100ca014c28f93130772176482c816b079a1e6496681a107c1014e2ec890101b100b603280a703a20b5c29e81bf030e0a5c9a386ab00ba1e9c1dc9313258a46849ae85db23a2038c03f847d01461d6c0fb820b20e21fb43e380e50f9602cc02985191dbe00b42ba8425010903968d083b90bb206dc42040a3a3424b140b2935306b21f24934881308ee48d412f85c10d3609ec2ba407f80ca0a5c9a3805d01c647441dc85db26ba468498987a722b202c441c80a309ee01fc28c807301ca1d6c0fb8edf01f244a2053c22b03e223e4053839f069209f42df83d70b0620b48dc857104d22e0c3a68b7084fb23e41a48563171908ae0f981f1853214e40f8822b171907c613e829903e214e416b80a70ef61d0c070822b10ee1ccc3ce8f808457029c14c822b04f90a665b7827d0ade2f640f8827d014e0a643bd82d710d21d0c06788ed09de03842b98f6d103a133462f4299a38a3194053827d0b7a13fc2e683b522aa043c8ac85e303663164202846718bd09f60f88237858605aa114c06501a2033c5f141f780ca4f620f8c1f103ee08a40538e8d021e14e41328bea83e307dc1148539014e08dc05381f11d1a043c25a80a50a7209945dd82610e664efa0f8c53903e208de660822b84323a320f8d1591d1a043c132853903e23252114c1f7014e0b148e28c650b9a0ed48aa8219821e09920fbc065014e05e63bd805c814f05e40fb80a6841301945f84179814e05e40f98b9a82f308240bc80a701921e5c83692c523424b8c052869d03e62dec5c18b31171a119c263829b266508260538065040f07cc5ca417982f22e6c0f980a682f3029c0bc81f783e62d120bcc0a703e64c4c08792c5077e0e545c68b9904321cdc416883303f620448dc88b51706178436a80d309a61f643d586f305321bd495984bd0cf218ac35680670b16295a06bc0d102f103263cb8c0e814f019406b81f7075614e48ac80a7178e33445cd8bf51986033c064879d061211e462740c997362fd41e38cd301920c2465b81d5189d03260328cd317362fd40678cc319a20b5c3a187370ae617f464384e501c23db2053d1a70bae4b3c08f80b922b214e416b853d289203243cd8a77262a4c0405380e104d215cc3ad8a55253e1344100c16909a613346424169996a139463c40c980ca0b5c23e8539075614f40db8cbd01920d640b480870472170412f857506662394340875683ef31bc03280d7077231ac21191590166214416241f5989206ee067847882f313fc26385bb0c42134469c84f107fd04de0328cb08253019414b40d780ca035c2f080e1026e0eac29c8179025233445cd8ca1198609a43ce81b308ce16ec27f8d4b06121ec41f98c4e825314e407085e117362fd46508cd3198609a407181b30d7e04a20bcc2d7058614e407081710f36339c53b8845260505c603280e309ee333c9388bf0826f31bc07091a1258a029409b816b0f2e4b8c34e8b6f18ca316413484ff0b76131c6a5862082d70194635413781c217845b78bd918ca3164636826901c606cc39e812989fe16ec23387ab1a8e21f206bc0d70252317c65b83ab0a7a46843cc8477284a4f3c184818504d22e0c62181511e7904a60948521196d04a662e80d980ca41b463540d781ae317c06c85391949036665b853905ae4c4c087875300ca333c64e8bf1178616ec1ce82610ff2202c436892c81af0af462f40c980ca312c1128b9480cb082410080652512032415b80d68193035c0648065040e05ac114864b01b216dc2418aa081b307d40dd40d7a4aa01960328137056604dc03280c901b20b0435a8065067a16dc3bd80d705aa0db409440d9826e03243bd806501ae0b548e287fb22b205c406c812902f2043c132831b0b6e1dec03280d70a7507c61b38ca482f3181445e417180ca456406481f502e213745bd417183ea01948ac8b7b03ea01948e28b8d00ca1dec06b836b05a904de0648af700ca04dc35881f516dd04de0329159238a1dec06b82d503ea2dbc6328c59025213742a9412788e21df2072c53906b20ccc20b938c81b31ac403240c9840e032406c86d90a3a291a06cc1f5040e0364637851d1559036606c852100ca246452d40d9a626043c5468065238a4c742ce80d718ca302c3678237033d03260fa82070bde03246378b1f19a62ab45cd834709ce167429c822917ea038c4268ca1198613dc65b8611033e1afc3e284ff1bfa119c6fd887c8193081c06486d902f2291a064c1f5098603240cf81f1045216740fb40c9a626043c1dc935d234207d410385ef0a7a0324072859d22b202cc53e8aab14b605c453284e714e60e743ad92510592) (ReplayFast.packedGroup 6 0x1945d88c0d190206ec61d410d80ca1d0c2f540d780ca320a051c06518a20d24606407fa05a1b5a023c2bd008d01ee0168569033d011e016819f0ad2019415f865a805b01ec016804705760f2c987931d265a1e7a023c07b265a00b4148853d00fe028c06b8f4d102e0f4c8b983110b26458c93292af059e011c02986e903ee1d6c3d187cd226243d4772907509e618e42128717054a44fc390909481af0194051807f00f64cb416b802d024e3d34743831101ae07cc10c8c57175a056c398885d19e5035e0328b6b02f22e1a051c07f00f64cb401682b5014d01fe98e807b805a0adc03f802d021a01ec5aa81f3039d01fe03d807f02c2028c0f881f3185a305c5aa8ba7034240e41f240a382c201ec099807b02c22e7c60080ad005a01fc0f5853d10964b1498991a10f2e103c23b8b47180a047c9e780a325c615cc60191cf0eb6061434e80d683d701ec03f802d039e07c43d0820b03d507c603d807f005a212c0f541cf80f6302a0b0c07b00fe00b41c781eb181504ce6048c01180648245cf40a3879e06dc1dc92c526264d7467192e3023e190c3a282d30e9609ac012904f250d01ee0f8807b057200b203dc02d00fe04cc3bd87a10416028c03d81cf0ea205845b1420b821a181a0b0cc4d07820584a048c45238a2eaa0e7c07f0a7a01ec3ad81330ef61e84399914f0ade1d0a099c0a30a7a01ec3ad807f005a0d2409987a103e6313c3a890c90e262e6a099c02d10964b140f98b6302662e32051c07b090214f43ad807f005a028c4258b6f258a30dc1128c6482c30f042bd413385ce45140e7407b826601fc2b7807b0ef61d0c3d083490e660d6c863413380fe15bc03d877b0e861e84434802d18da1734099877b175e31943528265228e043c364850506b646648aa80b906ee4a1a099c3b522aa043c1328c6480f704cc03f903902c22e6c03d91a082c30ac4016413383e604cc9628c6e8267082c63791a100fe01ee23e802d0a7a14141ad81330172021c943823d00f60582099c02d0a0a0ee43ba83cf0b9a14f40db8925224604cc3a5809b0a164752105c07f0b9a00b410b83b522aa31bc29e81b7079e0ed4133874b271a29543ab81ab047907ee0328cd083eb01945ca407f80fe07c615b802c83971ccc0ddc39f07ae18d42c2827280ff00b415c807e83431aa4056836f25ad04b60328bc280ff01fc032877b0839029e3d4812880ff019401682070d62098c668402d805a029c9968bcb014e00b403f812d0a720cac99681a11d1a043c25a80a507564cb4184879d0a72308461587310b7a09dc380886d174e23548ac877d0d46305a096c0a700fe00b4096932d065614e40d0cb55184206ec5ff412da65a4c54616407f814e4cb401681f1207201fc0e581a1025a06fa0d0cc210d962ffa03fc02d014e07c4996807f185a029c99681a1058901fe01680a7265a30b4053821703e217a43ef80b126f20e1400a91c522b214f42e6932d036e1acc03f41cb814e00b40e541f1814e00b40e580a7005a4cb40f5c1f316a9072e9968c0a8367488413b412780ca2e4c0f981f0814f019401680a703d64c7440b91731d0e2fbc2c98be9024e2cfc8b48bd10d964ee45eb412780ca4c745f78e8717d21cc43b891730b623d345ee8817014a06cc2f181f317ae072c5e884790afe151407888730b1a457409341cb86be3a1c98e812b07620b2c77b83c927660902053c02d014e07d43bd81cb079a08dc9cd930e8397019429e802d014e072c3ad81f703ea1dec3d182371e9a196c0b582bf01ca0d842e141f580ca00b411b931d19a1072e03291690b2645cc61340a780ca00b410580a70a72072c1af812b03ea1dec29e805d05821fac41241cb80ca07ec60e40a783ea072c0bc80a683eb019411581fb263a07d45c9420b805a082c3bd820707564e6c184420780ca081c0b5420b84160eac1848237263a4e6a11bc065184d072e03281ca845701941058539183a4c7465d420b83e2021403281f3263a2e4a0e5c20b076208640f981cb170d08660328c60841701940428c0683f701945fd81bb169d07c60328c69263a301a0bcc06503e62d748d186ae814f01945b581bb1865021603293a0805b07c40fd80a7005a021481c81bf021e04b40bc41fb814e021419581f1037e04b463241f1814e02140168219037d078e94a81df06ea41620dfc5cd0bd2466441d915482f30e7c39981fb18890216032808517e103960328c3f22662ea2042c065010a00b41cf877b0ee2029c16b853d01ca0f543d181790eb607dc8168e3f2192485c12b8245105a3b9484a80f922621c1c8a6829310c6312a0bcd35302f2072c8c3837724d21f949f9417980ca0f543bd87a305ae1d0c612835b0e4d039611b808580ca05e4016c02d17ea029c042832b207200b498992c5021e2f641ca8beb17a61cdc0fd408580ca2fc4016c0a7005a40e404281bf01ca13bc2b9856f05ae1d0c29e875b189e32dc6438cc30ea213340f140e5814e00b4072808503e20efc1ca90390a7a1d6c2f48bc7189e32843a88261059232dc2f08467107e0b5c3a18cc309fe1cdc2dd8e351c6e20a20f8c5cd20720ed48e2915505ae1d0c29e875b189e330c1a487510e6e06ac86241bf805a0214053832b0f421a2c2b982c522b213d2042c0a706560b5c0d0808481cb00b4053832b05ae039463781a18b9a)) (q (ReplayFast.packedGroup 6 0xb0c15e877b07b6009c0f882b517b61dec2b382d505a600b4171cad103ce2d12169ca6703da2d12164c1f915a107c62e487b30bd2478482891bf09463d1c24f81830c8a40bc0f885ae856b0e8c35287b5116245747ef8bea804f06e407082b517b613942fe80268307182478d402781ce16b40db85c90306128c497942f007a009c6e2937323ae37ca0c1c0e70306191416442b58372038407385ad0b9213ac2b98567056a100c25182c9a43e348a15ac0e7037224bc91f808d07e2353c53342af85860adc5f94299924e33aa13ec4011f0a19a2133d0811fce14fc84a4243a39610320e3c82104861a9c0e342438f2a327a120cac90d4a2c1211dc581164a1a945bc4203920e2dda0f5cacb11f62c0a0ecc38b00560be20b8c2ed03ae168a008c2bd00220cac10183e7044a04b409b920903f504ae18386c909ee04ac25040c181e63c3a05bce4701ee3b1a008c32b016e0cac0b881f7033e00b40b881eb2076004411d83cd056e41442c992cf234a14640ec875b018210fa0f5c19f005a0cac13d83cd056e077c2c991a510260cac0f583df0586038c03284c083d70cac05bc2c3025100460b8819f005a0f341d580110eb202dc1fd81de8023067c0169159056e05c4160824320760cac1d58241020600440f583fa8483090445e423b82e2067c01683cd07561d6444492cd0f1e077a0b8c2c30756326c195819f005a05c41e681df0476019413d8593234a204c07183df098108ee0b892cd079a077c2c991a5012e135c022823f054208ea121d2cd079a077c2c991a5012e135c02283ab20b2090c11f82670475090e19583cd03be0eac966859320b2469445381ea82e73b240c7900c82e30eac1e68173036e090c9d185a10b2646949678045061e0264191816f10721f2c19582c304fa34748e582af02e204da13ec3ab079a067c0168173036e090c9d185a10b2646949678045061e02641c981b507c23d04936832b05861e7c29a876e848705cc18f819f005a090a060c32b0e3247c43cf8065262614bc9ae84f7020603049a5932f0eb63b7c0768f7c84870cac2bb4011879a4e8c00881de848302c41e68301259d08ee1e683ab036e08ec9d181df021200441c98599259d08ee1e683ab0b26168445d92ce83d702ec09480b1079a02dc262828d005a03ec41c93790b264b3c27b812b03d60f7c15980e300ca42b20f5c3cd098a066c15980e300ca1464764412b99160904263823a81cb05ac09582e705a60d0c0f981eb03564c7414c802d1e9a0ad40cf80e51ad60b22095c16b067a0ce409580fb069209f41658a4d15e248d4171412b82d604ac1a48236825705ac19c81ff010a0b2c016812b07623a1c98e819f1dee4ecc0b68333048606ba19ec34d02d5079622e80430c0103561d987910e560cf463683b30032079407d835f262a15cc1f083cb19820cfc66480d517310cfe5c08c8d18ee32a462085bb07ee13fc3f3854483cb330465a8019067e07945cc433f80322e6458e8cc909720f2c1e480d597e60354626433d8bce0fba032c06523a10c6e03284ba81f7019407d405d80ca0172188c065096d0c1e0328bbe85cf019481642d380ca29ea167c065167d0b260328bd0856b0194624429b80ca2dd214cc06516b90a5e0328a868527019462b427d80ca29c213dc065155109de0328b2a84e701945da426b80ca2eb2132c0651601098e03284e8848b0194657424180ca32b211ec065161108ee0328c98847301945bf422b80ca333a112c065193908662b68a8e842f2b140ff8b6e842b0814930420b8b9a45cc00b41f18eee1de410a41eb80ca2b940ff8c32839f019439a41bb80de10820d5c2bd008e059a0c2c0650b11059e0328b1903fe31aa0b0c06518960cfc613413380ca2e540f38b18823f17346bf410d80ea0932042c065163101fe03f8b4b0e622d4a03fc73311bd008611d8b22802f00b40cf8569002e096c00b802d033e008403f856500ca04a43a18c251dc60194612874301f21c5c8974021802e4b140bc808519c62954010843a810b005c042876f0e121e9a042c01702f24b1452a8715087501fe00b87150f4d005e04281ad005a067c2b2806500fe05e40428339002e011c016819f0e863094771913d021a4d549a783bb01e603e4793912f02b643cc21b813318a1043619c835b1dc644f40b08439086e03cc89790f302b63c9a060c5d7017200941bc81cc8147026c060408b80ca2eb462d8c68810b00b40cf856500ca05e408f807f002e00b40cf8743184a043489e902d014605b404580850352155c889842d085244bc879815b25310216032810d010a40b208fc06500fe005c016819f0aca059c9aa811e82cf019461287431dc6029c07682b901c23e0208fd02d021901fe3d18017a62606ac98981a9008e01fc67192e30d3a4b1452a872b02f207a48d080a52626043c0948c0f279e13cc8e6811f002e028a08fc0650dae31445d88371181901fe962817903d24c4c08f804723420ee4016819f00fe4d549a881670f4e11dc35c93a901722bec03a8719083501fe98981a900fd0216123833280ff00b40cf80472626047c0bc92c500ca05ac0f4847d2342097c04280b92392035c11c807e810b46841dc85d90eea06dc891809b02aa035c36b8349010905e6016830682c301946288bb1181a320461d90910375056e24a8f3e8267) (q (ReplayFast.packedGroup 6 0x8e625c82ac844b0bf415641d986fa07620f2c63f03c90826194942884070fc43a441fd83fa080c79d830b1eb5080e186829283fb3cc47a941d583aa3d9c0768ec483ab03e4727401da35a00743c641cf95e6079c5b641a196ca079c575418581f615bc77c412b840a0b8a072c2f50b5d020e0418018814b039407d80110b9a296c052818515560aec31188b31542067c26680190ada04aa0c2c0a509a62a82095c4791545029607283050022296c1e280fb22b229942e683ab1d1a06dc052877519ce1e6c53b80c926024a941768aab1542067c0bf80d102a2075479a8a6705520822052c0fb22b2299455682c315561a9425a83a300220adc52d80a514ce4bb44038811087a2a82093c4ef1555039607d915901ca2a845328127155a1edc15b8a66824f29f41d5879b193503961618aaa815b08ec101408b825a089404580e5055a0ce401381cf03fa0912045c08b015a07d2072c08b015a0ab416b816b03e6049c14d827701ca0682056c2ad005a0b5440b93511ad60b92045c0ad04720ab4056818504ca022c90481ff047902b616180ad01860ab4047812a815b0ab4183830f058602b219cd133004d02b600c80ad0186099407284d909e63c02187c2ad060e1ba419c835f039e099411c81a101150c1e00c80ad01861b2418384fb06b63c3a055c0ab061d05f6035932f237a05f21f9c67d00310f0e52a91cc868f0d1c00c43959d9206547dc42af80320abc8b086268653172c15640afa5c602ba188c645243d098e20980188003098c188886700020ca21b6c18706d90da67cf81951d410d9e398889a86c340ec3ac80bc8443141c110435589c607fc11f434786c24d0474b842f212d0bf61d987970f250b9e23282e700310ab63bd8133039e1ba415680530022493a156c13303ea07b413d41aba7ea169a099c3b30eea04cc0d5835507a23d049a98165013a4fd415680de835706ac013877b05f906ae14883470ef6073c374931d035607dc3ad812d010a02a41ca836701c601943f1927d1e490d9e07180651ef904ce98e8132868f4c74099877b18ea0bf61a381ce85b70fdc00c42c78a92161c2a340d7a34a005a00cc0d70032314a0e1c525115d02be8d7813e8033006454981c3015d006640e8c750031070e0e1801110390b063cd930106d1070e62980d781ae07fc57e40d787aa035c105836683630f54029401980322a4c1f980af83f22bf200cc3fb103a035c0088019079a2bf464381b105821e7428d8bb30ade4c3c6398c7d015e30420d8c2bd190a035c00c8c8725e640e461e801115fa2ecc05493190d4a17141d281b10786098438092f903861cac16d82c7021e30441d3835f05f90fee1f9918915f90fce63f802d15262074102801118a50d9e1028a92861f164456a42af861e0abc7d284391f4d0abe21b84351f6909f6200819104f901e603c82a11e821d6214ec5e90372172c3ba87b30032339c14e879b0bfe0d9c24382ae87df158420443e78522009a1f2c21d04ea1fcc4528510878f0e7c6f7439d87be234a1cac0d3026d0b3e1d3891684e717348cc915526de01a40f0426b873a30aa0e7c273039e09ea11cc26b03fe2b32114c229059e034c11c4293862e3cca0e7c1fb039e08aa132c29303fe09920e7c1cf05860b5c1ca41cf8586073c98e8166839f005c0e74273878e494a050c0a1072502b62c880ad04e50f1e161822a870f027c29442ad870e0ab2142c3d11e82077c0b7828487831eec92843bf829605345ad43bb921e2e421dbc73716210ea60c78e64874314a409f439f8c1a51b209dc13b25f50e763998737197d0e5600b816685370a4c0f9829a815b02b4054826486f7196434f43798c72087a1b9c1891f410dc60ca818f1f150dbe73681891d010db6248847f15a50a66615811305310dae102886886cf17dc2aa4361a13242842158e9a86b713642728c9e869b1af428043478dd2014a19fd0191dae062c7e4433da4e60cf485e86f1216d0cf6939833d0dde42d219ec6ed24e50cae227928a85c70b8c63643238a66179218fc37525590b9e17388570c2e1bf2187ce5d1cc210cc73142198432225a177c15528090b260e293d105910b9e42b82e7086a109c75c42e79d5610bc86642e38e7a2f62164d23d081220d419342b58b2e4b62157c5e906d219c427a42999856045c58742798daa310a11fc48118cd0826177839283e307b40fa41c38742070c13c407983720a8499a823e804f009c15b8208804f0adc0f8802700f22d12013c2b7004e2fd20f8c2b703ce07b45688a670ad200b45f640798b961dd414c4027856e0af45ce8027055e1a943bd82bd05860adc03c81f101c20ad425a80e304d23de47bf86c909323dc43778f7504b603e472b42b585c607c63bd81b90f6617a46758011079a478482888a70fc6027ca2c82b50d92127c2e481f109d640bc2a042b58d4a3c8c7e681c115a101e615782b70d4a0ad446b88b50f6a15b45ed4027855e0b0c15b80270d4a0ad446b88b50f6a2f9c26986f30ada01e215ac8850e9e2b447438bca804f0f6c15782bd05860adc013877b0d921a9417380c3056a0c3c16480fa861f17a463a9169185e0b5402a875117a50ad635280e1056a0b245ed80fb011e03a2173c3a300220ad45ed82e70ae60c060f680fa85cf08d485f8b3685a7186c77888e4804f17f415b82af0d4a) (ReplayFast.packedGroup 6 0x204118825b077a3a947708eb51d163b0c346803b20961fbc3fb86e3033220f41fe88488463096c771408180fa02041de823108bb43cc1649112846301643148231213e413486a904b0fde1b8c921904721ea0c14468423180b2083c164910f214e416c32c868d20961fbc3fb86e30e8220f411883fd87fa1cbc35f43f98d0a1a0c8ec863b0c7a0964320863f0c52096c22e80ed1dc23b8c76e8eb507f23a2a22ece571eba3d847c082c90eca3d9445b8f8287f300ec1fc4459834a0fc61f891808833019c20c435386a64362224d07b059241fa219c43321b50dc62a8929e864f0c9c27d413382660dc2220c5fb0a810d4e87c82c91d8d0c3e805818f1d8d082639988fc82d31a0c342816904120c2e1948c9e84131a0c0b4863f0d0a18241858209083e0c0c18780f11c990c3e115808306a5082612d863f0c820c2c0b486830d0a18f4115863b097e0c8c07c830f0c1218341cb82591d2e1d9416f8eb31856082465987310eae1584651430f84b63a0a185c68505360c1c31d863f097e1a0c0b4832308de190431e86090c520c2c187825b1d090c2e18383230456107c94f91c920a61584651825904560c2c61587371d420d2c1a9d38101b10c2e104942706a632cc62087311d423a4c1858e7c861f00ec12c825b1d320e5c16f904b18561fdc104883d19661cc41fe41698d0a0c3c3418168887b10f414d82e51d5910f686783071d7510ee7b581d3201910e673182e31cbd10de21c8437060e0bf474e4439a1323a6c00c90a8886f3a5c149909a886b3a9484f8307216510ce164830721f510c66e98c0a885f0b247ff442d84c643ea213c42705360b9475a44279d860c1c86a4397872e43f476582c921b9108617e80191d95106e88b83071da10ffe17e80191d8d0fae56686a915d50ede1db8ada87af3b0400c90d2877b3b7488682c921d9028605085ae8753441c87382c91da90e6e30a86091a3a00721ccc003288600ec7544397872e43441728eb0872f0c1c2134245848a04fc4348f9e8483106c66441eb83d62b34353824086bf0d7c0ca81891cf10d7e1d48f88869311041f7842082272c440898115983e045456d434386a20e9c165941b058646541a0c24900450c6618e8d8300450c561648ea484c342a4112d099057642820e5cecf059244020d9c26321ed02a6054826082f305fc81d83cd0bd241420bac72327e1049e242852a81b305d45328179151a0364556839b06be296c06483d104f617a407d81ff03be4d549bc8a4702de2a9436280b914e64a8c087831503661a743528aa3024e0c620bac179151a05d407d40d982f22a341af8a5b01920f4413d849724b503260648349148d032613d80fb044a2aac06c8179151a29f41de835f14b617a40649159053e2ab45328a730682072a112c35f14b6034c06c83d302f22a3453e83bd04f617a407d81ff03be291c2979159053e2ab41ff8a6481b329f40bc8a8d14ce0e5c1128aab061a03645238399068620cc45a8aa107e6454a1a1c17910462a3206cc17901b203ea112ca7d072e299c069835f14b605e454680fb04f613bc1128aad0692291c8ac81bf154220545328323068623c4417915d275e2a8c2b0853308e60fac3ad8428869305e40ff8a8c844b09ec07d84ef14fa0e5c069817920da0894064834914ca2a843f18365148e02a4191927d1e010e5e0bc8a8d077a09ec07d839706860f5c064925a87af09ec0bc8a8d155a0e6c1eb882f22ba1fd42b68aa2872f03ec0bc83971519034e21680d304f60d7c52d85e902f22a3407d85c90aba17fc277839783fe0b148ac8a4681a705e454680fb01a629940bad15924b5034e13d842f0f2e2ab40bc8a8d072e09ec1af8a5b0bd203ec2e4855d252a458c0f08a6707a2485c41781ff22ba291c3fa84ab111202cc5518aa102ea3a1c06983eb0eb60d947ad442f82f209bc1af8a5b04f61574162442d84f60d7c52d85e902f22a348b183d1068629f21ffd40914e50d260bc8a8d01f608941a48a7286bf23cc0bcc17906be296a130c2610c390d7e13d80a507fd05e615b827b01f6146c555829d155a299c55087b7057a29920b5c2c309e213b41af816b040a05e407d435f89e205ac278835e882f025c15c80de83e71a1c9ab402d805a067a0e7c1cf03e6105a215ceb305363b02214d0df21fe0b2476644279d7e0a6c765442580921254926441d808e005c045cf4d01151036221840c88371d44626441783fe2b021fcc20d0cb2017c34687fd100a1cb41fc441389d603ea207c0e101be01c43d9440d99b60cca202c0090c01100e769911b05ca4412200c11503650ffe0f38a4687f705341df80d316650fde0fc91fa878b01ec0524037a04e453c7e8907501fe062401b41b383663f7a1d1c61b206904ce0f38132834307fc0d0437b834207cc55b437195de07cc55d436f85c60aec86e436d83e6079c57b413383fe2da2053c133014d0d7e1ea816686b7109433f4339884a4aea00cc4370031020604080188653136400c4323899a0062187c4cb00310c362728018860f10d400c42fd8866006217ac43100310b96217801885c710b400c42c98856006215dc42900310a6e2138018852710e400c4001885a000213bc37106dd09961d982c8848b0db44904031885a00c20c2c4590309035e6c380d6847b061c44c405f80be0dea11dc1a30645))))) (q (q (q (ReplayFast.packedGroup 6 0x4415e82b703da0354082c30d06462e0206ace8d09aa12d42f380450b9a01740db85610a9e49b41ae80d5070a16ac68084410f7903562ac854f075600440db8555013647dc891848d01c608d402f4099857a06dc00883ab00ca019c25a8e8d0b9a02cc06a810507920adc64d835705a615b42fa80990a860b2c1cf87570e7e184c17d8ef105d5041603380b3014a07b406a80b3002205fc03282d500ce029402e856d0f7604141ae867304ae01fc73e41058022019c06a875b016605fc03282d5014a1db45b140d58ace019a059c07b00cd024e032879e80bb019402e83c50106159c0598083030e12d4746804500fa019400881b7012603542b683df07b20f8c082922701c2050415082e8820b1d6c0bf82d5087e0f0412c82b70ce6075413487631e7103560418093030e13ac06a84b51d1a01142b680d786ba050206ac1050969024e0c38083096a3a34022856d01aa024c0a080d709d6041615e942481ab17cc06b40939d1a049404180b3030e00440bf856d0586019416a85cd096a01f41d581050b4a142c166872505f6035427585fd23220f8426083cb004e024c9af823481ab061c06a41059d1a12d402285cd075606dc06b85fd07c20e142d782bd23ed035e0598187002203560bf80f9031e066c7f440b38106061c25a8e8d0b9a01941d58011036e0f242b6856706ae0f842fa8099059604942a1839f0e5246d417d802b05d60a0c2d7843d056e11a204cc045028224549368107020a0cb412783250b5e0a8c97286991de1019e032805d85860172032c065058604a403d91a100ce035c059809901aa0f2c00883d90582179c0bf80a502e2038c07082691eb2064479b40d5a62617641d5879105da14d43ba81b704720e4c15b81aa81330eac64d406780ca0eac64d8065058604a403d93132342035ca1285d90756448c04c92e31a3a4a849e78477014a1e443ba801107aa06dc176817b263e0e4c1e583d9238e009c29a8efb01aa019c260822f27f2159c938819f077e4082033c23500ce09e20b8c1ed0469035e422806580ca009c148801101c101961f3879b0f3208ac15685d90eea0eac00881b704520c6c07181f1049211f413d8f4b0a7200b406b83df07b64c4c11b8f5905be3dec0b880650f3609ec10d802c8493011c13d421b8f3615ac13d4097813e025c8dd4207a3ee15520d0c1a106f505b602c919480cb15a400b816d040e0b0c01381f5045613e4148830d01c20194071843a8397109c0e542098696082209bcec30ade04dc8808293084e44249ab804901ea3c2a09bc56f1d8601ec09b84ef043643540ad80f31e15086e2fb856f003200bc10d9109214e01648ca8689222a1854333908126161ff43f880f31e16094c6ad905b003a412c9f791128437006412c9108826f15bc09b91011d8601ec10d90a701da03cc7b28f0b04b21094884801921a9086e03d856f026e440476180ed01e63d9478584250126493406190d520b6011413780191f66086c88487ef0e2e09243719081261601648ca9114826f3b0c1498137084d076e85380fb02cf066c0cb81911d863ecc26a900682cb01ac20f41379df24422098ce991d3a0aec219412fa176427c15d90a68247429c18a909e802f04bc1e88017002202140fc935501b2048c0b2835926a6059c115812900ba0a3415682b700ca038c3f1813709a604c427c81db085904c6047813082cf0b0c00bd253025e03640b38e87002d08be9b7822e83570fb4136412f883a0f440dc8011010a07e406c916906b24d4c2d0844905960e9c16e833b025e06aa224c011010a07e49aa80d926a60d640b285b8883b059c20e926a8633016451d430b8bfa0c2a072ccdb0631028605080e4887b06dc1d383c905960b74972809922450d4e21e835283c717342f481e288673a5c84b82f52135107e04885610eb10ff62e48f46864f0164344430b86160c9c881829b222d0c9e17e82bb21f10c2e87190cf05c6436214ac30d061508c6877910f05923b820b4ce5b1f320b247cb40cf86962b4a040c5fd0f3e1e9c1d6832680cf033c0fe40598492016202fc4331d91016632081690102000c12c863f0c7618f434186850c12016485590d92242420c01d904b0fde1b8c033841f06063da48c7805e80cf05a4040863b00b218fc342825b06a50166341918f00b1018e84c90a104b608c202cc64102d2020400182590c7e18f434286090c52016420f830320a60e64031806700be3d5c7b58d671e69019e83b9087116e117202fc05f1d9242b498588b72251018e3fe87f1043e019c8579077215a3d5c7f4868d052a018c45b90b080cf0b7c76580ed1ed90166320816904b218fc31e868500b21ff43f8825b07f9016612c81690c7e1a1412d806700b20fe2033c4491d1d01660338eb721f60164985865914ae10a47eb830508ca3ffa033c067115a411c921830508521d742ad8e7705923fca232c55b0eb911763b290888397072c87043fd80060e641cb904b07f34264850823185923a6a107c45d1dc502060408231041e096c1248e9501da3d52118c6830d0a13e42fe825b0d0a08c430483030102092484082c91d2908c6040863f041e092483e420f8d061a147a740818d061a1427c85fd010106662e4840f013e025c25440818c121a141fc83030d06476427c863b0c7a22ac10784f508de0964320863f0c52) (ReplayFast.packedGroup 6 0x3410c82e7286215649d88d1d036a0f4414043ed8512030a1cac70f044a03ec18c870b0e1e0a540fa8395056204aa1eec1971cc1089612d801b28ee00fc44380fb0e1e07d412b829507ba08940cb83ec87bb3ed40cb90a880371c3c00d4355805a0d541c3c2a3042d0dbe1aa90f122760bf489640e181c20dbc17e829b22090dbe86882e321c90aa61f68fb4851b0b8c7fa417b85220e1c22840e1a2360dbc87e401b803609b40f881f5000e0a540bd80e1051a18ec8ca870b064e22fc3c382a908520e5c3b2825907f10e661cc93ff00050aa68ef82b10fc50a361ee82e701f60934a0840e182f60a5400d826d03ea221c12d828d0d9211dc10d80e10552077c10b428d910e006c0bd825b00d24cac14a81f103ea21e415880e181c2205418a824905460d543ad8269a1fe447415d90de82f705ec07d8249051a00b413681dd052a006c0fa82690366086c1fe86c8836708440e781b287fb05ec07d8249005a09b40ee82bd042d09a60bd80fb04920a3413681dd052a006c0fa863b232a1c2c26882b104d105ee14a81f507fa0c643858327056222fc10d812b02e6403412e817a87fb061c13681dd003607c40fa800707ba0ff420782890109103e15e8ab487fb1b249fe821b23422ad21eec2e7138a50448ef8d4f0a4a002c04b401b84da07c4003807500364a7c8e78613117e004c236821b0f160ff410b81b70a52455200dc00703e209b403a8067049203ec00d801300de4ce40aa81b727a6353a00dc24904da07c400391cd0c2622fc68e801b04360f7455a407583720a5c0ef807508e60f4c28a815487fb086c2bc83fb8416085a0e7c3f3039d0fbe0fc8205159d0fb67d682bb1f490f1616a881f033e0f1426d43e3840a49621b6c02d042d0316319821d04ea1fbc3f986e3114a21240629328842f0db410b43ab87e616a204dc0bd0186026c1d541bd82e206f48b54097a67216ba00bc097002d04de09b801687b70ff400b43498692005a0ccc199002d078e0f1801687b346c400b43d59156005a0b2c165002d01ee03d801682f305e400b43cb881e005a1e2c619002d0f063738016830b061400b417d82fa005a1dfd1b3002d0eae779801687270fbc00b427384e6005a14ec29d002d086610c801687234a9400b438f8d8a005a15ac2b5002d047e08f8016837f06fc00b420b8416005a1c2c38f002d0dee425801686270c4c00b43598d16005a19ec6df002d0cde19b80168677157400b432587c6005a190cc2f002d0c6e7468016862b1ecc00b430b94ee005a17dd45b002d0bb6675801685d74e0400b42e9a62a005a169cce7002d0b362118016858346dc00b42ad8ea6005a151d039002d0a5e94a80168523466400b41e183c2005a141d293002d09ee2f3801684db17d400b424f8be6005a126c56f002d09262b480168487159c00b42398b8e005a11bc573002d08be3cb8016845717a400b42298f3a005a10dc79b002d07f6277801683f713ac00b41f78bfe005a0fac5fd002d07c62fc801683ab17dc00b41cd8b9a005a0d8c5cb002d05c62e4801682c3005c2e486610df24544370413b802e17243308242825b04b409d8ecd05fa3b5209dc019060e4472096d0e71d660a4c86f412985c60bd476640d783f207aa06ac0d501ae001c00b85fd0ae611842b684eb01f604fc68c81951ac5035e00b80d50bfa0e1400385730ace118422f84eb25ee035a082c1f909c5035e07d85a1070a346455a819b032a077c9bc8dbf1ac60e44179866b0642390a06ac01701aa3a1c996859922aa07340038413002e17f41c28775000e118422f8d19031e066c6bd8dbf001e410433591b70fa6390a06ac01701aa15b400340d5802e01ec2cc81cd22aa01142d083850eea175493693f903be001c275874301f640fc0f6807e816716bc294858e815320e404240a7a382005a052cff521ce14fc86640999fe63ffc15d9008812711d4097408b80de0932042c7df002d02062b6801680cf158400b406583123eda029cedd224a0b948864027853639d200bc41d0586019c06c8053004e02cc042801703ce07d2013c053056e04a41ef8065010a009c16b822b01c60c6c0f381f518ea1d6c0fb81612181009e0d88067046e009c0538296804f019c06c8237057a022c0428027010208ac054812c810308dc15681fa80cf07b40fa80530022498a032c12901261e9a010c067016602940f6809900ce02cc052806501aa3a3425a82c300ba0eac00881b7057a0adc01082d319360d5c08280d702e2091c26a825b06660c7429b8757027608d40c18081067a0644806417181c608d42fe8ec881af0b0c5cc402185aa0b0c0bf802101ae05345b140d78eb63a0473f85fd04820c3473b402182fe001c15b82bd05aa0114161824704ae4ff4a29809104b601bc071823501ae17d42fe875b0af214cc294848f061600840a681fd01e2403206bcf7f07f6408206ac067016602940f682b701aa019c05980a50586004406b825701c608d40b890210322430a0b8c0d704ae019c05980a501aa0adc161809901c6004411a85fd02e240340bdc1912159035e03380d5016602942e68e8d096a01740bd82bd008a47dc2f385610bfa34640d5888101ad06ae74081911d4905ee06a809900ce02cc05285cd0586017495283df02e239dc0c88e9a82e3004408240d580ce026405980a50586)) (q (ReplayFast.packedGroup 6 0x4b6a2390330259086610c82e6843f0cfc0fa8348814708e40db849d10f216bc02480a283e7149411c85af0d0e4b220e1c20503f20fac57a418b83860abc0c582e51dad070e88f910105ea3b3a0c5c2e3055d056674d8e9905c63a7207ec26101fa0a6c17e90a281fb426c171909681cf1cc43a88c4481831d0c1358e68817f0f7474d40b7832a066c7cd406586d2065c7344029801a00d40148353016e4d5c024806501820b9407a8f08816f019401a8029001a0d4c07380bf05ca37e407e826d016e030207ec00d0052014a05fc065006a00a4006835323ce09347d8819501b102de02492db26ae070c246406580ca3b74014800d1a1200d41a980e704da02dc02481f280cb00a40068353006a4b6c02480b6806b003401480351d763b1c1718ed0806b00d414982e5220500d688b82f521f1003601480e7006a019411280bf01fa003407d40fd892a03f40798f0881fb0bd40798f18806703540ea824f138a01342998495090a046c0da860d0066041c124850a817f075412780e7030e065405f89c50a6612542428033036903a60fe800d83aa093c124824d080e1024306860b00160034236850b036902fe7e082f51f610196014827f006a03cc22a81f51e4500d60fa8edc806701340838abf284500a60148033006a07d476e801903ea44d201ac03300520ffc20d40338cca00cc38a83268067511c13d86650606475c07380e90066152c0fb8327006600240da82bf23ed00ce0e68171017d00a60328033006a03f40ac818b2392423407383fd28ee22dc80a8055062e084c3fe88010fe24a5c16c853d04f6152c0338893091a07147e08f1920d21ffc01486290c12087c8e682d70ba90b66073823d222e11cc0778f728317015c0acc03321c6199403283670066438c33283031ebe03f407790d880cb00cc0ac90e3288e414c032415988160e4c00491cd0c12019c20340359c1a373c31f803480cb092403280fa812b1b9404a40fd80663ab476880578c7e511c8eb800900ce1802019c0571d5a03f42ac8033138a0d7c1f7403381fa019c0e28e890c62156473c855700aa152c13d8d0901ce123472391c900663a4410987fd0fe2087c16b87631db24ba41e140fd87f214c416c8ed880af0a4c1eb805701fa102c073823d07f214cc7db818b28ee402a07ec0570526039c2ac80fd047a0c3a07ec9c506bd015e14980e707de08f41fe84050a7a019c2ab8559038a015480580032886472402b863121060c5c10987fd10021fc494b821f1126056416b8fb701fa0bda202c0e707de08f41fc853122420b6645b82d887f3473c1fc929e87fb092412682eb239e0fe6304840487df03ec12682490e1908f60ea824f090a08f40da854b07db473c94f801527f50f5e14990d903ea43b2112c22521c63ab417a90ce844b089400c82bb1d7501967fb818f1d5901461af80510102019c1eb806507da3f040888cdf1f620a6c7d443ed85fa0b8c7d480631f610f5e0fa8fcc80a30204033835f03120fb403283d7202a044466f805087db07d480e43d785fa0b8c7fb806320050ef622d824a80cb0194805406380de010c03142df8822096c123825104ae3e4c7da8f951f3a0e5432f92c30086460417f8fc528a63e1c16f8f2d1fae12bc401884708320a5c5a4814b14dd0ede15d82e31f4a4b0c12b8fbb0ed23e6a1cac39505c60bf47d143959f5e0a6c7d3423b8872398201bc23b006e0e5413482fd05c6434a1cac037047607d487a82bb222900de1ca823b258600dc88882570ed2429201bc395006e08ec17183b704ae42c21dbc043032246048084037872a4b0c02181d503ea460401b81870086024400a815b157e4eac7e88189204d00de0fa824f0a1a14cc0038e41006e193408d439584760e54094439987ae0aec17a8eb2825304a4760829321fd0e560fa911503ea0bd4772423b830e441c1ca8ed505920b94873911d03aa063c0ca90171f8e08ec299804d0206056c55f4395a20e0e5480b819104ae42e21cac395223a0a6c873804323010e560fa913e8203121c080436783fa0c9a1a4d0f5222a0b24772433f885210ac18382e521a50ac617a82e31cc10abe88482931d85025e51f809715c50a061b383b684ff07d41de423d8472093c29281b4844b440c1648ed0828b06c40a2421983ea0522106c665064d05260a4910921aa0064761414982920aec17a8eb481270d94049413784c604da091c475024506d62d780d586fa03520a4ced7059243a204bc14d02922af2042cffd0536404a03ec07d11d20a4c19f40638f120d22028d00305363fda00dc01b28ee014400d91810e1e0a548ef81f505ce18ec8ca8327085222fc3c3839705ce09643b2806280a31c3c028821b057a1b22028c70f003607d40288249049a0694a088295010a0b9c31d919506aa10a2042c24d28220694124929b1b060d540964051844a03ec387801b03ea0a540288e2100960114001820d28ee0b9c31d919506321c2c193842900be09bc042864f117e1e1c1cb82b10c6e1c7c1cc83ef0fde1d043688a891639014611280fb00121c3c00d826d03e207d40038395036a014404b82e7086e15640cb82ae812f001c0f8826d01f608f400594110a4a025a0dad31310f21b22028c0fb047a002455a83ed04320144a0886450a4a019c2d78759036a1a4c1e886c70d8609fc38d42198012) (q (ReplayFast.packedGroup 6 0x44a40fa914c824301ec1f382370492004c174829d0432048410082068243086c1b183ad07c20e0c17482490eb60724169830b036208dc1268013064e1854309866514aa0af4129825b1a0e099417c833f0242142c0fe420780f60a7410d83e70026081a10cc4e303ce0eea103c0e304fe44e2100c21b053a08043ad80e304fe4532100c3f3048104b6096812883fb093c24381b483c3004c11b820083930ddc9c141c385461d6a04ec09d05420f2a0dfc3c9065e0ddc18441a180fe079c14040cb81961d44120827917a505ae161816a82fb07e40f68ab882d7004c06c820518bd053e10281f915d904e662f8aa103de2e0a08ac14902da3b92026c1cd036e00cc02680a710f2072411681e081d313d4007c1fd02d6004c07d8083001d02bea3b8074801f03a4057800f057206fa007c115001e0ae43f1400f822a004c07480af01aa08ac0dc81fd001e0afc0f1400f839a01c4007817b20c90456009816b01d202bc0678011039a08ac19d829709560b040df83d1008a07d408a857902720d9423a8ea4822b03540e681b90a12081a067c273007e1354a298296815f05ac009871105861c64057825704a20ae440a80e90456004c0fe80fb02d607540ee82c103c213541bf83d1235a0be40b280ce815f0ae40ea80d502d61c440148719058603a411581b9002607f407d80af0af20afc0e191ad07aa0dd40f093950a4d02be0b5871100520b0c00981fd01f602bc15f81c2815f03a49aa806703aa1c6416187110e2e004c0fe80fb02d60f541ec80af096629541b28115286209f2099c22b28a602440ee801502f903de0098ab481d30b0c0748b6f002607f410280fa81d3004c0fe830080c3019c125403b81d24014329863101f239fc22d8ffb007603dc32e835b19fe11bc44f889d1dda1fc49088e2900c209bc9578f3a81ef03a407c8e7f08b63fec802803b0d76015431886e90dde409c80f826d01ee3cec03088430df621c43f89023029e0ce207bc0c7270903a6223844f202203e473f40cf8e8607e410280ce81bb4b4446640cf819e0912016c02d1e2a3922052c171094a1c3c0fb409b872e4d5c201809b05ea0b8c765409b9d7e0a4c87e402d81ee03cc76640138136037404d8237049a092405282c3002600b420484071e7e00241aa839f0252346c074402d846e0862009c249005a08dc126947705d60ff48e7903308e60fb43098013052e0d5423681a1026604b416d824f03aa37540da41bb87320ea2088c23702910296161824906aa08dca238187030a026c1c38237043d026e124809b065609340fe83bd049e07d4161881f034a00b411b80a503be0684099821105b6098c86a40a584920fac1ba809b049a07540fa81ad035202948d6871706ea0dfc12882f90e8637ba052c71101370924195809b049a010c18882f7022209b40f882c3034a0fec69b8297114e01a41128f470049026e17b8111013606ec12482c3034a08dc0528709094a089414b836c844b01a420b40a5903e0d5405241bb846e0b0c124802d0eb60a8c1ee409b87ae06b416181a9049200b411b824d0136110c3ad839f0546487c112409b82220bdc12481ad058609341aa90b101364b0c0f283f8813708dc12482c306aa00b419582690e12129415f803d013504461eb8249035a0b0c11b824d06520dbc1e381bb02224fbc1aa90b107f3238488e43c7849a0ef4124823706aa096c134436f865209341de83d7049206b416181a9005a08dc221875b073e0a8c112d1b504b6089407e80e102661da428b90d686530b0c124802d046e0ca43ad82a3078d0ca6126823704920f5c0d682c3103e0694016832906aa0ef412d80a586de0b8c14d80a486df434c17e910686530ef40dd840d02224fbc1b78329034203dc14b881b1e050bde17b82490586069401683f907f608ac14b81f702e2206c1aa80f71e510fe612483eb85860e1e01683870eb50f761918210878f0ca40d042f787ae09240d682c3103e06940168237049a0cac1f58743078e0bdc3ad82a307b90bde17b8b16878f487c0f283c687d708dc124802d035a0b0c40f832b034a06a41ee822b03be0dfc1ba825105f10f7688083db84c608421ebc22f036207dc115824905860db217bc88305ed037612480dd03fa0f5c096c23704920ff409643d780f60f5c161821687af092411b81fd02e208ac15181f70eb61c5409443c3a22a44c41728ee4872b0734114839087270e4c26384df19690e4e64f84d3191d0d9e880910905fa43521afc099031208921a9ceb5052643a2187cd450065059e0b390a685ef43cc889829b225d0aa62ea932a851b404c17e901883b708ac6e6409981320aa41468ff0826303ec09781db03223ff415d9018822b04540ca819702610b660cb822485630c8c1948c8e855f010c3a3404d809201341484027804e3fcc2178e76804f009c17283071fe10216042900685530bf414d900082d312140da411584fa51dc0b4819b1cc6397415d8e5e8227045416b811702250a36146809883ff228410281ff1166082c291427f846a079c06dc0db163905660ac827f21420a4c851427f85ea0b94854423b847609fc7d782e51f6903761618354817f02fc3e78408817f1f3c92480dd247a0f6a05bc0b7017d09fe11d82b105263eb2094c129223a3b54172910684c30a9419d4225872a0aa2013c0271ce5) (ReplayFast.packedGroup 6 0x3e2c01c82a71fce344c803810d01163cf40778e8081e303c400e8081017903c6010850301e23cf205ec045287a02f2000c4bf051a40641fa80f908de090c0008e8105ce00bc0778f3d021a4084328865c800303e42379019097e0a342279007000212b425790211e7a01a47a140f9897e0a3402f844f072605ac80384af1e7a206c1ac93bc80c712fc07c80631ffa096c14640f9897e401c04282e319be4062057c45b08a6404c02fc0f91d0101567408d77088e00647fe8055047a09dc1f74055803a111c18780191ff9013602a913f0dd64532013c01d004e013406c40278022001c13d81cd00ea0074067806703ea1e840f4837b05ce0c64057802700be03ec43f82c480bf04ac0c7805f02523af2057d1a126ba07340db83e90aa901d62ac8074809b001c9aa8187019e09ec0e68359009a03f4057814881fb0d6427a8011030e033c10691d9046204ac14f8259024503de0db8495059a0a441d8812702bd028e1fb80d88133026400e8579000e024c2998525103e2ad4051826d0316116407b8263027103de7d9900703120362051c49d036e12340514099803a15e40038093156a093c2998525036e1d7c05140938126026400e80d9056e02ee0fa800f0292095c0978167032e064407b93f909aa01a418a8f3d07564062049c09903ea207c0a48257048e024c05d40f79f560aec7e440bb803a07d406c816704c6053a049c09903ea052406a824f003a15e40db80cf1d0e1164049813109fa0b3405384890a51026617380bb00d6026407b80a481770074173932301b20b9c16c80ba81ef064405dc25701f900f605282e7007a00742bc823906ce07dc15a822b11ba0efc1e2936f04c601ac0be80991bd602ec29f8183093e1d5c01b40a5803a036201ec013014a00f4099815d01ee004c06780a526de01a40b5800f00d602640ae815b06463d8c0e982b903fd029600783bf0b3e02920aec00f02b608a41b34153903e0c2c16a411182a604420adc2c302a6207a0acd04725be106204ac095208d054e131816a8233045c08c8a36826f507c2ca412985363aba090c3a7062a0bb403892e68223207ca2482d481ff09dc06c40bf8486056205ac1f90501023e9e9932280ef18c436e401d81fe02d411b82490186007403b81f506aa0484151875b28ee04a200ec0bf049e023c11b8013064e18540d88059049a04dc00e80ff205e199c8ec80c3000e13d433681bd03fa06e41c1838d0f821c1205fc137046e004c193866702da476404781b101fe069c1268249018604440fb833126ae08ac16280090bda02fc1e78232826f030c1248355049a08dc00981f5022205b4a0f80b5005904460098237041a05b40618249016a0d5419f408f8186004c3d080778026056c11b84f502b6093c0ea80ff016a08dc1268137022212140a98077011e06e41518261036a1eb48e34153849a08dc08881c5026e03fc0d380b504bd044609b8153016a044209bc15b018609240a980ff016a08dc1268013064e05b402c86150cce04dc1aa8348826f093c0ea9357026e00249b1415b8186056c0b881f704560fea0adc153016a08dc126815b1df2072a0adc153016a08dc0c5415381fe08dca3b412d87aa0f640ba40ff8186082c07f81b9042d03fe061824906aa08dc00980ff064e1854106805902da02d4126812d03aa07d412784f5069204de2708168825b030c1248355046e004c07f820d02da02d419f91e704b206ba07fc0c3049203fc12780b5046e023c15182971a6e077c1aa875b08e60dd41c081bb046e09340618013038a13240ad828f058903fe12480ff0186092411b80b506aa04b207fc1c3024102d60d28046811f07d4061820b0492207c10881370186004c10581cf20660d5489f4047846e0924945808703ea011c061881f0416096c07f4047845634dc0618013058a011c115829700d234dc06f80b5045634dc0618013008e077c043815d0d821e82023c22b03be0dd414b8087008e206c0b1808f0036054a0b1c22b1a6e030c00982c4808f0734023905882bb030c00982c502a7094418f4087810e04841158d368243030c1fd40ff8186004c1ee81b2810f092419581ad035209341248087011e030c40f812103a20a8c3ad83551fa24324813911501fe096c3e182bb02a643d41338837243d0486124808f0186207c03d83db018601ec00981cf06aa44540b6910881870f9c11b824d0492004c0df82a3062a0bb41e6816302ba069419080c303ea07c40038121052a038c3f1847308120cfc065805e824308ac0dc91bf0b5e40bc177860d0c2a0c9c3f1860105cd030e009824d046e0f9c0df8315079a0bb411581b902420d8c1f082bd06fa030c0b891bf0b5e1f8c817860d093e18040cc40c3802606fc1e68363057a04841268237062a0694364802900f607ac987817701860a543a181a309ea3efc46981c105c23c4a0dfc219040204841b1807b07ce08dc126801303920c9c8ec83410cce4fbc0d081bf03ea078413f9126839307240fa821e839308640e4836300f60f9c00981e101c609fc88c87672159087e100824d00f6048430781a10e860f9c00980e304fe452a10cc20102420d8c03d83e7046e093412480130a6e05b41cf91b503c209fc10381f50c1e06848a54207a23242b43b49126840301ec124821904921d6c0e4c07b07ce004c0f080e304fe)))) (q (q (ReplayFast.packedGroup 6 0x3f82018c01b005100be1fb800c804f004c92f4025840a036200cc22b01ed00560468089004900261218026800b3f0c0cb90b6800700640018257030e0054004800500060004017803f104e0644097402f800206441b940198006011c06c401584b6000a004c0050006011c00480fb02e20e44195825b007900260018047000a00040c48191002a097400c806f2656002200cc04706be024c0338391039a023a00acfa1213e42cc991829b00de059a004cfab1f7e0bf47e440058006021c00182570006010c048806d088a00140008019001214f403381e5106a005401782df211e4d9c85d402f8006000417183b721664d9c84540098032000c021809100da514c2228009000a000406692c302a6036435b814d005e3ecc17182de805f063485390c7012a41e200cc9c5000a05c41c8805a802b429c8848769222500261288002800b000c22b800f0086000400e92c3049e111418783d5055e001403080fb25b610240a9809900a2052c15e80ac800b000c00e824f055e001c127801d01ee028a001c003003a001400e80d90012182430a864f0006003c0008277002a00c4106816d0cce0d240c781ab1d863a54990853f062e084c10788010e3e1a8200ac2770012182430a80010cee063c0a481ab0cde4c840178ee48013000c0ea800f003a001c00083270032052406c8277031e345c27a929f239a019c17d801500124f4c2448abe8063063c76b401980060074002c30f01fd000e00186770316001400c8ecf05fa3ad433b818b003a00c42bc85571dca4734974802e8033006414990e1116e44c43b187d5225d00c6033929e800b000c33b818b000e19bc0188019052643847039131000a239a018c677031619bc0038ecf1a2e3b9417e8eb5000a00be3b18ee2800b182430a801d0a62295439f8579080e06c41ec848b02a9000e00080031d9e3b5c0028003005e0ac4767402f80063b5c0178ecf006200cc213403182e200d2017c0031dae007400080fb02e200c401780351d8500be0018ed70002007407d8031064e345c76780070822056c213827b00ce088431f802f038a507c029812d057e3a2c7258275236a298c52f87311dc500c676780058cce198433286631d2a3b8476183c3062e12b429f81588007001c00080311c0e447c00291e71f7e23a40c280572202000c898802f0cce1c74845402f80ae22440ad827b00ce088409b855e8007001c703818500ae440431f801d0cc605b40ad827b00ce08842a6848d038a44940968f17057e000c13a91b514c6297c398912e800b00040e5866500824724a2388b70606422c29e91311ee20c5c017821310020344002402f839622dc898944700ce472484591d721c200bc00e8001032623a410984350baa1ff412a82d70fe20de40014031806200e40e5820d0cca0c1c02083031ec212c438190ee8083072c0b5820c8073007401980d8806b0dc40fb4033a3ce09da018c307003a0d4c01880fb138a01f2018c30706a6062c00e80010062016c03e847301a500c670a818b000e09ec03385570a9612340e2913f09363c7483591c9006a423c31982750515003606180d880030004809800f006207ec01c9019001a0834803400d807240640009013006207ec237800f1aee35ec0208e81059201647fe801d049e115401988910926476408d80f71dde3e2c333800d2042013c0e08fe7018a3f8a020c03904b6406201cc001202600c40fd8d771af600741278039200e0aec17a8ffd1d024b0c021849301ee046c3af82af204a0f5455a864d03420d74a264039803a0004809803103f611bc6bb8d7b00aa112c0378827251640849b7800b00820bec7778fe302020f9480e40318002404c01c80312032003c6bb8d7b003a020412781d508c203ec740827703363fbc02e8fe305e2012c8a080b308da4ce434b81d7203a0f5481090250dd609aa02ec05f003a03ec00090130072118413b80af1ffa0204007806322820174714826f20c23bbc8d0821d08f5017600e80fb0002404c01c846104ee020403191411d0200c480c824300be067c0ca8447200e02bc7fe8d791aea1fbc3fb9211107a1f6c1a793cb08ce1784079820500ba16ec3668eef10d2211483040638072000480984611d0200c480c824300be067c00e80fb03363fbc13b8447200e02bc7fe8d791aea0b5c1798077204a1fbc3fb8763242220f43ed834f2796119c2f0850f22f2144c9a1405f803a03ec0009013007211847408277010204f40798eee80730004074901280630004809800f08be13d2000c0011ffa02bc01880011ffa00e402f863f00c6401c1728e81243e4b0c0339025022209740b68fef0eca409a031c05f0072000402b8ffc80bf00e40008ffd20320a4c1718e81200e4b0c22190250ec6409a01cc001015e3ff2000c03900020fd425f8307010a0a1c740403980be3a04000844d200e018c810803907ea12fc04584af1e7a1c0c15581608117018c810803900020fd425f816b0275018e01c846f000212b432b8cfb108621c412993cb1fc5017e23180008073017c00084630063018c02f400180be12fc146844f00624064803865307261ba40008cff1ddd00c625f828d20320fd401c8eef077e03d4075846b1d023cf4128844f00d2037c7f19007054a00c47f34039897e0a3412190190c5e000437486f10dde4074810828901e2) (ReplayFast.packedGroup 6 0x512013c001002a061c15b825b07e203741cf83350126010c29686012586007400a802700020adc0518257048e00141e4832d0716515c12d80b3040d009e00e830d0646009a002c01d0002005415b800d00ce028c03780010042061c047825b04ae00a41f98004807700740008021030e019c0478015056e096c1288257129a0c2c17f80a300de00a403f83f3226d0036006801d077500a600a81870109006600e8187011e00545c682d70696046439b87431f3e09747e283f3010900560148001003200541218315030e0adc0bc40198002004400c829d0102003a00cc00105da061c0368001062a006400a8187048640ec00bc2ed056e0f2a00ac001062a0bb40b78029002a116c00b40198002061c00c803b06ba094402080670241010618a82cf0102135201dc0190102000414e801905da004440d8315030e13540b282bd06ae01f404c80ab008e065c7824019803200a600082ed030e01b200cc00100220f3404b8315030e02348d48019074e0d7412892e11dee090c0c0401980020bb4008881b057a0026000829d0e86004403e8099015602d478f400187c6002400c82b1010608540008187019e00a402c80e906b100a674383b9062611d41b28e9b03ea37aa004c009003302040004009842a00040c38083000e00a410283e3019e00241ac805f0032015411f80d68053081402c821503f201ac57b4001803a00ec1f18001030e0104004802903c60ec41c78389059900a60008041005201f404e80290e8601641b5914680830f8c0208009006901061f1802903f601641ac400180020f8a015c3af0056089c0624001805207341c283c1001200d402c806f06b2022422f800101923b840768f7e800301bc1da82cd01621d6c40f802900b2029c0c3833d114e037c0398001008a0534111807904be026c02682f30dee039c065914a8053012c01483b307c60854189837b0082047c0928075015201a400481f500ee0cf404380d1019205ca03bc75b00d210fc102823e80eb0f8c10a837b00e90106971837b01364682014c18700822ad402581b70eea06c40c391a1262600a48a09425020e1acc236807680830f8c1bd80410052229c14b404b87c60814025806b86f6456403a404b803a2dba01fc171009500760f3801d03da00fc06c80c315ed00fe03d803e809707ec035400f801e012a01ec00f0079032e00780ca81af003c08a402f805e06f2069c02f03e5030600780c081a3003c1c940cd801e0c9a02bc00f00ad028601780a08193003c09540c7805e0e82062c02f050902e60078298816700bc3af40ad801e02b2057c00f01b5028e0078234813b003c0e3409b801e500a04cc00f02ed025e0179378812b00bc8284091801e0ab2045c02f0a5102260178282810f003c01780c6810b003c521407d801e1b2203cc00f189901de01785ae80eb003c162406f801e038a035c02f03ed01a6017806900d6077202fc02f00bd01b615b881480c7019c0494061801e05b202fc473082a0772004c00f0011007600e81ef01b101762ad800280b707d41734059801e1e82023c00f008d015e0d8839a80a30e94200404f8186150a020c07b122100a603d8efa804f05ac5c0402582d62c2a00dc0d50649004e1e98078801f0b0c0178051009e0b540128041001e004c02b81cd03ee31bc02c80fb004e016c040801b019e00a461b83c1175e1aa462c405b986e0e3c2188c6480b3009400980591519015601781b700a90166027802500ae31bc02882d5008207b45b78c37071e0c4c605837d1ba6319401781b716de015461b405780260094546802524b1014603380250026090c02b805905864d54546800f00260094027886918de1d0c0f68b69168e16f40284059809e003c03380570e86090c0128041002601641ca8c3517ee30c453a886908ea0d9408b81470b7a42bc17e820880b30094020801300b5015e01280410026015c02c805b858629d40fc8ade80b300bc02b800f0486001c03380250082013c00981cd072a0ec408f81f7186a30c453a81350e6207b45ab8075019e026c57c871505cd015e01282c326aa49840098a8d004b004c012405587a24de40ed82c102de02e40bd4045814e0b34022814080a700bc0fb82390069014608b8209028e0bf421082a91f7501061618041040a0c1400980c880830c1400980c900a60104028808118c90146027805105aa053402981f9068a056c04182c710f6217c3ee88c1033a043c57b8c6f023e302c399811c80a3014c020805080a70c1411f804f18de019c6328731068a055c605802f001e090c0038067002607e40f68af716de073408f80cf00ea04d404d88350da60d1a028c06718c901060278c6f0e6216f41a288590081013e017800f036208bc0fb404b85ae030c09f8743009e044c0fc8b050502012c58d404f83f22c4c0278dd305aa4d541fb404f8e72045c16b8743018604fc0fc815715c23134025c4df1f9e07d47dd40478d92035c774403d81c6399c0fc80da805f00f4010822b005e00f6115827b06da00f2020c2bf175d00f601e803f83da036201ec22b004a2dba01dc20516dd00e61d382ed013a3d0201ac01d0af100ce00e817f0002000c0408b8d0296054453c400d8066003406187bb033e07e404b4033818605fc3ad8001001a0f7c7f6819b03ea39fc12d832b202e00dc80882510076)) (q (ReplayFast.packedGroup 5 0xa74001800500ce156400880131cda03040fa80150475004e008800100160c542ac855b00ce0f34001831b000a02e400a803700261d9c97b835d03ea02fa00ac00100160a7400180cd06ba4fbc9e240138002002c18a8559000e020c0028ed7032e07d40f8805b073a01240a140118002002c18a854f000e004401780168023001404183f3061a000c07480b704b23b12006c00d000202041ab82b70002020c001831b000a07e401e80af00de065c74f400d8002002c14e800d0e86000c0028011002600540cd8064802b0004001831b0169004e3a1800100060c6c00280b506d100461ab8000801b00040059355062a0bb414e81b90006061c1d38351059e0b2c0ec82dd002600ac1d191dc8007000c005c01507ed000e0018001062a0bb40088187001602043f191a880170adc000400380020c540088187000646a400580168007000c0038001062a040c1768071030e019c01c8180800700041e68003000e00440c3813f066e06e410d800503ea022c15e839d056e0d2c8df80990061000e0008187001a005400181b905da0f3400d80c7013e0adc04a4003801a061c00a813f010200340c380150032080c0014019801a061c00a8067027d00560108000801b000401080150032020400a801d00020d440c393d323c60c54006401d802a0064040801f00020e9c9c38015030e4f4c93a8023017a009c00e8057001a4bec0274027802a00fc00c4023857a000200fc001074e4e1c00a8019030e0c2c15e808127a602f493a803f003b007400286db015a01f47758e4703263c1200cc001074e00d4299853506ba054c9c3801900c2013c006401980020e9c1ae9387006a143403180e50065005600083a7002a0bcc9c3824320e6019c0028187000622a42ac834302910056121806700020e9c0c38015270e006403080cd0cce008c4548002803301746f7401586ba0002002c0050486007400a8027171a000400c830b02a6008400f802903f22acc6e98ac280530e9c2cd800c803f000400a8021004e00640c3827104ae04fc1d3800d05961dfc18e4019800a090c0028081000200643ad8723003e00a498d831c8053000400c801f0eb600541388251059d007e52a8028803300540008187003200341e4801f099e0b441ab8247065d007e0138001002a00640068005003e1d0c0d8821b0111009e04080048033090c002c0150002061c15b82bd04ae091c12d8005079200648f5833327da0fc4033803b004e1d0c52a82d3069a0242013c01d00020c2c03f85590176038200cc01d000a061c12880010042005401380670eaa023c1678029061600640fc8ab280531d0c0eb83ad0436) (q (ReplayFast.packedGroup 3 0x42c81d8081053a06e4001831b01aa07540fd800f27ca025405082b3074e0022002c007048600040058315001a000c18d8187000a0af41b040058002002c14e800704860b54040800d00060c6c002875b005a138c37b875100a23112003c00100160c5417681b9001a000c18d8005030e001c00880350eb211cc009801500c6034c0cb8017073a014a00bc007037202cc0744015800200440068003063604140308013010600140cb82591d45004e008808300020034001831b000a07e4009806109c639aa009c00100160a7400882d50006001417684730106397c13181f90636398c1f980248023020c000800b062a) (ReplayFast.packedGroup 0 0x14a0014000800b062a00340c383cd012e001c12181810212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32941 : (runProg 6 (evenMask 217) (s32941,get4 s32941 0) p32941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7364,(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z792 8) 16),(R Z4635 u103 103),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1750,Z5599,Z1750,Z1750⟩,⟨(R u49 Z2490 49),Z6620,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z154 8),Z3737,(R Z7604 u64 64),(R u8 Z154 8)⟩,⟨Z1128,Z5003,Z1128,Z1128⟩,⟨Z1949,Z5781,Z1949,Z1949⟩,⟨(R u84 Z2664 84),(R Z6778 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z429,Z4096,(R Z7775 u64 64),Z429⟩,⟨Z1358,Z5160,Z1358,Z1358⟩,⟨(R u45 Z2095 45),Z6000,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2872,Z6984,Z2872,Z2872⟩⟩,⟨⟨Z562,Z4363,Z562,Z562⟩,⟨(R u93 Z1490 93),(R Z5288 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6368,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),(R Z7171 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7394 u64 64),(R u65 Z31 65)⟩,⟨Z908,Z4703,Z908,Z908⟩,⟨Z1815,(R (R Z5637 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z6681,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,Z7697,(R u65 Z239 65)⟩,⟨(R u88 Z1177 88),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1971,(R (R Z5816 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2743,Z6836,Z2743,Z2743⟩⟩,⟨⟨Z488,Z4152,Z7809,Z488⟩,⟨Z1396,Z5208,Z1396,Z1396⟩,⟨Z2161,Z6060,Z2161,Z2161⟩,⟨Z2916,Z7029,Z2916,Z2916⟩⟩,⟨⟨Z594,Z4442,Z594,Z594⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7247 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7517,(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4916,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u108 Z1846 108),(R Z5683 u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2552 113),(R Z6710 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3858,Z7728,(R Z296 u72 72)⟩,⟨(R u88 Z1242 88),Z5069,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2031,(R (R Z5849 u63 63) u127 127),Z2031,Z2031⟩,⟨Z2780,Z6854,Z2780,Z2780⟩⟩,⟨⟨Z509,(R (R Z4188 u63 63) u127 127),Z7844,Z509⟩,⟨Z1419,Z5231,Z1419,Z1419⟩,⟨(R Z2210 u44 44),Z6140,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2994 u124 124),Z7084,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4527,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1556 29),Z5501,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),Z6534,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3341,Z7278,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,Z7542,(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4962,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1862 108),Z5733,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2602 113),Z6756,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4052,(R Z7747 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,Z5129,Z1323,Z1323⟩,⟨Z2047,Z5960,Z2047,Z2047⟩,⟨(R Z2836 u103 103),(R Z6880 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z542,Z4248,Z542,Z542⟩,⟨(R u84 Z1453 84),Z5256,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2269 108),(R Z6230 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3051 u127 127),(R Z7136 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4584,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5560 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2393 45),Z6578,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3458,Z7318,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7371,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z797 8) 16),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1760,Z5606,Z1760,Z1760⟩,⟨(R u113 Z2506 113),(R Z6628 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3756,Z7610,(R u84 Z177 84)⟩,⟨(R u88 Z1137 88),Z5008,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1954,(R Z5789 u103 103),Z1954,Z1954⟩,⟨(R Z2675 u124 124),Z6801,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4114,(R Z7786 u64 64),(R u65 Z446 65)⟩,⟨Z1365,(R Z5167 u103 103),Z1365,Z1365⟩,⟨(R u109 Z2122 109),Z6012,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,Z7004,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z566 16),Z4375,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1494 93),Z5294,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),Z6372,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3196,Z7183,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z7490,(R u1 Z36 1)⟩,⟨Z934,Z4715,Z934,Z934⟩,⟨Z1821,Z5648,Z1821,Z1821⟩,⟨Z2522,(R Z6686 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z261 8),Z3818,Z7706,(R u8 Z261 8)⟩,⟨(R u88 Z1182 88),(R (R Z5050 u63 63) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1975,(R Z5824 u103 103),Z1975,Z1975⟩,⟨Z2754,Z6840,Z2754,Z2754⟩⟩,⟨⟨Z496,(R Z4160 u103 103),Z7813,Z496⟩,⟨Z1404,Z5216,Z1404,Z1404⟩,⟨(R u108 Z2166 108),Z6082,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2933 113),(R Z7036 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u108 Z606 108),Z4462,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1528 93),Z5449,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6444,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3316 u124 124),Z7252,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,Z7525,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4923,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1850,Z5700,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6729,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3864,(R Z7732 u64 64),Z300⟩,⟨(R u29 Z1255 29),Z5093,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,(R (R Z5859 u63 63) u127 127),Z2035,Z2035⟩,⟨Z2784,Z6859,Z2784,Z2784⟩⟩,⟨⟨Z518,Z4210,(R Z7848 u64 64),Z518⟩,⟨(R u60 Z1426 60),(R Z5239 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2214 u44 44),Z6156,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2998 u124 124),Z7089,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4536,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),Z5516,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6546,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,(R Z7282 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,Z7552,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4979,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5745,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z6761,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4062,(R Z7758 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1336,Z5138,Z1336,Z1336⟩,⟨Z2051,Z5968,Z2051,Z2051⟩,⟨Z2840,Z6912,Z2840,Z2840⟩⟩,⟨⟨Z546,Z4318,Z546,Z546⟩,⟨(R u29 Z1470 29),Z5261,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2275 108),Z6256,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u60 Z3067 60),Z7147,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4592 u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),Z6588,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,Z7345,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7375,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,(R (R Z5616 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3762,Z7625,(R Z189 u72 72)⟩,⟨Z1148,Z5017,Z1148,Z1148⟩,⟨Z1961,Z5796,Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z6813,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z469,(R (R Z4119 u63 63) u127 127),Z7794,Z469⟩,⟨Z1375,Z5176,Z1375,Z1375⟩,⟨Z2145,Z6020,Z2145,Z2145⟩,⟨(R u88 Z2882 88),Z7012,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4420 u63 63) u127 127),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1498 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),Z6388,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3207,Z7207,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7495,(R u1 Z40 1)⟩,⟨(R Z959 u20 20),(R (R Z4730 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1828,Z5656,Z1828,Z1828⟩,⟨(R u49 Z2526 49),Z6696,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3827,Z7710,Z281⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5059,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1987,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1987,Z1987⟩,⟨Z2768,Z6845,Z2768,Z2768⟩⟩,⟨⟨Z500,Z4174,(R Z7817 u64 64),Z500⟩,⟨Z1409,(R (R Z5221 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u108 Z2176 108),(R Z6100 u64 64),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2958 60),Z7055,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4467 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z5468,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6504,Z2329,Z2329⟩,⟨Z3325,Z7260,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3671,Z7533,Z87⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4930,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6743,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3874,Z7738,(R u8 Z309 8)⟩,⟨(R u93 Z1292 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2039 8),(R (R Z5868 u63 63) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2791,Z6869,Z2791,Z2791⟩⟩,⟨⟨Z531,Z4220,Z531,Z531⟩,⟨Z1440,Z5243,Z1440,Z1440⟩,⟨(R u108 Z2220 108),Z6184,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u60 Z3009 60),Z7096,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z724,(R (R Z4552 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1591 93),Z5527,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),Z6556,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3412,(R Z7292 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7562,(R u65 Z125 65)⟩,⟨Z1101,Z4986,Z1101,Z1101⟩,⟨Z1930,Z5759,Z1930,Z1930⟩,⟨(R u113 Z2616 113),Z6768,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4074,Z7766,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1347,Z5143,Z1347,Z1347⟩,⟨Z2073,Z5980,Z2073,Z2073⟩,⟨Z2852,Z6946,Z2852,Z2852⟩⟩,⟨⟨Z551,Z4332,Z551,Z551⟩,⟨(R u29 Z1477 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2283 108),Z6284,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7151 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z784 16),Z4608,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5580 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6600 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3489,Z7353,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R Z7387 u64 64),(R u65 Z27 65)⟩,⟨Z883,(R (R Z4671 u63 63) u127 127),Z883,Z883⟩,⟨Z1791,(R Z5628 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2514 113),Z6674,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,Z7689,(R u65 Z226 65)⟩,⟨(R Z1171 u24 24),Z5025,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1966,Z5807,Z1966,Z1966⟩,⟨(R u113 Z2726 113),Z6830,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,Z4132,Z7804,Z478⟩,⟨Z1383,(R (R Z5186 u63 63) u127 127),Z1383,Z1383⟩,⟨(R Z2157 u44 44),(R Z6028 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u88 Z2886 88),Z7022,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z579,Z4434,Z579,Z579⟩,⟨(R u29 Z1503 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),Z6408,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3305,Z7239,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7512,(R u1 Z44 1)⟩,⟨(R u84 Z970 84),Z4910,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,Z5666,Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6704,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3831,Z7721,Z291⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z5065 u103 103),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1999,(R (R Z5842 u63 63) u127 127),Z1999,Z1999⟩,⟨Z2774,Z6850,Z2774,Z2774⟩⟩,⟨⟨Z504,Z4183,(R Z7839 u64 64),Z504⟩,⟨Z1413,(R Z5227 u103 103),Z1413,Z1413⟩,⟨Z2182,Z6131,Z2182,Z2182⟩,⟨Z2965,Z7065,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4518,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5484 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),Z6520,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,Z7268,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,Z7537,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4935,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u108 Z1858 108),(R (R Z5724 u63 63) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2588 49),Z6748,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3878,Z7743,Z343⟩,⟨Z1309,Z5123,Z1309,Z1309⟩,⟨(R u8 Z2043 8),(R Z5950 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2809 u63 63),Z6875,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z536,Z4236,Z536,Z536⟩,⟨Z1445,Z5248,Z1445,Z1445⟩,⟨(R u108 Z2224 108),Z6212,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7124,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z768,(R Z4560 u103 103),Z768,Z768⟩,⟨(R u88 Z1637 88),(R (R Z5541 u63 63) u127 127),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2365 109),(R Z6566 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3422,Z7311,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R Z7587 u64 64),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),Z4995,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1945,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1945,Z1945⟩,⟨(R u60 Z2633 60),Z6774,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4086,Z7771,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1354,(R Z5149 u103 103),Z1354,Z1354⟩,⟨(R (R Z2081 u72 72) u103 103),Z5992,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2867,Z6951,Z2867,Z2867⟩⟩,⟨⟨Z558,Z4354,Z558,Z558⟩,⟨(R u93 Z1486 93),Z5283,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z6291 u64 64),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7166 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4624 u103 103),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1735,Z5592,Z1735,Z1735⟩,⟨(R u108 Z2473 108),Z6612,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3496,Z7359,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7365,(R u1 Z5 1)⟩,⟨(R u16 Z793 16),(R Z4636 u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1751,(R Z5600 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2491 49),Z6624,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3738,Z7607,(R u8 Z159 8)⟩,⟨(R u88 Z1133 88),(R Z5004 u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1950,(R (R Z5782 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u84 Z2667 84),Z6796,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z434 65),Z4104,Z7782,(R u65 Z434 65)⟩,⟨Z1359,Z5161,Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z6006,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2873 88),Z6986,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z563,(R (R Z4366 u63 63) u127 127),Z563,Z563⟩,⟨(R u93 Z1491 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6369,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),(R Z7172 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7395,(R u65 Z32 65)⟩,⟨(R u84 Z920 84),(R (R Z4706 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1817 u103 103),(R (R Z5642 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),Z6682,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3800,Z7699,Z244⟩,⟨(R u88 Z1179 88),(R (R Z5041 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1972,(R Z5819 u103 103),Z1972,Z1972⟩,⟨Z2748,Z6837,Z2748,Z2748⟩⟩,⟨⟨Z489,Z4155,Z7810,Z489⟩,⟨Z1400,Z5210,Z1400,Z1400⟩,⟨(R Z2162 u44 44),Z6070,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2921 113),(R Z7030 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z595 108),Z4444,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1509 29),Z5439,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z6430,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7248,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7520,(R u65 Z65 65)⟩,⟨(R u84 Z1018 84),Z4917,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1847,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6712 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3860,(R Z7729 u64 64),(R Z297 u72 72)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5071,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2032,(R (R Z5852 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2781,(R Z6855 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z510,Z4194,(R Z7845 u64 64),Z510⟩,⟨(R u60 Z1420 60),Z5233,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2211 u44 44),Z6148,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2995 u124 124),Z7085,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z696,Z4528,Z696,Z696⟩,⟨(R u29 Z1564 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),Z6536,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,Z7279,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,Z7543,(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),Z4964,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u108 Z1864 108),Z5736,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2603 113),Z6758,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4054,Z7754,(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨(R u8 Z2048 8),Z5962,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6882 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z543,(R (R Z4250 u63 63) u127 127),Z543,Z543⟩,⟨(R u84 Z1456 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2270 108),(R Z6232 u64 64),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u60 Z3054 60),Z7137,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z776,(R (R Z4587 u63 63) u127 127),Z776,Z776⟩,⟨Z1659,(R Z5561 u103 103),Z1659,Z1659⟩,⟨(R u45 Z2395 45),Z6580,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R Z7319 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,Z7372,(R u65 Z20 65)⟩,⟨(R u16 Z800 16),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1761,(R (R Z5607 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6654,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3758,(R Z7611 u64 64),(R u84 Z181 84)⟩,⟨Z1139,Z5010,Z1139,Z1139⟩,⟨Z1956,(R Z5791 u103 103),Z1956,Z1956⟩,⟨Z2681,(R Z6805 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z4115,Z7789,(R u65 Z447 65)⟩,⟨Z1368,(R Z5168 u103 103),Z1368,Z1368⟩,⟨Z2133,Z6014,Z2133,Z2133⟩,⟨Z2878,(R Z7008 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z567,(R Z4392 u103 103),Z567,Z567⟩,⟨(R u93 Z1495 93),Z5296,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2305 45),Z6380,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3199,(R Z7187 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7491,(R u1 Z37 1)⟩,⟨Z936,(R (R Z4718 u63 63) u127 127),Z936,Z936⟩,⟨Z1822,(R (R Z5649 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u49 Z2523 49),(R Z6688 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3821,Z7707,(R u8 Z262 8)⟩,⟨(R u88 Z1184 88),(R (R Z5053 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1976,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1976,Z1976⟩,⟨Z2757,Z6842,Z2757,Z2757⟩⟩,⟨⟨Z497,Z4163,(R Z7814 u64 64),Z497⟩,⟨Z1406,Z5217,Z1406,Z1406⟩,⟨Z2171,Z6084,Z2171,Z2171⟩,⟨Z2946,Z7039,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z607 108),Z4463,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1529 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),(R Z6448 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R Z7256 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,Z7529,(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),Z4924,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1851,(R (R Z5701 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z6730 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3866,Z7733,(R u8 Z302 8)⟩,⟨(R u93 Z1281 93),Z5098,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2036,(R (R Z5862 u63 63) u127 127),Z2036,Z2036⟩,⟨Z2785,Z6860,Z2785,Z2785⟩⟩,⟨⟨Z519,Z4211,(R Z7850 u64 64),Z519⟩,⟨(R u60 Z1429 60),Z5240,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2217 108),(R Z6167 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2999,Z7091,Z2999,Z2999⟩⟩,⟨⟨(R Z720 u80 80),Z4547,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6548,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R Z7556 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4980,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R (R Z5746 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z6762,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4064,Z7761,(R u8 Z357 8)⟩,⟨Z1341,Z5139,Z1341,Z1341⟩,⟨Z2067,Z5974,Z2067,Z2067⟩,⟨Z2841,Z6927,Z2841,Z2841⟩⟩,⟨⟨Z547,Z4326,Z547,Z547⟩,⟨(R u29 Z1471 29),Z5263,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2277 108),Z6260,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7148,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z781 16),Z4595,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5571 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6592,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,Z7349,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R Z7376 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z5621,Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6668,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3763,(R Z7626 u64 64),Z194⟩,⟨Z1161,(R (R Z5020 u63 63) u127 127),Z1161,Z1161⟩,⟨Z1962,Z5800,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6815,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z471,(R (R Z4120 u63 63) u127 127),(R Z7795 u64 64),Z471⟩,⟨Z1377,(R (R Z5177 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2153,Z6022,Z2153,Z2153⟩,⟨Z2883,Z7013,Z2883,Z2883⟩⟩,⟨⟨Z573,Z4422,Z573,Z573⟩,⟨(R u93 Z1499 93),Z5305,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6392,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,Z7209,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,Z7497,(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R (R Z4731 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,Z5658,Z1830,Z1830⟩,⟨(R u49 Z2529 49),(R Z6700 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3828,(R Z7711 u64 64),Z282⟩,⟨(R u88 Z1229 88),Z5060,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1989,(R Z5833 u103 103),Z1989,Z1989⟩,⟨Z2769,Z6846,Z2769,Z2769⟩⟩,⟨⟨Z501,Z4175,Z7835,Z501⟩,⟨Z1410,Z5223,Z1410,Z1410⟩,⟨(R u108 Z2177 108),Z6113,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u60 Z2959 60),Z7057,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4468 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3326,(R Z7264 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7534,Z88⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4931,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u108 Z1855 108),(R (R Z5716 u63 63) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2578 49),Z6744,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3875,Z7739,(R u8 Z310 8)⟩,⟨(R u93 Z1293 93),Z5116,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2040 8),(R (R Z5871 u63 63) u127 127),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2794,Z6871,Z2794,Z2794⟩⟩,⟨⟨Z533,(R Z4224 u103 103),Z533,Z533⟩,⟨(R u84 Z1441 84),Z5245,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2221 108),Z6192,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z3025 u63 63),Z7105,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u16 Z729 16),Z4555,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1593 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z6560,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3413,Z7307,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7564,(R u65 Z126 65)⟩,⟨Z1102,(R (R Z4990 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1936,(R (R Z5760 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z6769,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4078,(R Z7767 u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1349,Z5144,Z1349,Z1349⟩,⟨(R (R Z2078 u72 72) u103 103),Z5986,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6948,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z555,Z4336,Z555,Z555⟩,⟨(R u29 Z1483 29),Z5279,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2286 108),Z6288,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7158,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4615,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5583 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2466 108),Z6606,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3491,Z7354,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,Z7390,(R u65 Z28 65)⟩,⟨(R Z904 u20 20),(R (R Z4672 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1812 u103 103),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),Z6676,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,Z7691,(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),(R (R Z5028 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,Z5809,Z1967,Z1967⟩,⟨Z2731,Z6831,Z2731,Z2731⟩⟩,⟨⟨Z480,Z4146,Z7805,Z480⟩,⟨Z1389,Z5188,Z1389,Z1389⟩,⟨(R Z2158 u44 44),Z6030,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2887,Z7025,Z2887,Z2887⟩⟩,⟨⟨(R u16 Z582 16),Z4435,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1504 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6412,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,Z7240,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7513,(R u1 Z45 1)⟩,⟨(R u84 Z972 84),Z4911,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1839 u44 44),Z5667,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2549 113),(R Z6706 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,Z3837,(R Z7722 u64 64),Z293⟩,⟨(R u88 Z1236 88),Z5066,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2001,Z5845,Z2001,Z2001⟩,⟨Z2775,Z6851,Z2775,Z2775⟩⟩,⟨⟨Z506,Z4184,Z7840,Z506⟩,⟨Z1414,Z5228,Z1414,Z1414⟩,⟨Z2187,Z6132,Z2187,Z2187⟩,⟨Z2989,Z7066,Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4519,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5493 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z6524,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,Z7269,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7538 u64 64),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4936 u63 63) u127 127),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u108 Z1859 108),(R Z5727 u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2589 49),Z6753,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3879,Z7744,(R Z347 u72 72)⟩,⟨Z1317,Z5125,Z1317,Z1317⟩,⟨Z2044,Z5954,Z2044,Z2044⟩,⟨Z2810,Z6876,Z2810,Z2810⟩⟩,⟨⟨Z537,Z4240,Z537,Z537⟩,⟨(R u84 Z1447 84),(R Z5250 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2225 108),Z6214,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7126,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4563,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u88 Z1641 88),(R (R Z5550 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2382,(R Z6568 u64 64),Z2382,Z2382⟩,⟨Z3427,Z7312,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,Z7589,(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z4997,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1946,Z5770,Z1946,Z1946⟩,⟨(R u60 Z2639 60),Z6775,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4087,Z7772,(R (R u8 Z376 8) u24 24)⟩,⟨Z1355,Z5153,Z1355,Z1355⟩,⟨(R Z2082 u72 72),Z5994,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2868,Z6953,Z2868,Z2868⟩⟩,⟨⟨Z559,Z4355,Z559,Z559⟩,⟨(R u93 Z1487 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z6292 u64 64),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3158,Z7167,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z789 16),(R Z4627 u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1736,Z5593,Z1736,Z1736⟩,⟨Z2475,Z6613,Z2475,Z2475⟩,⟨Z3498,Z7360,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7368,(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z794 8) 16),(R Z4643 u103 103),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1756,Z5601,Z1756,Z1756⟩,⟨(R u49 Z2494 49),(R Z6625 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3739,Z7608,(R Z165 u20 20)⟩,⟨(R u88 Z1134 88),Z5005,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1951,(R (R Z5785 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u84 Z2670 84),Z6797,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4107,Z7784,(R u65 Z440 65)⟩,⟨Z1360,Z5163,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z6008,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2875 88),Z6987,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z564,(R (R Z4367 u63 63) u127 127),Z564,Z564⟩,⟨(R u93 Z1492 93),Z5292,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2301 45),Z6370,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3183,Z7177,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7396 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z923 84),(R (R Z4707 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u113 Z2520 113),Z6683,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z247,Z3813,Z7703,Z247⟩,⟨(R u88 Z1180 88),(R (R Z5046 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1973,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1973,Z1973⟩,⟨Z2749,(R Z6838 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z491,Z4156,(R Z7811 u64 64),Z491⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨(R u108 Z2164 108),Z6072,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2927 113),Z7032,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u108 Z600 108),Z4451,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1510 29),Z5441,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3314 u127 127),Z7249,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,Z7522,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4919,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1848,(R (R Z5692 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z6720,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,Z3861,Z7730,Z298⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5072 u63 63) u127 127),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2033,Z5853,Z2033,Z2033⟩,⟨Z2782,Z6857,Z2782,Z2782⟩⟩,⟨⟨Z511,Z4198,Z7846,Z511⟩,⟨(R u60 Z1423 60),(R (R Z5234 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2212 u44 44),Z6150,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2996 u124 124),Z7086,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z714,Z4534,Z714,Z714⟩,⟨(R u29 Z1565 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2339 45),Z6538,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3352,Z7280,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,Z7544,(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),(R (R Z4965 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1867,(R (R Z5737 u63 63) u127 127),Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z6759,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4055,Z7756,(R Z352 u103 103)⟩,⟨Z1329,Z5133,Z1329,Z1329⟩,⟨(R u8 Z2049 8),Z5964,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6883 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z544,(R (R Z4251 u63 63) u127 127),Z544,Z544⟩,⟨(R Z1462 u124 124),Z5259,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2272 108),Z6244,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u60 Z3056 60),(R Z7144 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4588 u63 63) u127 127),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5562 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),Z6582,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3462,Z7323,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7373,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R u113 Z2508 113),Z6656,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3759,Z7618,(R u84 Z183 84)⟩,⟨Z1140,(R (R Z5011 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1957,(R Z5792 u103 103),Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6809,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z4116,(R Z7790 u64 64),Z455⟩,⟨Z1369,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1369,Z1369⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨(R u88 Z2879 88),Z7010,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z568,(R (R Z4418 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1496 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z6382,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3205,Z7204,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7492,(R u1 Z38 1)⟩,⟨Z953,(R (R Z4719 u63 63) u127 127),Z953,Z953⟩,⟨Z1824,(R (R Z5652 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6692,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3823,Z7708,(R u8 Z263 8)⟩,⟨Z1186,(R (R Z5056 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1983,(R Z5828 u103 103),Z1983,Z1983⟩,⟨Z2759,Z6843,Z2759,Z2759⟩⟩,⟨⟨Z498,Z4164,Z7815,Z498⟩,⟨Z1407,Z5218,Z1407,Z1407⟩,⟨(R u108 Z2174 108),Z6092,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u60 Z2950 60),Z7047,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u108 Z611 108),Z4464,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1530 93),Z5459,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z6496,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,Z7257,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7530 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z4926,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1852 108),(R (R Z5704 u63 63) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2558 113),Z6738,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3868,Z7735,(R u8 Z303 8)⟩,⟨(R u93 Z1286 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2037 8),Z5864,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2786,Z6861,Z2786,Z2786⟩⟩,⟨⟨Z522,Z4212,(R Z7851 u64 64),Z522⟩,⟨(R u60 Z1432 60),Z5241,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2218 108),(R Z6168 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u60 Z3002 60),Z7092,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4550 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5524 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6550,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,(R Z7286 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z7559,(R u65 Z117 65)⟩,⟨Z1091,Z4981,Z1091,Z1091⟩,⟨(R Z1920 u103 103),(R (R Z5749 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6763 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4066,(R Z7762 u64 64),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1343,(R Z5140 u103 103),Z1343,Z1343⟩,⟨Z2068,Z5976,Z2068,Z2068⟩,⟨Z2843,Z6930,Z2843,Z2843⟩⟩,⟨⟨Z548,Z4327,Z548,Z548⟩,⟨(R u29 Z1473 29),Z5264,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2279 108),Z6272,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7149,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4603,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5576 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6596,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3471,Z7351,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7383,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,Z5623,Z1788,Z1788⟩,⟨(R u113 Z2512 113),(R Z6670 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R Z7632 u64 64),(R u1 Z195 1)⟩,⟨Z1167,(R Z5021 u103 103),Z1167,Z1167⟩,⟨Z1963,(R (R Z5801 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u113 Z2714 113),(R Z6817 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z472,Z4124,(R Z7796 u64 64),Z472⟩,⟨Z1378,(R (R Z5182 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2154,Z6024,Z2154,Z2154⟩,⟨(R u88 Z2884 88),Z7014,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 Z576 16),Z4426,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1501 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6396,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,Z7221,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7498,(R u1 Z42 1)⟩,⟨Z962,(R (R Z4732 u63 63) u127 127),Z962,Z962⟩,⟨Z1831,Z5661,Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z6701,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3829,Z7718,Z283⟩,⟨(R u88 Z1231 88),Z5062,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1994,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1994,Z1994⟩,⟨Z2771,(R Z6847 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z502,Z4176,(R Z7836 u64 64),Z502⟩,⟨Z1411,Z5224,Z1411,Z1411⟩,⟨(R u108 Z2178 108),Z6115,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z2961 60),Z7060,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4511 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),Z5476,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z6514,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z7266,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,Z7535,(R u1 Z89 1)⟩,⟨(R u84 Z1030 84),Z4932,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1856,(R Z5717 u103 103),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6746,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3876,(R Z7740 u64 64),Z320⟩,⟨Z1304,Z5118,Z1304,Z1304⟩,⟨Z2041,Z5874,Z2041,Z2041⟩,⟨Z2797,Z6872,Z2797,Z2797⟩⟩,⟨⟨Z534,Z4227,Z534,Z534⟩,⟨Z1442,(R (R Z5246 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u108 Z2222 108),Z6200,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3045,(R Z7106 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z750,Z4556,Z750,Z750⟩,⟨Z1606,(R Z5534 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z6562,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3417,Z7309,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R Z7566 u64 64),(R u65 Z127 65)⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨Z1937,(R Z5761 u103 103),Z1937,Z1937⟩,⟨Z2626,Z6770,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z366 8),Z4083,(R Z7768 u64 64),(R u8 Z366 8)⟩,⟨Z1350,Z5146,Z1350,Z1350⟩,⟨(R (R Z2079 u72 72) u103 103),Z5988,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6949,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z556,(R Z4340 u103 103),Z556,Z556⟩,⟨(R u93 Z1484 93),Z5280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z6289 u64 64),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7162 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4619 u63 63) u127 127),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1712,(R (R Z5586 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u108 Z2467 108),Z6608,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3493,Z7356,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3568,(R Z7391 u64 64),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),(R (R Z4691 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1813 u103 103),Z5633,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),Z6678,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,Z7695,(R u65 Z232 65)⟩,⟨(R Z1173 u24 24),(R Z5030 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1968,(R (R Z5810 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2734,Z6833,Z2734,Z2734⟩⟩,⟨⟨Z483,Z4148,Z7806,Z483⟩,⟨Z1394,(R (R Z5189 u63 63) u127 127),Z1394,Z1394⟩,⟨(R Z2159 u44 44),Z6036,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2893,(R Z7026 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z589 u44 44),(R Z4439 u103 103),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1505 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6416,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3310,Z7242,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7514,(R u65 Z62 65)⟩,⟨Z979,Z4912,Z979,Z979⟩,⟨(R Z1840 u44 44),(R (R Z5671 u63 63) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2550 113),(R Z6708 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3854,Z7723,(R Z294 u72 72)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5067,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2002,(R (R Z5846 u63 63) u127 127),Z2002,Z2002⟩,⟨Z2777,Z6852,Z2777,Z2777⟩⟩,⟨⟨Z507,(R (R Z4186 u63 63) u127 127),(R Z7841 u64 64),Z507⟩,⟨Z1416,Z5229,Z1416,Z1416⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨Z2991,(R Z7067 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4522 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z6528,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3337,Z7270,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,Z7540,(R u1 Z99 1)⟩,⟨(R u84 Z1035 84),Z4955,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1860,(R Z5730 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6754,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3881,Z7745,(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,(R (R Z5126 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u8 Z2045 8),Z5956,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6877 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z539,Z4246,Z539,Z539⟩,⟨(R u84 Z1450 84),Z5253,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,Z6224,Z2235,Z2235⟩,⟨(R Z3049 u124 124),(R Z7127 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4576,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1647 88),Z5554,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2383 45),Z6570,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3439,Z7314,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7596 u64 64),Z141⟩,⟨(R u88 Z1124 88),(R (R Z5001 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1947,(R (R Z5773 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u60 Z2645 60),Z6776,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z406,(R Z4091 u103 103),Z7773,Z406⟩,⟨Z1356,(R (R Z5156 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R u88 Z2870 88),Z6955,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z560,Z4356,Z560,Z560⟩,⟨(R u93 Z1488 93),(R Z5286 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6360,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨(R Z3179 u64 64),Z7168,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4628 u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1737,Z5594,Z1737,Z1737⟩,⟨(R u108 Z2478 108),Z6615,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3500,(R Z7361 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R Z7369 u64 64),(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z795 8) 16),(R Z4644 u103 103),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1759,Z5603,Z1759,Z1759⟩,⟨(R u49 Z2505 49),(R Z6626 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3741,Z7609,(R u84 Z175 84)⟩,⟨(R u88 Z1135 88),Z5007,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1953,(R (R Z5788 u63 63) u127 127),Z1953,Z1953⟩,⟨(R u84 Z2673 84),Z6798,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z441 65),Z4108,Z7785,(R u65 Z441 65)⟩,⟨Z1362,(R (R Z5164 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u109 Z2121 109),Z6010,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2876 88),Z6990,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z565,(R (R Z4368 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1493 93),Z5293,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),Z6371,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3195,Z7182,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7397 u64 64),Z35⟩,⟨Z926,(R (R Z4708 u63 63) u127 127),Z926,Z926⟩,⟨Z1819,(R (R Z5646 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z6684,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3817,(R Z7704 u64 64),(R u8 Z251 8)⟩,⟨(R u88 Z1181 88),Z5047,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1974,(R Z5823 u103 103),Z1974,Z1974⟩,⟨Z2750,Z6839,Z2750,Z2750⟩⟩,⟨⟨Z492,(R Z4159 u103 103),Z7812,Z492⟩,⟨Z1403,Z5215,Z1403,Z1403⟩,⟨(R u108 Z2165 108),Z6080,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2928 113),(R Z7035 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4454,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1527 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7251,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,Z7523,(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4920 u63 63) u127 127),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u108 Z1849 108),(R (R Z5697 u63 63) u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2555 113),Z6726,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3863,(R Z7731 u64 64),(R Z299 u72 72)⟩,⟨Z1254,Z5089,Z1254,Z1254⟩,⟨(R u8 Z2034 8),(R (R Z5856 u63 63) u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2783,Z6858,Z2783,Z2783⟩⟩,⟨⟨Z512,Z4203,(R Z7847 u64 64),Z512⟩,⟨Z1425,Z5236,Z1425,Z1425⟩,⟨(R Z2213 u44 44),Z6155,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2997,Z7087,Z2997,Z2997⟩⟩,⟨⟨(R Z718 u80 80),Z4535,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z6540,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3353,Z7281,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R Z7545 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R (R Z4978 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1873 45),(R (R Z5742 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2605 113),Z6760,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4056,Z7757,(R u8 Z354 8)⟩,⟨Z1330,(R (R Z5137 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u8 Z2050 8),Z5966,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6896,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4252 u63 63) u127 127),Z545,Z545⟩,⟨(R u29 Z1468 29),(R Z5260 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2273 108),Z6252,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u60 Z3061 60),Z7146,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4591 u103 103),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z6584,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R Z7331 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,Z7374,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,Z5613,Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3761,(R Z7622 u64 64),(R u84 Z187 84)⟩,⟨Z1146,Z5016,Z1146,Z1146⟩,⟨Z1960,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1960,Z1960⟩,⟨(R u49 Z2694 49),Z6810,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,(R (R Z4118 u63 63) u127 127),(R Z7793 u64 64),Z459⟩,⟨Z1370,Z5174,Z1370,Z1370⟩,⟨Z2144,Z6018,Z2144,Z2144⟩,⟨(R u88 Z2881 88),Z7011,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4419 u63 63) u127 127),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1497 93),Z5299,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2310 45),Z6384,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3206,Z7206,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7493,(R u1 Z39 1)⟩,⟨(R Z958 u20 20),(R (R Z4720 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1825,Z5653,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6695,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3826,Z7709,Z267⟩,⟨Z1200,Z5058,Z1200,Z1200⟩,⟨Z1984,(R Z5830 u103 103),Z1984,Z1984⟩,⟨Z2763,Z6844,Z2763,Z2763⟩⟩,⟨⟨Z499,Z4172,(R Z7816 u64 64),Z499⟩,⟨Z1408,Z5220,Z1408,Z1408⟩,⟨(R u108 Z2175 108),Z6096,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2952,Z7054,Z2952,Z2952⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4466 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z6500,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,Z7259,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,Z7531,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z4929 u103 103),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u108 Z1853 108),(R (R Z5707 u63 63) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2575,Z6742,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z308 8),Z3873,Z7736,(R u8 Z308 8)⟩,⟨(R u93 Z1287 93),Z5104,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2038,(R (R Z5865 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2787,(R Z6862 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z525,Z4219,(R Z7852 u64 64),Z525⟩,⟨(R Z1434 u20 20),Z5242,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u108 Z2219 108),Z6170,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u60 Z3003 60),Z7093,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z722,(R (R Z4551 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6552,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3410,(R Z7291 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R Z7560 u64 64),(R u65 Z118 65)⟩,⟨Z1095,(R Z4983 u103 103),Z1095,Z1095⟩,⟨Z1924,(R (R Z5752 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6766,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4070,(R Z7765 u64 64),(R u8 Z360 8)⟩,⟨Z1345,Z5141,Z1345,Z1345⟩,⟨Z2070,Z5978,Z2070,Z2070⟩,⟨Z2846,(R Z6931 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z550,Z4331,Z550,Z550⟩,⟨(R u29 Z1474 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2281 108),Z6274,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3105,Z7150,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z783 16),Z4607,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5579,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R Z6598 u64 64),Z2435,Z2435⟩,⟨Z3488,(R Z7352 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z7386,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4670 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,(R (R Z5624 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R Z6672 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z7688,(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),Z5022,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1965,(R (R Z5806 u63 63) u127 127),Z1965,Z1965⟩,⟨(R u113 Z2719 113),Z6829,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z475,Z4130,Z7803,Z475⟩,⟨Z1380,Z5185,Z1380,Z1380⟩,⟨Z2156,(R Z6026 u64 64),Z2156,Z2156⟩,⟨(R u88 Z2885 88),(R Z7015 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z577 16),Z4427,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1502 29),Z5308,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R Z6400 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3304,Z7238,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7499,(R u1 Z43 1)⟩,⟨(R u84 Z967 84),Z4904,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,(R (R Z5662 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z6703,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3830,Z7719,Z290⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5064,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1996,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1996,Z1996⟩,⟨Z2772,Z6848,Z2772,Z2772⟩⟩,⟨⟨Z503,Z4182,Z7837,Z503⟩,⟨Z1412,Z5226,Z1412,Z1412⟩,⟨Z2180,Z6128,Z2180,Z2180⟩,⟨(R u60 Z2962 60),Z7064,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4512 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z6516,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3331,Z7267,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,Z7536,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4933,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1857,Z5720,Z1857,Z1857⟩,⟨(R u49 Z2587 49),(R Z6747 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3877,Z7742,Z340⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨Z2042,Z5938,Z2042,Z2042⟩,⟨Z2803,(R Z6873 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z535,Z4228,Z535,Z535⟩,⟨(R u84 Z1444 84),Z5247,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2223 108),Z6204,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7120,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z767,(R Z4559 u103 103),Z767,Z767⟩,⟨(R (R Z1628 u24 24) u64 64),Z5537,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2364 109),Z6564,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3418,Z7310,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,Z7580,(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),Z4992,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,(R Z5764 u103 103),Z1943,Z1943⟩,⟨Z2628,Z6771,Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4084,Z7770,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1353,(R (R Z5147 u63 63) u127 127),Z1353,Z1353⟩,⟨(R (R Z2080 u72 72) u103 103),Z5990,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6950,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4351,Z557,Z557⟩,⟨(R u93 Z1485 93),Z5281,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6290 u64 64),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7165,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4620 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1723,Z5587,Z1723,Z1723⟩,⟨(R u108 Z2472 108),Z6610,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3495,Z7357,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,Z7393,(R u65 Z30 65)⟩,⟨(R Z907 u20 20),(R (R Z4692 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1814 u103 103),Z5636,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R Z7696 u64 64),(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),(R Z5032 u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1969,(R (R Z5813 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2737,Z6835,Z2737,Z2737⟩⟩,⟨⟨Z486,Z4151,(R Z7807 u64 64),Z486⟩,⟨Z1395,(R (R Z5192 u63 63) u127 127),Z1395,Z1395⟩,⟨(R Z2160 u44 44),Z6052,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u49 Z2895 49),Z7028,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z593,(R Z4440 u103 103),Z593,Z593⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7245,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7516,(R u65 Z63 65)⟩,⟨Z988,Z4915,Z988,Z988⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z6709 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3855,Z7725,(R Z295 u72 72)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5068,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2030,Z5848,Z2030,Z2030⟩,⟨Z2778,Z6853,Z2778,Z2778⟩⟩,⟨⟨Z508,(R (R Z4187 u63 63) u127 127),(R Z7842 u64 64),Z508⟩,⟨(R u60 Z1417 60),Z5230,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨(R Z2993 u124 124),Z7082,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z671,Z4526,Z671,Z671⟩,⟨(R u29 Z1555 29),Z5499,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),(R Z6532 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,(R Z7271 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7541,(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),Z4959,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u108 Z1861 108),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2591 49),Z6755,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4051,Z7746,(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,Z5127,Z1322,Z1322⟩,⟨(R u8 Z2046 8),Z5958,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2835 u127 127),Z6879,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z541,Z4247,Z541,Z541⟩,⟨Z1451,Z5254,Z1451,Z1451⟩,⟨Z2241,Z6228,Z2241,Z2241⟩,⟨(R (R Z3050 u124 124) u127 127),Z7132,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4583,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1650 88),(R Z5559 u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2384 45),Z6572,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3456,Z7316,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3735,Z7597,(R u8 Z146 8)⟩,⟨(R u88 Z1125 88),Z5002,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1948,(R (R Z5778 u63 63) u127 127),Z1948,Z1948⟩,⟨(R Z2651 u20 20),Z6777,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z408 1),Z4095,Z7774,(R u1 Z408 1)⟩,⟨Z1357,Z5158,Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z5998,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,Z6957,Z2871,Z2871⟩⟩,⟨⟨Z561,Z4362,Z561,Z561⟩,⟨(R u93 Z1489 93),(R Z5287 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6362,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3180 u64 64),(R Z7169 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4631 u103 103),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1749,(R (R Z5597 u63 63) u127 127),Z1749,Z1749⟩,⟨(R Z2485 u80 80),Z6616,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3501,Z7362,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32941 ok32941)
