import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s15791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 630578720528236552) (lf 57349) (lf 57349)) (lf 131403384938639) (lf 141302345474257) (lf 3383707)) (node (node (lf 900799099506311300) (lf 1107966880112705556) (lf 900799099506311300) (lf 900799099506311300)) (lf 1728707) (lf 13429720636300764741676) (lf 1008918479804039244)) (node (node (lf 14228299922) (lf 1099009158747635744) (lf 14228299922) (lf 14228299922)) (lf 114912724082829) (lf 17248985325) (lf 112155286732828)) (node (node (lf 125355601207458) (lf 882806687940509752) (lf 125355601207458) (lf 125355601207458)) (lf 135804116066455) (lf 3350935) (lf 1144037459110920236))) (node (node (node (lf 1335443) (lf 1153022668803866632) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 8929278100447367282850) (lf 100066497314844)) (node (node (lf 81000833945388945089052676) (lf 828752495148040224) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 963880284776317062) (lf 7449976937) (lf 819734300642738192)) (node (node (lf 5972959255) (lf 1153029267752779812) (lf 5972959255) (lf 5972959255)) (lf 12322920488879004368910) (lf 3162371) (lf 1144024264971190300)) (node (node (lf 8486322024707295297670) (lf 1153030369411907652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 761939) (lf 3227975) (lf 918834384642424884))) (node (node (node (lf 11074117765) (lf 140746615881736) (lf 11074117765) (lf 11074117765)) (lf 3825655861) (lf 15369543845) (lf 92369915838504)) (node (node (lf 11745222795) (lf 17181311008) (lf 11745222795) (lf 11745222795)) (lf 57729796874309) (lf 2007269) (lf 954842291477315600)) (node (node (lf 221203) (lf 96768164036646) (lf 221203) (lf 221203)) (lf 114912656949392) (lf 3522833) (lf 1144006672784982056)) (node (node (lf 97318121824393) (lf 1153035867104346182) (lf 97318121824393) (lf 97318121824393)) (lf 6510321749) (lf 3318163) (lf 963886874261880884))) (node (node (node (lf 13355786375) (lf 1153051256375050252) (lf 13355786375) (lf 13355786375)) (lf 8523341879) (lf 16040911015) (lf 963877534855512118)) (node (node (lf 114908697059465) (lf 140750642249760) (lf 114908697059465) (lf 114908697059465)) (lf 114912455598217) (lf 17114783927) (lf 9371954874934276915216)) (node (node (lf 53330676293661) (lf 140750643134532) (lf 53330676293661) (lf 53330676293661)) (lf 1098999269653364884) (lf 3260711) (lf 139646432870444)) (node (node (lf 3154485291) (lf 140753326932056) (lf 3154485291) (lf 3154485291)) (lf 778327) (lf 3285391) (lf 1144026463994478656)))) (node (node (node (node (lf 1106053) (lf 828737101985218568) (lf 1106053) (lf 1106053)) (lf 11879694504) (lf 942187) (lf 3506559)) (node (node (lf 900812294115631236) (lf 8707601874500905631764) (lf 900812294115631236) (lf 900812294115631236)) (lf 97926681115941660810297348) (lf 1957999) (lf 1144030864524427348)) (node (node (lf 1237015) (lf 7674593222366639472676) (lf 1237015) (lf 1237015)) (lf 130305886822541) (lf 14093884496544902529118) (lf 139646432870428)) (node (node (lf 30239724216359) (lf 1153035866164822072) (lf 30239724216359) (lf 30239724216359)) (lf 1108007568553853078) (lf 3473729) (lf 1144009971319865390))) (node (node (node (lf 2483101701) (lf 8560172030501967134728) (lf 2483101701) (lf 2483101701)) (lf 65424633159703) (lf 7047258149) (lf 13086752796)) (node (node (lf 79174300680324) (lf 1107975676205760544) (lf 79174300680324) (lf 79174300680324)) (lf 1646665) (lf 202317522370640) (lf 963849490866077712)) (node (node (lf 5972959253) (lf 8781541981979301953572) (lf 5972959253) (lf 5972959253)) (lf 5436448785) (lf 3482023) (lf 1144026463994478620)) (node (node (lf 57727112241189) (lf 1153035866970128452) (lf 57727112241189) (lf 57727112241189)) (lf 778315) (lf 3457357) (lf 112155286831156))) (node (node (node (lf 13221798021) (lf 96766418747404) (lf 13221798021) (lf 13221798021)) (lf 3825639465) (lf 7047274567) (lf 10939269164)) (node (node (lf 9346855575561) (lf 101160975794208) (lf 9346855575561) (lf 9346855575561)) (lf 57729259970569) (lf 69826975260759) (lf 8264961079325340647440)) (node (node (lf 10478164982626875817996) (lf 882796792335859750) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 5839167571) (lf 3375389) (lf 918826688061112360)) (node (node (lf 128104447402121) (lf 140750776631366) (lf 128104447402121) (lf 128104447402121)) (lf 6241820701) (lf 3473761) (lf 1144031961552699444))) (node (node (node (lf 11208417415) (lf 140749300678670) (lf 11208417415) (lf 11208417415)) (lf 1441187619047669792) (lf 7047028777) (lf 116553870237760)) (node (node (lf 114910844559497) (lf 1107994367903711264) (lf 114910844559497) (lf 114910844559497)) (lf 1044945627757707400) (lf 16577896681) (lf 100059182366748)) (node (node (lf 53330676293649) (lf 114361021169744) (lf 53330676293649) (lf 53330676293649)) (lf 65426915254343) (lf 3457325) (lf 109955995140140)) (node (lf 1351139264859291684) (lf 1843423) (lf 3178869) (lf 1008923970718318656)))) (node (node (node (node (lf 1597573) (lf 74772696530952) (lf 1597573) (lf 1597573)) (lf 11879645328) (lf 1876163) (lf 107212047613968)) (node (node (lf 111060205011083) (lf 936831191234117654) (lf 111060205011083) (lf 111060205011083)) (lf 117111747289221) (lf 909359) (lf 1008923977362178134)) (node (node (lf 14429642899) (lf 7674674287159932289060) (lf 14429642899) (lf 14429642899)) (lf 8707854109071898083468) (lf 115457101795695841518534718) (lf 1008906378532012060)) (node (node (lf 88859811120685952419553314) (lf 1153052358839484472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 53332287348809) (lf 3178821) (lf 918829986595995694))) (node (node (node (lf 2483200005) (lf 8560181037701221892104) (lf 2483200005) (lf 2483200005)) (lf 135802102669463) (lf 6778560549) (lf 116561319460892)) (node (node (lf 112159850864772) (lf 91265370996768) (lf 112159850864772) (lf 112159850864772)) (lf 40136939708425) (lf 135256306770130) (lf 7527028265980833103888)) (node (node (lf 3825475593) (lf 8781587017975575740452) (lf 3825475593) (lf 3825475593)) (lf 663569) (lf 3211529) (lf 1008923970718318620)) (node (node (lf 31338833158153) (lf 1098986069003272260) (lf 31338833158153) (lf 31338833158153)) (lf 1827037) (lf 3359063) (lf 139646432968756))) (node (node (node (lf 2617368583) (lf 1107962482066194444) (lf 2617368583) (lf 2617368583)) (lf 516139) (lf 7986798631) (lf 954870335063883822)) (node (node (lf 44532435656717) (lf 1098979471933243424) (lf 44532435656717) (lf 44532435656717)) (lf 57730333745161) (lf 13798732086116386258998) (lf 1008885487811166224)) (node (node (lf 1818774) (lf 891813893100847160) (lf 1818774) (lf 1818774)) (lf 1744981) (lf 3178789) (lf 9371954888128416448552)) (node (node (lf 128105521160357) (lf 1044949469739286608) (lf 128105521160357) (lf 128105521160357)) (lf 1843421) (lf 3162467) (lf 8265060179407863906358))) (node (node (node (lf 1140924423) (lf 9076861011850404134926) (lf 1140924423) (lf 1140924423)) (lf 1597507) (lf 15638012073) (lf 123151745286179)) (node (node (lf 14161207443) (lf 1107999865461932064) (lf 14161207443) (lf 14161207443)) (lf 15772262603) (lf 17248985321) (lf 123151745122332)) (node (node (lf 1368227) (lf 135251742343256) (lf 1368227) (lf 1368227)) (lf 65426780905495) (lf 3440943) (lf 123151745286188)) (node (lf 61026049777679) (lf 1843297) (lf 3277175) (lf 8265096220299510841420)))) (node (node (node (node (lf 1597575) (lf 1153011673687425032) (lf 1597575) (lf 1597575)) (lf 31339638464533) (lf 1925315) (lf 1144003925214478352)) (node (node (lf 42333143965709) (lf 1153022669743390742) (lf 42333143965709) (lf 42333143965709)) (lf 1630279) (lf 139654017663206) (lf 1144037459110920259)) (node (node (lf 963870385950048390) (lf 7305793448880598712356) (lf 963870385950048390) (lf 963870385950048390)) (lf 7449665551) (lf 140204243271902) (lf 116553870213148)) (node (node (lf 100617059377319) (lf 8560181070686570725444) (lf 100617059377319) (lf 100617059377319)) (lf 6510288981) (lf 3293509) (lf 9371900848231422787630))) (node (node (node (lf 10000343173) (lf 1044909887320686600) (lf 10000343173) (lf 10000343173)) (lf 1107986675685179542) (lf 15906676933) (lf 123158389325852)) (node (node (lf 9731956875) (lf 114361021104160) (lf 9731956875) (lf 9731956875)) (lf 57730333745223) (lf 13724904574675183108148) (lf 1008885487811002384)) (node (node (lf 10330428900450144256008) (lf 1062939679261392932) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 5436416017) (lf 3162383) (lf 1008898681950535720)) (node (node (lf 101716168335525) (lf 9076861041537218084932) (lf 101716168335525) (lf 101716168335525)) (lf 1827019) (lf 3211609) (lf 954875276826345524))) (node (node (node (lf 4765048839) (lf 140749300662284) (lf 4765048839) (lf 4765048839)) (lf 4362592311) (lf 15638257863) (lf 107214598045750)) (node (node (lf 10035389081661512712200) (lf 107758045659168) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 110514274869385) (lf 16577880279) (lf 9371864802941729341456)) (node (node (lf 4362346525) (lf 936856486444400708) (lf 4362346525) (lf 4362346525)) (lf 121510330671253) (lf 3326245) (lf 109955995041836)) (node (node (lf 128104984289417) (lf 1153055658985029712) (lf 128104984289417) (lf 128104984289417)) (lf 1826911) (lf 3211625) (lf 1008916274136809536))) (node (node (node (lf 79791760605864921497911300) (lf 936830091722489876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 680003) (lf 1941613) (lf 139648916504640)) (node (node (lf 5704687637) (lf 17180590112) (lf 5704687637) (lf 5704687637)) (lf 44535388872717) (lf 135256306679992) (lf 1008901980485435420)) (node (node (lf 55528894341157) (lf 1099009162774216814) (lf 55528894341157) (lf 55528894341157)) (lf 135804116164807) (lf 3408183) (lf 1144026463994478636)) (node (lf 11142328850567594819598) (lf 12986944728738600452128) (lf 3187075) (lf 9371954913417183887446))))) (node (node (node (node (node (lf 155653) (lf 666607513789169672) (lf 155653) (lf 155653)) (lf 96768768655502) (lf 140752589668572) (lf 3408255)) (node (node (lf 7379454313395251101828) (lf 140747420729364) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 46734412161093) (lf 15906726093) (lf 1144026466477916236)) (node (node (lf 116558232961156) (lf 1108016358136594464) (lf 116558232961156) (lf 116558232961156)) (lf 130306155323589) (lf 2007277) (lf 116553870114844)) (node (node (lf 1026913085091496068) (lf 1153029269094957112) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1108007568553951430) (lf 3375425) (lf 819750793317351470))) (node (node (node (lf 1597587) (lf 7305793433487435923464) (lf 1597587) (lf 1597587)) (lf 31339772698647) (lf 1876069) (lf 4295254044)) (node (node (lf 81000834017446539126980612) (lf 891802890870751264) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1035937878814244998) (lf 7449976913) (lf 79169132396560)) (node (node (lf 3825393673) (lf 7674737337554715590692) (lf 3825393673) (lf 3825393673)) (lf 1712209) (lf 3187075) (lf 954875276826345500)) (node (node (lf 1384489) (lf 936856480538820676) (lf 1384489) (lf 1384489)) (lf 761931) (lf 3293511) (lf 1008906378532012084))) (node (node (node (lf 13221601413) (lf 9076861008551869251592) (lf 13221601413) (lf 13221601413)) (lf 4362543159) (lf 1892455) (lf 900812295390167080)) (node (node (lf 11745222791) (lf 882806686598234144) (lf 11745222791) (lf 11745222791)) (lf 44535120437257) (lf 2007253) (lf 1008885487811067920)) (node (node (lf 18143888187405) (lf 140749300875302) (lf 18143888187405) (lf 18143888187405)) (lf 123159329734800) (lf 3424531) (lf 7379517376979811090472)) (node (node (lf 128104984289447) (lf 1044943972181147718) (lf 128104984289447) (lf 128104984289447)) (lf 6510321741) (lf 3375457) (lf 1008922871206674484))) (node (node (node (lf 10134610055) (lf 1107963581577822222) (lf 10134610055) (lf 10134610055)) (lf 8523341871) (lf 16577781959) (lf 109964249595968)) (node (node (lf 114910844559503) (lf 108857557303328) (lf 114910844559503) (lf 114910844559503)) (lf 128106595131529) (lf 16577781975) (lf 92363272028188)) (node (node (lf 4362346513) (lf 108863463030854) (lf 4362346513) (lf 4362346513)) (lf 1098995421161226388) (lf 3309863) (lf 963870381587218476)) (node (node (lf 24741897609229) (lf 9076861061328427384936) (lf 24741897609229) (lf 24741897609229)) (lf 8523604055) (lf 3375473) (lf 963886874261880896)))) (node (node (node (node (lf 1138821) (lf 882780298318970888) (lf 1138821) (lf 1138821)) (lf 97318457376912) (lf 106994141370981130044981282) (lf 3539327)) (node (node (lf 1138699) (lf 140749300727828) (lf 1138699) (lf 1138699)) (lf 117111747322053) (lf 909419) (lf 1144030866671910996)) (node (node (lf 5838921751) (lf 936845490522816548) (lf 5838921751) (lf 5838921751)) (lf 8117504253868195217548) (lf 14093884496544902529086) (lf 100059853537308)) (node (node (lf 30239724199943) (lf 140749837107256) (lf 30239724199943) (lf 30239724199943)) (lf 53332287348821) (lf 3506497) (lf 819750793988456494))) (node (node (node (lf 4630585349) (lf 1153029265873731592) (lf 4630585349) (lf 4630585349)) (lf 93694038668630720082395158) (lf 7315693605) (lf 109955995164700)) (node (node (lf 918813498284261508) (lf 96768163627040) (lf 918813498284261508) (lf 918813498284261508)) (lf 44535120453701) (lf 202317522337872) (lf 1008885487810871312)) (node (node (lf 3825377289) (lf 1153030367264423972) (lf 3825377289) (lf 3825377289)) (lf 5436416017) (lf 3514795) (lf 963886874261880860)) (node (node (lf 31338833174537) (lf 1044942872669519940) (lf 31338833174537) (lf 31338833174537)) (lf 778267) (lf 3539277) (lf 116553870213172))) (node (node (node (lf 1006706695) (lf 828739301008474124) (lf 1006706695) (lf 1006706695)) (lf 4362543145) (lf 7047274535) (lf 123156241842220)) (node (node (lf 44531361898509) (lf 1044936275599491104) (lf 44531361898509) (lf 44531361898509)) (lf 57730333810761) (lf 69826975162455) (lf 9371765723749927010320)) (node (node (lf 10478164980977407000588) (lf 891803991590617126) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14430150867) (lf 3391773) (lf 1008898681950699560)) (node (node (lf 101716705222821) (lf 1153049061244076102) (lf 101716705222821) (lf 101716705222821)) (lf 6241755165) (lf 3490145) (lf 1144037459110920244))) (node (node (node (lf 13355901063) (lf 1153022669206519822) (lf 13355901063) (lf 13355901063)) (lf 175926223028256) (lf 13282128667113555558440) (lf 116561319460928)) (node (node (lf 936828446616682632) (lf 140750776483872) (lf 936828446616682632) (lf 936828446616682632)) (lf 1044949476249731208) (lf 17249001705) (lf 4295327772)) (node (node (lf 303139) (lf 127555160834136) (lf 303139) (lf 303139)) (lf 48934106488855) (lf 3522861) (lf 112155286831148)) (node (lf 1351139264859291660) (lf 17114587351) (lf 3277173) (lf 1144031961552699456)))) (node (node (node (node (lf 1138823) (lf 1107960283042938888) (lf 1138823) (lf 1138823)) (lf 3691421747) (lf 1925351) (lf 89619861864464)) (node (node (lf 1155085) (lf 1107967979624333334) (lf 1155085) (lf 1155085)) (lf 8412634141899923931268) (lf 8523735087) (lf 1144031964036055126)) (node (node (lf 12282159239) (lf 828752497295687716) (lf 12282159239) (lf 12282159239)) (lf 7449747527) (lf 140204310388959) (lf 1144014369366392860)) (node (node (lf 88859811084653856798556166) (lf 1153055657374416952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510288983) (lf 3195205) (lf 1008901980485582894))) (node (node (node (lf 4630683653) (lf 9002902895471056437256) (lf 4630683653) (lf 4630683653)) (lf 101167352037526) (lf 15906709733) (lf 117653516083228)) (node (node (lf 1171471) (lf 1071947978161569824) (lf 1171471) (lf 1171471)) (lf 48933703852103) (lf 1675403390463279188) (lf 9371702673355143708688)) (node (node (lf 5972959241) (lf 9002947946860493013028) (lf 5972959241) (lf 5972959241)) (lf 5436448841) (lf 3293449) (lf 1144031961552699420)) (node (node (lf 57728185999397) (lf 1107993268392230980) (lf 57728185999397) (lf 57728185999397)) (lf 1810643) (lf 3473751) (lf 918844280247222324))) (node (node (node (lf 4764852231) (lf 140746883858444) (lf 4764852231) (lf 4764852231)) (lf 516123) (lf 6912794663) (lf 1144009973803499566)) (node (node (lf 10035172900632860393480) (lf 1107986671322202144) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 99135754527527676485877768) (lf 13798700558169410289718) (lf 1143993478645547024)) (node (node (lf 1818766) (lf 101166881636408) (lf 1818766) (lf 1818766)) (lf 64327403610181) (lf 3195173) (lf 1008901980485435436)) (node (node (lf 128104447385737) (lf 140751447720016) (lf 128104447385737) (lf 128104447385737)) (lf 14832804045) (lf 3195235) (lf 9371954895824997842998))) (node (node (node (lf 2751602697) (lf 747678904554356756) (lf 2751602697) (lf 2751602697)) (lf 565315) (lf 1049465172316979368) (lf 123156241842240)) (node (node (lf 1220629) (lf 130849266401312) (lf 1220629) (lf 1220629)) (lf 13758980235) (lf 17248985273) (lf 95661001654300)) (node (node (lf 1351717) (lf 17181311064) (lf 1351717) (lf 1351717)) (lf 103367511432038939215151174) (lf 3457327) (lf 139646432968748)) (node (lf 11142328850567594852390) (lf 53332287299617) (lf 3309943) (lf 9371909871923351961676)))) (node (node (node (node (lf 1204363) (lf 882802293115224072) (lf 1204363) (lf 1204363)) (lf 64325255864357) (lf 1925283) (lf 1144021517400522768)) (node (node (lf 42334217707533) (lf 140747555405846) (lf 42334217707533) (lf 42334217707533)) (lf 5839069255) (lf 131407344877742) (lf 1144037463741677664)) (node (node (lf 1543675913) (lf 7674728330355460833316) (lf 1543675913) (lf 1543675913)) (lf 12322920488879407054918) (lf 2105599) (lf 117653516058652)) (node (node (lf 6715398561535624495238) (lf 8781541999571487998020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6510288969) (lf 3342661) (lf 9371909855430677545006))) (node (node (node (lf 11074084997) (lf 1071931485487562760) (lf 11074084997) (lf 11074084997)) (lf 135252212498582) (lf 15906676901) (lf 139648916504604)) (node (node (lf 96216999387275) (lf 11811880992) (lf 96216999387275) (lf 96216999387275)) (lf 48933166964745) (lf 1675403389523623988) (lf 1143993478645383184)) (node (node (lf 10330573028833030750228) (lf 140748494929956) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 6510223377) (lf 3244303) (lf 1144006672784916520)) (node (node (lf 92919941079177) (lf 1153051260133146692) (lf 92919941079177) (lf 92919941079177)) (lf 1728715) (lf 3359067) (lf 963882476215304244))) (node (node (node (lf 9597689991) (lf 1153022669072302092) (lf 9597689991) (lf 9597689991)) (lf 4362592303) (lf 15638257831) (lf 918834384642531382)) (node (node (lf 79724190736521) (lf 1071964470836232224) (lf 79724190736521) (lf 79724190736521)) (lf 114912455614601) (lf 16577880247) (lf 9371900831738748370960)) (node (node (lf 6509830173) (lf 107763951403076) (lf 6509830173) (lf 6509830173)) (lf 134704470204565) (lf 3162407) (lf 112155286732844)) (node (node (lf 128105521160329) (lf 1071984262045827160) (lf 128105521160329) (lf 128105521160329)) (lf 6510338135) (lf 3309929) (lf 954875276826345536))) (node (node (node (lf 110510650499205) (lf 81369766297620) (lf 110510650499205) (lf 110510650499205)) (lf 1614019) (lf 7315742765) (lf 139646432993344)) (node (node (lf 46732801187861) (lf 1071984262045827104) (lf 46732801187861) (lf 46732801187861)) (lf 59928551661581) (lf 1040507) (lf 1144009971319816220)) (node (node (lf 88255274378863047984037892) (lf 140753461706862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 118211661586583) (lf 3424567) (lf 1008922871206674476)) (node (lf 97318524477583) (lf 12986944728738332016672) (lf 3219847) (lf 130849265942555))))) (node (node (node (node (node (lf 155659) (lf 1153003977105915912) (lf 155659) (lf 155659)) (lf 130853629116558) (lf 942181) (lf 3441023)) (node (node (lf 900812293645844612) (lf 7674584206371291693076) (lf 900812293645844612) (lf 900812293645844612)) (lf 97926681115943860034904130) (lf 15906676941) (lf 963886881576763476)) (node (node (lf 116558232961156) (lf 1108019656671526944) (lf 116558232961156) (lf 116558232961156)) (lf 114912724033677) (lf 140753864851676) (lf 117653515960348)) (node (node (lf 125355399856260) (lf 891813887195267128) (lf 125355399856260) (lf 125355399856260)) (lf 1108007568553951382) (lf 3408193) (lf 95661807009838))) (node (node (node (lf 7158066364012550996100) (lf 7674728314962298044424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 65424767508519) (lf 7852597349) (lf 10939269148)) (node (node (lf 112709673787531) (lf 936838887815544864) (lf 112709673787531) (lf 112709673787531)) (lf 8486466154191170060422) (lf 7449944145) (lf 918813493921284112)) (node (node (lf 5972877321) (lf 891802892078989348) (lf 5972877321) (lf 5972877321)) (lf 6510223437) (lf 3293443) (lf 963882476215304220)) (node (node (lf 31338833174565) (lf 8560226106682844512324) (lf 31338833174565) (lf 31338833174565)) (lf 1007709) (lf 3342663) (lf 1144014369366392884))) (node (node (node (lf 11074183301) (lf 1153055654153191432) (lf 11074183301) (lf 11074183301)) (lf 35737953542185) (lf 7449944167) (lf 10939170860)) (node (node (lf 783705509597364358) (lf 891813885987192864) (lf 783705509597364358) (lf 783705509597364358)) (lf 57730333745221) (lf 16443547861) (lf 1143993478645448720)) (node (node (lf 10477894764999764770828) (lf 1153022670817132582) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 123159329702032) (lf 3375385) (lf 8264961092519480180776)) (node (node (lf 101716168335497) (lf 1098987168514900038) (lf 101716168335497) (lf 101716168335497)) (lf 6510321693) (lf 3408225) (lf 1144030862041055284))) (node (node (node (lf 11208351879) (lf 7674584203072756809742) (lf 11208351879) (lf 11208351879)) (lf 1441187619047669792) (lf 15503777959) (lf 112155286855744)) (node (node (lf 97316510998665) (lf 1044943972181000224) (lf 97316510998665) (lf 97316510998665)) (lf 128107132035209) (lf 16577781943) (lf 900812289282998300)) (node (node (lf 6509830161) (lf 1044943977013116998) (lf 6509830161) (lf 6509830161)) (lf 1098999269653250196) (lf 3326247) (lf 1008906378532012076)) (node (node (lf 59926403915789) (lf 9076870070726705397868) (lf 59926403915789) (lf 59926403915789)) (lf 1040479) (lf 3457393) (lf 1008922871206674496)))) (node (node (node (node (lf 1204357) (lf 891787497707929608) (lf 1204357) (lf 1204357)) (lf 11879694480) (lf 1892581) (lf 139651063988259)) (node (node (lf 1006739467) (lf 1071938082557329428) (lf 1006739467) (lf 1006739467)) (lf 125907840344261) (lf 1040495) (lf 1008923975214694486)) (node (node (lf 47832446984211) (lf 96768029818916) (lf 47832446984211) (lf 47832446984211)) (lf 8707800064226900869260) (lf 14093884496544902398014) (lf 918834384642424860)) (node (node (lf 56628540203047) (lf 9076861034940148318264) (lf 56628540203047) (lf 56628540203047)) (lf 48934106603593) (lf 3522881) (lf 8264961095818015064110))) (node (node (node (lf 2483134469) (lf 7674737322161552801800) (lf 2483134469) (lf 2483134469)) (lf 93696104730989123407855638) (lf 7852564549) (lf 112155286855708)) (node (node (lf 112159850864778) (lf 828753594659684384) (lf 112159850864778) (lf 112159850864778)) (lf 48933166964805) (lf 7986913395) (lf 1143993478645252112)) (node (node (lf 5972860937) (lf 936838888352776228) (lf 5972860937) (lf 5972860937)) (lf 794705) (lf 3547567) (lf 1008922871206674460)) (node (node (lf 57728185999399) (lf 1062957271447437380) (lf 57728185999399) (lf 57728185999399)) (lf 1007699) (lf 3359055) (lf 117653516058676))) (node (node (node (lf 2617319431) (lf 936825693675978764) (lf 2617319431) (lf 2617319431)) (lf 12416639145) (lf 7449927719) (lf 123158389325868)) (node (node (lf 44531361898505) (lf 1062950674377408544) (lf 44531361898505) (lf 44531361898505)) (lf 48933703852041) (lf 69826975031351) (lf 918813493921579024)) (node (node (lf 14966513807) (lf 9076861025044543668262) (lf 14966513807) (lf 14966513807)) (lf 16309199059) (lf 3473693) (lf 7527172394363048755240)) (node (node (lf 97318121808009) (lf 9076861042636729712710) (lf 97318121808009) (lf 97318121808009)) (lf 15101305045) (lf 3514795) (lf 1008906378532094006))) (node (node (node (lf 13356032135) (lf 882783598196326414) (lf 13356032135) (lf 13356032135)) (lf 1441187619047669792) (lf 15638241481) (lf 117653516083264)) (node (node (lf 82814444134824463330082835) (lf 114355115524128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1663051) (lf 17249001657) (lf 116553870049308)) (node (node (lf 319523) (lf 130853695766616) (lf 319523) (lf 319523)) (lf 65426915254295) (lf 3359023) (lf 116553870213164)) (node (lf 1351139264859242508) (lf 1827031) (lf 3211639) (lf 1144037459110920256)))) (node (node (node (node (lf 1204359) (lf 140746615422984) (lf 1204359) (lf 1204359)) (lf 29140480991253) (lf 1892547) (lf 107212047908880)) (node (node (lf 24740957888523) (lf 7674584207470803320854) (lf 24740957888523) (lf 24740957888523)) (lf 8412670170696942895236) (lf 140203773485231) (lf 1144031966183538774)) (node (node (lf 14429642887) (lf 9002839860469435924516) (lf 14429642887) (lf 14429642887)) (lf 5436399631) (lf 140754603131102) (lf 109955995140124)) (node (node (lf 88859811120682653817520134) (lf 7674737355146901635140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5973401673) (lf 3227973) (lf 1144009971319963694))) (node (node (node (lf 4630814725) (lf 1153030365385375752) (lf 4630814725) (lf 4630814725)) (lf 135252279746726) (lf 15638241477) (lf 123156241842204)) (node (node (lf 3154255887) (lf 1107976775717404704) (lf 3154255887) (lf 3154255887)) (lf 57729796874311) (lf 1675403390463148084) (lf 79169132527632)) (node (node (lf 5973155873) (lf 9076734923155465437220) (lf 5973155873) (lf 5973155873)) (lf 6510223437) (lf 3326217) (lf 1144037459110920220)) (node (node (lf 57727112224777) (lf 140750642413636) (lf 57727112224777) (lf 57727112224777)) (lf 1810635) (lf 3490135) (lf 954873077803057204))) (node (node (node (lf 2617434119) (lf 7674584201973245181964) (lf 2617434119) (lf 2617434119)) (lf 1007679) (lf 16040927463) (lf 112155286855732)) (node (node (lf 10035389081661512728588) (lf 140749836845088) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 114912455614661) (lf 13798732086115580952630) (lf 8265042144118633463824)) (node (node (lf 14899396750) (lf 140749837828152) (lf 14899396750) (lf 14899396750)) (lf 48933972254741) (lf 3260709) (lf 100059182432300)) (node (node (lf 101716705222793) (lf 9076861048134287851600) (lf 101716705222793) (lf 101716705222793)) (lf 1810645) (lf 3309923) (lf 918844280247222336))) (node (node (node (lf 4899086345) (lf 96766955618324) (lf 4899086345) (lf 4899086345)) (lf 581699) (lf 16040960235) (lf 123151745310784)) (node (node (lf 3557007381) (lf 134148203937824) (lf 3557007381) (lf 3557007381)) (lf 1679437) (lf 16443580601) (lf 95661806960668)) (node (node (lf 29140078370853) (lf 1108015262517346412) (lf 29140078370853) (lf 29140078370853)) (lf 103367511432038939215151126) (lf 3391797) (lf 963882476215304236)) (node (lf 11142328842320922066958) (lf 12986944728738600517712) (lf 3342711) (lf 9371954907919625748556)))) (node (node (node (node (lf 1335435) (lf 7231952413996934955016) (lf 1335435) (lf 1335435)) (lf 11363446580124630417428) (lf 1990851) (lf 107214061027356)) (node (node (lf 24740957888517) (lf 9076861016248450646038) (lf 24740957888517) (lf 24740957888517)) (lf 98531217821732469624815622) (lf 139654017663150) (lf 756683904920027152)) (node (node (lf 3825393685) (lf 882795692824231972) (lf 3825393685) (lf 3825393685)) (lf 12322848423588385046542) (lf 17249067233) (lf 123151745286172)) (node (node (lf 8486285992611741450374) (lf 9002902928456405270596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12691792317210438565960) (lf 3162439) (lf 9371954891426951331886))) (node (node (node (lf 13221568645) (lf 1098953083654438920) (lf 13221568645) (lf 13221568645)) (lf 1515577) (lf 16443547845) (lf 139646432993308)) (node (node (lf 9731956871) (lf 130853695766560) (lf 9731956871) (lf 9731956871)) (lf 57729259986953) (lf 16443662549) (lf 79169132593168)) (node (node (lf 10330573028833030750216) (lf 9076861023945032040484) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 114912724066449) (lf 3408145) (lf 92363272126504)) (node (node (lf 128104447402149) (lf 936857580050448454) (lf 128104447402149) (lf 128104447402149)) (lf 122060556353738) (lf 3391835) (lf 1008918473160097844))) (node (node (node (lf 10134560903) (lf 8707745985290935238668) (lf 10134560903) (lf 10134560903)) (lf 8523358271) (lf 16577847527) (lf 954863182198366262)) (node (node (lf 97316511015053) (lf 1098986069003108384) (lf 97316511015053) (lf 97316511015053)) (lf 128106595147913) (lf 17114783975) (lf 8265105194513416765456)) (node (node (lf 35736342732817) (lf 1044942877501489220) (lf 35736342732817) (lf 35736342732817)) (lf 1098999269653364932) (lf 3211559) (lf 116553870114860)) (node (node (lf 6789194545579406164104) (lf 140753058463832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 794719) (lf 3342697) (lf 963882476215304256))) (node (node (node (lf 110512261111941) (lf 1044916484389994516) (lf 110512261111941) (lf 110512261111941)) (lf 1630403) (lf 7315693613) (lf 139651063988288)) (node (node (lf 10000416900) (lf 1108013059601661984) (lf 10000416900) (lf 10000416900)) (lf 100344827939109294114947084) (lf 1007731) (lf 4295393308)) (node (node (lf 88255274414891845003001860) (lf 7305793459875714990136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 135804653068487) (lf 3359035) (lf 1008923970718318636)) (node (lf 131403519221927) (lf 12986944727638820388896) (lf 3416479) (lf 135247849324571))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 96766150311944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 97318524493969) (lf 942183) (lf 3473791)) (node (node (lf 900812294115631238) (lf 738671708655091732) (lf 900812294115631238) (lf 900812294115631238)) (lf 97926681079912863791333380) (lf 130307833233612) (lf 1008922877850550356)) (node (node (lf 14228299908) (lf 140753998102560) (lf 14228299908) (lf 14228299908)) (lf 130306960662733) (lf 2089087) (lf 123151745187868)) (node (node (lf 1368103) (lf 1153030368606601272) (lf 1368103) (lf 1368103)) (lf 1108003719927611542) (lf 3440961) (lf 1008901980485484590))) (node (node (node (lf 872488965) (lf 882780299661443080) (lf 872488965) (lf 872488965)) (lf 65424633258023) (lf 7047258181) (lf 4496818204)) (node (node (lf 112709673787525) (lf 90165859352608) (lf 112709673787525) (lf 112709673787525)) (lf 1035945575395639430) (lf 7315726417) (lf 954842291477118992)) (node (node (lf 5973155863) (lf 8560181053094384680996) (lf 5973155863) (lf 5973155863)) (lf 663629) (lf 3350935) (lf 1008918473160097820)) (node (node (lf 22542605918217) (lf 8707800059272789360708) (lf 22542605918217) (lf 22542605918217)) (lf 761883) (lf 3457353) (lf 109955995140148))) (node (node (node (lf 13221666949) (lf 666609712812425228) (lf 13221666949) (lf 13221666949)) (lf 4362543157) (lf 7986815079) (lf 100066497314860)) (node (node (lf 1187857) (lf 936849882931986464) (lf 1187857) (lf 1187857)) (lf 48933166948361) (lf 2023543) (lf 7896026197850478526480)) (node (node (lf 10478164982626875818004) (lf 7305793449980110340134) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1008921229187940496) (lf 3424537) (lf 900812289283194920)) (node (node (lf 128105521160359) (lf 1107994367903858758) (lf 128105521160359) (lf 128105521160359)) (lf 6241820749) (lf 3440993) (lf 1008923970718318644))) (node (node (node (lf 13355835527) (lf 96766553423886) (lf 13355835527) (lf 13355835527)) (lf 175926223028280) (lf 1908841) (lf 112163272884288)) (node (node (lf 114910844559501) (lf 1098987168514752544) (lf 114910844559501) (lf 114910844559501)) (lf 1044949476249747652) (lf 16577650871) (lf 1008898681950502940)) (node (node (lf 6510092321) (lf 140750777352262) (lf 6510092321) (lf 6510092321)) (lf 1761367) (lf 3391789) (lf 1144014369366392876)) (node (node (lf 1351104630041640972) (lf 1153055660864077932) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 17114603743) (lf 3482023) (lf 1144030862041055296)))) (node (node (node (node (lf 1335429) (lf 936823494652723208) (lf 1335429) (lf 1335429)) (lf 97318457376912) (lf 1925349) (lf 89619861569552)) (node (node (lf 9597722763) (lf 9076861015148939018260) (lf 9597722763) (lf 9597722763)) (lf 125908377247941) (lf 8523735087) (lf 1008923970718318659)) (node (node (lf 12282159251) (lf 7231952429390097743908) (lf 12282159251) (lf 12282159251)) (lf 8707854107422429315212) (lf 14093884496544365527102) (lf 963870381587218460)) (node (node (lf 88858040197222780681601030) (lf 1153051259327840312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5973401685) (lf 3547567) (lf 9371765740242601426990))) (node (node (node (lf 4630618117) (lf 891787498916200456) (lf 4630618117) (lf 4630618117)) (lf 101717107859607) (lf 7852564517) (lf 116553870237724)) (node (node (lf 112159649513604) (lf 882796790993436704) (lf 112159649513604) (lf 112159649513604)) (lf 57729259987013) (lf 16443662547) (lf 7379454313390888255504)) (node (node (lf 5973155861) (lf 8560226089090658467876) (lf 5973155861) (lf 5973155861)) (lf 6510223377) (lf 3178761) (lf 1144030862041055260)) (node (node (lf 57727112241161) (lf 1071964470836396100) (lf 57727112241161) (lf 57727112241161)) (lf 104576584825608356753915930) (lf 3457359) (lf 123151745286196))) (node (node (node (lf 4764803079) (lf 76971719786508) (lf 4764803079) (lf 4764803079)) (lf 12416630952) (lf 7986798663) (lf 95668450885678)) (node (node (lf 44531361882121) (lf 1071957873766367264) (lf 44531361882121) (lf 44531361882121)) (lf 57729796874249) (lf 13798732086116386390102) (lf 963849490866372624)) (node (node (lf 1228942) (lf 882806693846089784) (lf 1228942) (lf 1228942)) (lf 8929188018558074372242) (lf 3490077) (lf 7822320299542938452008)) (node (node (lf 128104984289445) (lf 1153055658313941062) (lf 128104984289445) (lf 128104984289445)) (lf 15101305037) (lf 3539297) (lf 7896125297933001785398))) (node (node (node (lf 1122313) (lf 1044913185855569934) (lf 1122313) (lf 1122313)) (lf 175926222979104) (lf 15638241449) (lf 117660831105088)) (node (node (lf 10134659219) (lf 1071971067906097184) (lf 10134659219) (lf 10134659219)) (lf 630859) (lf 16577798329) (lf 117653515894812)) (node (node (lf 1351843) (lf 134152230699096) (lf 1351843) (lf 1351843)) (lf 65426781003847) (lf 3408175) (lf 117653516058668)) (node (lf 1433647) (lf 2089183) (lf 3252619) (lf 9371954905720602493000)))) (node (node (node (node (lf 1335431) (lf 7674584199774221926408) (lf 1335431) (lf 1335431)) (lf 64324987412517) (lf 1892515) (lf 1008895936393117712)) (node (node (lf 24740957921293) (lf 96767090294806) (lf 24740957921293) (lf 24740957921293)) (lf 8412670172895966150788) (lf 140203773452463) (lf 1144037461594194016)) (node (node (lf 14429905047) (lf 1153022670682914852) (lf 14429905047) (lf 14429905047)) (lf 7449747471) (lf 140754603065566) (lf 112155286831132)) (node (node (lf 88859811120685952352403462) (lf 891820484265033796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 53332287332425) (lf 3260741) (lf 9371864819434403758126))) (node (node (node (lf 9463472261) (lf 936823495189987336) (lf 9463472261) (lf 9463472261)) (lf 135252279746710) (lf 15638241445) (lf 123151745310748)) (node (node (lf 9961448974183116652550) (lf 101166881374240) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 44535120453641) (lf 13724904574675183108148) (lf 918813493921415184)) (node (node (lf 5973155849) (lf 1153035864822644772) (lf 5973155849) (lf 5973155849)) (lf 6510223433) (lf 3244301) (lf 900812289283031080)) (node (node (lf 57728185999369) (lf 1153049061109858372) (lf 57728185999369) (lf 57728185999369)) (lf 1827027) (lf 3178841) (lf 1144024264971190324))) (node (node (node (lf 4764917767) (lf 8707601870102859120652) (lf 4764917767) (lf 4764917767)) (lf 11585104751532353863706) (lf 16577798375) (lf 123158389325876)) (node (node (lf 10035389081661512728584) (lf 891820483057057824) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 128106595147973) (lf 17114783987) (lf 8265060158517142978576)) (node (node (lf 2214830097) (lf 891820490170613828) (lf 2214830097) (lf 2214830097)) (lf 117112149942421) (lf 3309861) (lf 4295393324)) (node (node (lf 128105521225897) (lf 1153051260938453072) (lf 128105521225897) (lf 128105521225897)) (lf 1810637) (lf 3178857) (lf 954873077803057216))) (node (node (node (lf 4899282953) (lf 828743699054985236) (lf 4899282953) (lf 4899282953)) (lf 614467) (lf 16040943819) (lf 123158389325888)) (node (node (lf 5704491029) (lf 135247849783328) (lf 5704491029) (lf 5704491029)) (lf 59928820162629) (lf 17248886969) (lf 918829986595848220)) (node (node (lf 29139809902597) (lf 140753327489132) (lf 29139809902597) (lf 29139809902597)) (lf 103367511432038389123694614) (lf 3359031) (lf 1008918473160097836)) (node (lf 11142328850567594852366) (lf 12986944728738600517664) (lf 3449251) (lf 9371954912317672259668)))) (node (node (node (node (lf 1597579) (lf 7305739390291907379208) (lf 1597579) (lf 1597579)) (lf 11363716797751741530132) (lf 1597603) (lf 10939170844)) (node (node (lf 42334217805837) (lf 96768029392928) (lf 42334217805837) (lf 42334217805837)) (lf 1035945575462789314) (lf 139654017630382) (lf 79168327090192)) (node (node (lf 5972877333) (lf 8707745998485074772004) (lf 5972877333) (lf 5972877333)) (lf 12322920488879407054862) (lf 2105569) (lf 139646432968732)) (node (node (lf 8486322021408760414342) (lf 9076689904751377694788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 778333) (lf 3211591) (lf 100059853537332))) (node (node (node (lf 10000375941) (lf 1107960283043397640) (lf 10000375941) (lf 10000375941)) (lf 35737953558581) (lf 16443547813) (lf 139651063988252)) (node (node (lf 11745239183) (lf 135251742343200) (lf 11745239183) (lf 11745239183)) (lf 48933703852101) (lf 16443662549) (lf 918813493921480720)) (node (node (lf 237595) (lf 1153051257985663012) (lf 237595) (lf 237595)) (lf 123159329734856) (lf 3457297) (lf 1008898681950601256)) (node (node (lf 101716705222823) (lf 8560226107782356140102) (lf 101716705222823) (lf 101716705222823)) (lf 1810525) (lf 3539291) (lf 1144026463994478644))) (node (node (node (lf 11208302727) (lf 9076861010750892507148) (lf 11208302727) (lf 11208302727)) (lf 4228309039) (lf 16040911047) (lf 963870381587324982)) (node (node (lf 97316511015049) (lf 1107993268392067104) (lf 97316511015049) (lf 97316511015049)) (lf 128107132035269) (lf 17114783959) (lf 9371909838938003128336)) (node (node (lf 53328528777233) (lf 1062957276011003972) (lf 53328528777233) (lf 53328528777233)) (lf 990909030104334484) (lf 3227943) (lf 123151745187884)) (node (node (lf 8560118005452542083208) (lf 1108015258624950360) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8523620447) (lf 3244397) (lf 1008918473160097856))) (node (node (node (lf 756683911430455428) (lf 1098959680723746836) (lf 756683911430455428) (lf 756683911430455428)) (lf 1663171) (lf 7315497005) (lf 1144024267454660680)) (node (node (lf 116558232961156) (lf 1108015258624950304) (lf 116558232961156) (lf 116558232961156)) (lf 114912724082885) (lf 1007723) (lf 109955995041820)) (node (node (lf 92370051022980) (lf 7674728341350577111096) (lf 92370051022980) (lf 92370051022980)) (lf 122609976533143) (lf 3391803) (lf 1144031961552699436)) (node (lf 131403519221903) (lf 141302345490641) (lf 3359103) (lf 135248185573408))))))
set_option maxRecDepth 524288 in
private def p15791 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x290c2ff8a0094770f7c51d4a5194a211aa1bcc37910c9285e03f800b01890de60b88379063206742308930940f205c0e0890a940309cc2138a16925f06fc1b2481794d624b2257ca0b04c90dae13a836a81e312bc1de80f1069d174e0fd8a0686b30d6452c44f584e60a22228c16d03290e06064807886f307ec0fe8a7e86cb05c41b2436b86d60a721b2c22f0ba508a62128a5e823f17fc52f411d94ce0d94154892f08b209f41c0811d125e13d449984ef126a12b41bc8451125a05b45338365055201541b6822909a617c42f08561032a068c08f88851402205c030857c9403047449784ef126a0de4114845102da015427a8933095a24b41b684d30be217842b081950346299c22c836505520b1c48d843508e50e06500889486fb09f4035838105490de64978a6708b209f41b282a914ea242214fc459052b09f414a411d94ce24bc22c8365055209f408e829580c20a8a08eca7b12122444533827d06ca0aa44978817150a0024035889504460a7c49a892d06da0b1c2fa811d123624cc442843506b60a5214fca85002e002440b892f14ce116413e8365055224b4163891b086a0a5414983d3053e0de41be84d9077a0bc4210429f94ce09f4497836505520a7a2fac1ab009a11442fa4a8594ce0d941548559125d29ee4978a6708b209f41b282a914eb01b41514a6988aa11ca533c92314d229d440b805b10ca24bc5338a75102e248c1b282a9125e24b4156891b121610d453bc1d908e529d64918365057624b2534c92306ca0aa4497892d05760ab440b891b007a10d448581d90106037c432847314cf115453445398bf214e22bec03901091346300857d04ad0a7e22c829e86cb24bc1b284d11222299c02e8895024e24b2533c91114f6205a1b2ca67102e24bc1b28a7384fa116416e82a28beb295425684d30bea15921b2ca67102e24bc2688a7286c70d8c1d9836494e7248c488892d14e6242453a845300b20da41128a8514ed29ce0b881c908b60674539890a950b168c2e085f309a612b45424a9d80722a6e54b8884953324b454bc12911492a5609088a484630d9c1b4823102312a4e13d8294952324b4547c135114929560b68a54946307ec5184a8d83de0312536ca6d0b452a2e26b842095130b5c23945f58b0217d20cfc171033d2a1e04780dd018902be00d80ae950b24cc2788936950705b40268a5588a22952540c27300560a2226ac4750935134627b8936880f135420384d094e729cc0fd8a7f92620c644324a7d82da114c0ca4a3588b628d253dc131114929e6077888494cf299c4964a7594ea24d253bc275089e0da414e4a7589d624da539c1fd146129c61f7815094df176c2354a6d8b82158a055c309015529ae533881694d30c644984231846224d2533c1331149293e139842d06a60a221c4c27d05b2293a1c3c387076e0e224fec06d13f929961a58384942f0d5414445d184f61742299c5c10a6500c60b580308abf02dc2af85ef0a7517b603382a28ba701b450b44cf8816133c2e985fb0bd9298e0b7804102fd298607780fc8ad3179c2b4456b8b1e15aa52fc44908d529760f081f694b711040c24a5986ae0ef252bc08f015115ce0fb84fb0ae505ee0b5802d03ca05ea503c08f0189181650383bc8af708b430284b18bee15ea044c16501110d361a684b094ab08940ca4a5384ea016414e44b9897215562aa85eb8bc217aa2a9c0790aa617ec2984a51893e175a527c03d0529293612d8266949709cc1434a498bf21672523c16b02f52916139842705820a1a257c4af077900c610c8429006205f2521c427058a11aa520c0ef01fd145e1f6815481630fbc28b40ad815a002c0584a3f82020fda262c3d305160c2a25fc4c5097e1082083c3f9020309ac050c5cb0b9a162a044c15702c61c72002c101001a041a001c00500060be40504087811200240434a3d80ba021a51bc06b146d28ee1fc850f147327d42e145478bee151a51bc27d0702118c1534a3582e208bc0e3819e946710a40bd4a3182e2116c0e1819c945f17e42eb4a2d81de0462515c34b077928a616b8558944f11ac51185d8944b17042cc4a238bf6154a2acc459143d149e2938558944309f41504a1f84fa0a8a4fec27d143d16be4fe85ae943f119415145ad87ba0f1418e83f90b5a18042e1435f87a60d7a50ec27d054d06860b88465034114de2f78536943718042d645df8bde177a50cc5fb0b25285e232819e942b170c2d8c6010b61284e2a585c48a5314a42d745678bfa159a2dac5cd0b6928462cc85c10aad283e23585ff8b2617ec2ec45e38bc612a2207c40d081e12622f1c5ff0c02178a2f2c5290bc9283627d83e5091a14224f9c4fb091a27ca4ffc25913fd282e2c2854b8bfa152a504c0c302a5281e07881508aeb17f42ba4a0584fe0a041de4a0386920dd2500c06b054527fe109822c8ba310f414a45518aa2127e2fc855a893b1274209849e8b1b160c133452d8a5a1632291c5230ba2102a2b9c5730a1d27f62f3860693f707dc2b9c6070bce15ca2b6c6010ad927e6077802493ef0d2c1b049f58c0217fa4f9c25d07ca143c4f8c26b0bfe18042c149ef84b6153e09f826b012e162c0a4852b8a56153a29ec13f012e052406a854b0bfa14f24f6c32d13d70f741fc43fd827e0f140b0814687f70ff41cf83fa93d3090c136c25904d9) (q (ReplayFast.packedGroup 6 0x110c22589371299001e06f805b00fe02040ec81c113c6253415080070896217c00d84550bb2175c50c835b0b3a273416d89d485470d6c2c840078542217c0e0894d0896001c4ea859d1432176422a400781be0a8442f81c1039a24f40168429129a016c04082db139a01642bc80070ab62272150c2a105462752150c03701be016c15081a300fd0a8606f805b006e168c15080828b47023c06f805b05520b6c17089cd137215e41ad85d3129915e621385d08543023c02d81c1129a112c074857905520a8417089cd13720d6c2eb85d48af303a402d8037010111560e6893d085211aa150c05b05b60a844ea42a380b60a864ba84a513ca07fc5434103807600e401b893d111e217c2ce859b094a149c4f28975006207fc06f898d03aa083a001c9d513721154438800300fa01ec01b885f021a032c17c86b0800727544dc89df08aa21c44ba8051084e112c001898d0b9a101c2358223111e176444e8a1901de167442f82a1039a24f4017c0350205000e43889b913aa0754151807f11fe217c08680c7005e0be42ce85950a6e000c0ac874888ab068c0d4893d06d700ec0bf4311889606bc0c9430d84ae15e4116410d861a0ed4188408b893e0d6c1bf801b0b45001e229805902da09d424f8a4906b60dfc14e808b021a001a1adc45300b2127c5468192823f109c08f859c8653176450c83291489015e02b836a852f0d6c14b427388aa1352105c1ef041500be139805102da00ba150c037054117761f781528bab109c23545d18bae297a2e6c4270329172e50c85d91485168e1108118805f023401785a28b3b00bc2ce45a38b4616722e0c1c100be16622dfc35b0ba10a9603082a48b7b0fbc0aa45bb85e602422d4c2f91495169e21984728b47001c2c8459d85f229122ccc1fd08c20672152c459054903c650280f0850f09cc143418982ba27ba08ec27b023901960328188854700dc151459380b624ca114c2b90451163e22a8a768b0308942fa457f81ba295a0b5c16b1465051e09f814682fb05ac0be4149827e05220a5c13f0295051609f8144850b09cc1424577847e27fa0c7c16d031d0a7613a829c832705b40c9419182da0642285c4fb0a15144627d85108a1b13ec286450989f61422287c4fb0a1d159616285ee8a83163c2a045638b9a172a29ac5810a690e262e083888abf17042d145438bce16a229fc5e70b4d14e62f3853e81db17dc076445f8bfa117a12bc5fd04ad118e30084628a4b18042bb45218bc217c2003c5f9000d102e2ea840a875f16fc1d744638b760eba22fc5bd075d095e2bf825681db150c07640078a42001a1c4c525000d0dfe02c8a7c86fb09f42f6437b82de296a0bdc42b02f500c60d98030833b05c40ce418582de06120c0c16f0301060e0b78182833705c40cd429784f60a5a152c27d05490d3e140834e82ff05bc0bf429384f60a4a153c46306f90a260348a348463019451841a180da068208ec305052502de05b89230462014c4328817054e02dc40b889500ba0a240d1811d08ce0dec51e4289902e02dc491823100a6219414482a781be242a144c2a7016e205c44a805d05120474233837b80fe00f417342a7851202dc491823100a6219440b889500ba047451e808501b600f401c88a510aa246c4428143055e1b92144c0b7124608c402c8a071211065e0e080df147906260e080df010502de40b8895016e0a9c5488910816f205c44a805d023a2424496837b035a244448580b710ca2a7449940b7912a242408e837b121606b448881a3102e0a2416c891b125a0aa402e8051152e221401c819700fe0a8c0c480c710aa0234017855f016e14e42c8437b823a205c14482d9123624b415489090896225402e85ff148622142ec80390bf6164c54889110abe00bc42a890b05470754150c0e500fd0a26484827d102e225402e82a105460dec1bf8417081a117c4968931151e244414481a30afa2a6a144c11d089609f440b889500ba158c432838912360b1452185ff0bb222142fd803901de164c1448024871309f440b889500ba00f4149838907a60ef445282f3025229e40124563902e225408e844b02da017402881f1032615942c085dd1486246c01e808503aa242a203c2c50bfd0a9e0e28364832f205c01c8895146e24d408e844b02da109c02e8195034601fc48580c701be03944328855011a00bc15383670abe16642e085630be6065c20381ef03e2141c2ce455f912a03bc40b8039023a109c081c27302050a9e08e844b02da09f440b889500ba0a9c22f893103e2157c0cb4195889605b45288194926f017c0b881c103f6067244aca6b11290a2640b8039023a109c139801b011e2154017810385120d44081493383aa037c03f45ef806628022d0c0fd003602a229dc06106f3117c50f4231925a2a6c40b8a6b112a047401c80ef04621094213893312360d6c07f423194d62254077881700720174485811d124624b415c8379089209d42ad81a3035a01fc48880c701ca037c118885510ca0a7404685a30b4217042f785f30a7602dc49b818914b213b420389348ab711242ad8a2f14bd29ae54a892c86f3242454c8817110a00e402f83791245299e2c0856494b307bc28384930b3b1274498455b82da09d42ad859d032a0a74110836702310de648581c100fe037c1bc4287805e026c14345ff8066) (ReplayFast.packedGroup 6 0x15221a7c34f12e9067e02f819e94ff0aa423545458a4a151253ec353130529ee2738117046d29e6135858313ea180253ac3e30be129be257814494db128c06a49ef84ca27bc42f449787de281421080c1092e08123f8c3d707aa1fc42858a110eed18061f28600876728dc305422787660eec18740c3844e07ca060c0c3018129ae2b4854c833b01a40ce4a0b941609aa1dfc3bf1409030606080248c0b0544302811894b7096c12c878c8fe31cb428587f094b305440a980630189292e00d8118948b017c0cd4a03940612a2521c211118128f650b845d016114661f785189477125c2104a378a5a09a251ac55108a128ce05985dc9463138450b4a03891202c21b1c28b06c52536125826e8bf713ec51d42a188a60a8208fc2b5023d173616285cc8be3098c30045e187b6280a2abc15b1299149e0d685e0828310d429340ab805a155a021c043015503b60a080ec8b4f09842fd457f8386169a28ec0590be110f61e8851c82ff072c0bf437b807e15fa14bc43d052d0126024837a945f0f0c513c33507f11d0e1e5874288070fa42014a25879609a45058742943f066411945fb87c617ea508c3c91139142e1e58a1089a30f6c1e283f687570cb450f422793ea143c28583ab044e134250fc16707260fea286c3f714721432501c38b1405285e1f78514942302640a44a0789ba2a2a2e9c05f0382020a21dc03b039a10ea057c03f015e174a188c04d062100be50c802e852f011c14b4a0185c60a7a218c035086213d22e6c1ad0b9927fe02e8a2c8543015c53682a08447088c0ca4041837a01024efc2df13bd27ee2138a4a8083010421d45f7809210ea230c46103fa135222ec45d0935116622c85f6839f10dc0e784728aa7154c52349f9834e01e24f7c5690b11275626f8382887310e401e82e113a9169e22d85a693cb02844f64185808a061214ec3670539278e0238a60853b013c14e49df88722752209c413090d27561818292939b116c0ce4743813e05222a1c3250786027c0a485430e850e161f684e7022e0e124dcc2590456263613484b10b0d25d623b83bc929b0f142ff493d82220454012493587be13ec09f83c508bd1d0e1e18742926701cc06c493187da045c0a8492d87b60f7c3f545b38a5216ca491c263092615ca48dc113029d24461e2815f113a284c1fb490b865e0f74484c3c502be23fe44e8a1307f122962a085ce913b025c0a4443f8c4a057c3094185887e061244ac4df07d6145211cc1990471178e19385e2911f131c28c4885892607da438c49313f6144221dc43b0305060621d818090cb09842da485f83c207aa42ac33f016d0e1e276838690870cb41fa474385de0bf22f1c25d091a0f942f1440b84ce160c4fa85b487130e2420545b587ca1d0a1bac5b506e9205e4fa87428a3b0f9c28e84028e9327d42874743891a143a372c2ef063d178e2f1850e8b5f16bc18d46b187ca1a7617785fc8c03124c28745ff81ea051a2fec50f0b5e0c7a2fdc4cd0a1917e617e85430295103e2078a688a87150c2a645b58b6a1822101c19904050a9616e82a48bef10d454445f5806a15645088a4e8be7018c4fc45f188a6064a2f7c429005214c42978a23093e05ac0be831103c2112c026831108a2084c12f85ed84ae15bc0fb437980ce0de22f3c44b08d517862258a4283a301140e8402f886200ba2eac3ed02a5174e01f81048b7f110402481828b5301a4117819e8703009c02583808b4714cc537411d886a0b7c08e459b808e16fa08ec043023915e60de807c86ab10d41aa41d183a201f22acc21b0af101ae03585588af310bc0be4557886216a2293c2df08e5113622681928007000c42189df026623fa22ac23904461d0a1adc0e704210d5616b82928547017c04242a180aa088c228421980ba0212094c1d3007601f2081c0350862040c10c859b0a4e05f2001c00312e9040e1aa84f480fb10dc0c14003800601f2068c05d00fd014e2258031806210a451340038006277a003c05f038201fa001c039000e21c4081889d00ba03bc00189cd00a60344040807f0552068c0ec81c1039a278c4a6893d0852156a068c00710e200e4081889d00062734074831513a9000e02e88ff025203a4001808503aa04d44c6400393aa001c43882a905b20b744f1800301a104a6003808100fe0aa416c82dd05b607044f180031299040e09088fe81a325342e0831713c9001e00381a301be016c03f8103129a034400380df00b6002c01d893d0352278c16e82e5139a275418980c503fe2792081c0070346037c02d81fb142d034600381a301be016c041803900fb223c4ef812911fd001e06881d913c60a8c4dc8007058a277a003c07d054626e406881cd127a07644f182a110be00b421481d5131a037c00381030072275444780310aae289452582f5068101f615189b901a20aa403e8006854703440e6893d03b2278c214857903aa26340e0894d01be016c15182a905b2273422a8059032a175c111835b113a006c2ad42a3807a037c02d808081a3037c02d89df0b46223c06889e3046225342e889b900660d542e9800b007624f4218808700b60aa416e84f5054627322e9c0df00b6020c15480068ba300f4171808281a30a8442f857913be168c44780df00b6101c4dc803d01060b844ea88ff01a2050c34e45a381be016c01c807e8af3))) (q (q (ReplayFast.packedGroup 6 0x10d43ac8245122e13ac274846d086610d43ac824502ee05d42378435086610dc21184ef09d213ac4c98983131e255427a85950b2e177c2f584b30812120417d82f710b60d6c05b47b382ea2454487835312251d660ee81f70f6a1d643d98aa188fe24aa505c3fd02c2282a54fca6d13152a2e2a58a7d8b8a27b2536ca7d1325279e15682c710420a544c343b587760ed41ae492b9256279a4ecc3d306b902de05b89d9043626224f0c93b0362262a402c087100a26ee09b82c7130520164158821055a049c41a82a71009226e158812313920a9c44d492b93c20d4c4dd44058aaa1012490c92b055a2482535c21301b12636196848d13da1a9e25485e50b91102e20583c50d46091c34f440b878a1a8c35386ad04ba102a353c3c507821a9c3078611131a12d628d81dd096a285a086c10d02ea02da2e9c0e50ba518061318600879b0f3420145ef835e17ba2adc0590ab5022e031808a94cb09843c54a4b87821d261ef874907ed1e3e12e825b04b21e3a521c391072e1a12508c5c507f11d263a485c294130f7c12e810693df0fec4dcc0a104dd26361e283c30d490af615e89ab0562270a4a1c2bd104e0abc41742bd857a0b244cb48b987321cba3f1c39907261f8a391c3c507860f04391450d87be143244ec0a70049217e2a5874290a70fc40b3808902b61a8a3f8c56307f50dce1ed83728027004c52547c794161d0a0eec3d503b91e1e04f847f10bd04362df818114c604323a2c21304ad1cb60ba87ae8d3b28c444a8118892b096424a464d8c6a057433944b5890612d2325c7c3071e1f1a069c08901a516261ea835c8a2309841f2848d0d39099607a826481a7034c0638a4281a7068c069450b83e2250a260c583097b27d454d425783c2095a257c241043d07a62b38257042e07a224ac23f1319006e00d8015018908b6120822c876709741d9434d842608fc4dc4301882e106c24c426581f21cb20f3c3ed14c9077e12384af0bfd062624684910f390366085834c81a7034c06c81890a361dc43af86f10c96193425e80b1142e12540fa876504b209942c2854b0a1612d43bb418981b21e044f9877081b303640c4851b0af61c7206cc1890a3603643a589f30ea103660c4851b01b213020b9c25904ba1f4a06cc0d903ea214c4f981730f0e09ba0b9c0970602161206cc0d303ea0cc43d78199012e1fb4126848d0a22094407a81450a9a14e42b485e501b2079c255806f02e6077a288c0970b6a180c180c54b155106260c486e7012e1d2c39f83010e8a096411f82650b1214e419889f301aa28cc3a8430183121d2c4f981f50ea1062606981890602230225ac1f7140d0c0638e87f10af506260c48097018e02b425a41898a22062418080d28bab27cc3e9430187ae0cc404b84c1109222e41f7889506022824302451181a606243f884c1812e13043e987cb0fda08fc12c80f514dd13064f984c10f9a09841f28331091a03d40a285490a9a27d429c851101aa133405985d50fd107de1eb81f6896b031c25a484d868621320c4c1891181214e26087ca8f0f091c3f6418981a6025c06387870fe206243e547f1816207fc2ee418983ea09343f6824703111e1e06380970982214c2d080f5110513064f987ae83ef1214260850481a7034c0fb8752897b07d455041f78ee2096c3af86f1048e09942c185851436152c2ff83a3073e0cc405a8491063d07762618504831303d454f40d38312034c38386f90e3a078412d81dd04ca160c2ee856d016607dc244851b0161077611f81f50e21034e0c480c7041a025c0ee873f0f5e1e1c12d81e101a608f42ee89ef04ca02cc2c185890ada14e453681f681a71e1c3d7851b0162122451981e104b6025c06981f714221fc42b787c30ace130c0f584790a09077604b8189018e08340ee85dc83eb146c51841dd909203d425e40d383c2025c2a4854d0ada14e42b480d501a6079c0f584a300de05cc0ee81f48313227438387af0f961e1c12d826b0312160c1cf89f50be1227644e823d15461be439a871d1516078453584fb154a0992551caa3012e2a9c554c0f502892a9e53581e1047a15242a5858504ca1d2c3f6824d091e13ec06187cc913b227437c87350e3a2a2c0f08a6b09f609ac552c58313ea15b40618a7503ee1c4439880b3151d227644e8aa38f2629ee4f9879c913b025c0f08a6b14f622741cf83a51546180c2c2826b0be21fb253dca6b0a92152c4fa858504d61fb424784fb14ea030c3f48a7b0f9929ae12d82630fd9217e42f8a6b0e852a8e09f854b0ace095c0a28215842a079a550c765047e1dc254fc84b10ee168601f85a094af07fc106457b93e61cd225ec875007e295a1a6c261099a15ec2d341f9897a0d320fac1f904a207d24c6c98d0aed2a761e480fb028d12ee01c80fc801b003400a807e896b0d0c198884c880b12ec20284b4953709742da4a3b892a28ea2e9c0370ba52a66246869a952f0cc41a288c687670ecc2874a9586962a461e9828b06b9044e089810f004928ae1e98a2a90e3152c44e45418a8203621c4c3e510e1063653581ea8187098c2b680c2831706340c58388827301cc09c488584c6221219cc33901b12a3e1f6811702a914ae295860883bb061c0ee41df88ce077a2fec3e50bf92a361e480f7028d2a2e24786f8951302d44314a8582a2018c0a949758a4a) (ReplayFast.packedGroup 6 0xad415589aa80830aa420a841104fa09ec13882bd08e609ec13e8271057a01041a980b704e209f413d898505622602020c1a3016e09ec13e8271057a0aa420a81bd056201044d9821b0386073c4a4891d035600a42ae8a230ab212044d8421b816e09c40de82b104f6256a020c27104f609f402082bc837b09ec13e8271057a010413d827d04e20af405b81bd090227120dec27d016e271c138827b132e00ac20a82bd0552068c4b181c3039e252c49284e9035502de13d827d04e20af416182a9082a104415d82c708e60ec412280b7008213c44cf899d037a086c141838c8437106420a827d04f610dc54c8499133506f625681a3058e0aec13e827b07220e5c2c08947037a2464014842f0ab2086c25c43b184f609f413882bd06a713dc05b42bd857a0aec16882c713310a0e26183b084e309f413d82710506250c2408838850709c4200827b04fa0ab41628481106109c6161827106ce0a0c1d8838c850709f4141827186a609c41ff827b04fa146c05b43ff8d2a106420a83fe84e310541a9827d107a20bc20084190502134c41f838307d6126441d84ad089e10b4138848d0c1a122c26744d386a609ec13e8943008220e21d8c27b050216221a9c2c304f60a041a9858907190d4e13e8401055a0b14418883304f60a041a9835d076201041c1435388020d4c161839b0d0d0e365218691071a1a1a240c4f1016d100613d8401103510de1f58480880309ec405827b104e09f420a82a910460ae4414841108e6075c09a881c85870b0c21b827b04fa1002161c27b04fa0b0c200c2a5016d0ffe24c848d10750b0e13e827b0586209c41782ab106d0b0e13e827b07fe0adc161899687ff09f413d89a3056226f2152c27f05020ffc20083bc85430aa420a841104fa0a8426988eb08e613c40d1804109ee239c47488e3118a12b4163880d03a6228c10d82a489a70a8415684d311f113a62a8855889a70a8415682b105521054208804109e213dc40888f511ee232422784730346074c0e488a7116200d402c8225146a1562150c2a9082a104413e827b11c2235c23984f10346010427b88dd11be236446184ad089e0aec40581c9115e016411282a108a112de07b887a8543158429082a0886f10dc13e827b096e208c1598824896f0afc156882c886f0b1c21b448184fa0a044ea446f8b8a0f741fb446d87260e64342445787d228121f3c3e7140910de13e827b059a0aec4ca441392e20dc444b42fb881a104a152c42f006a0bec152443380be15f2025c04b019a0b3c03c4423809e00a42a94409862a218a202c51309310fce2e58a4e873b08841b389fe86d301140c1408781d2021a0d5c1ab15050d6e04488530da205643554347808a2902164c42705922a0219fc4a10005009e01380cf00f10cde27183828667017c01d81bb01050bde21382af14bd0a961a9842d096d0a861b4844f09a50a5624785fa82670694150413180ba15f205bc0b7026620d2057c1d912e5010609880af03b201042758973026a2302142c0c7068104c627580410262210409a8814826304dc09888f8815f0aa4057845708e5083e4b98967055a2582099c9a1058e272205bc0b710820ac44da40b7855a0aec4154041808213bc27580af08ae02dc410813305c611ca099c1d912a902de27584ef016e262a090c02913f1010627584ef1316010441080b782662352020c0b709d613a4277898b14da260c4c980af08ae2554020898905ca29da020c04106ce0a944c381d9062a0c4c435899101be07fc10740418242261c02082950739010621685b90b6e28645248285149e05dc17b82f9006a25144c7885b0082245a090c2dd054e226409088d4852b0fcc46a417788a6294a05bc4ef09d6260c4c584570552279a057c295016e05dc19980af08de10d423684ef09d60cfc19b80e910090cfe15f82b313410cde4d482ad138102de14a8177016e02bc21a843709de13a4275892112c20ab44c38337139d0a5622b833308da0a520bbc33302ee0cfc27589c8867f13ac21a80af066626d41558973067e03a44e9433f88de0ccc2368086866710d42758333136a13ac199884109d613bc23680af0666226c4c54333816e02bc21a843709de13a427589bb0666211440c8821066f00d41a9821b080a1562199c4eb09de10d405789bb10550bee2aa817c85070a6c4174245930a25f4163881e82ef11b414f40fb81d20d1205bc0af08de10d4219843708da13bc27484eb03ba07dc28283d1016e03ec0bb82fb050609143d942838e0e1ef404f8333050611fc42e89a706b6257a17dc337072e24ac4e98973127627840f2835b068e03a4400417782ee1c0c3dc809f066611fc43089d706b625da0bbc24502ea245a07dc0fb0dda1dec3ae8161048a235207dc0fb0eee1d6c1cb8245131503ee14180fb048a1d7c1cb89b481f70a0c199833f12fd02de05b87570eda1dc43b58397050626c44c0821b123902de05b87ab0fb605d423f893e816f02dc23f87a90fbe05d419b8854816f02dc14187a90fbe05d41cb8938816f26b448f83970e5902be2378433086e11b427580b70e8e07740fb87150f4e1f5c3b487d501f605d404f847f111202bc42b40b788de10d4219846d09d213ac05b81dd03ee1d3c39b8aa10e9902de27584e909de11b421984350eb2091454f84eb09d213bc23684370866)) (q (ReplayFast.packedGroup 6 0x77e0ef816702b618920efc63502b219ca0c8c399072d063e126847109f105be26189f6825f147c1e88402805b05640ef4017805a005c0638171001e007411980a91096003c427812f14c2211a016c24d002e00b40638211109100b6063800f003a02a200bc1f5002e025c31d89f30c49005e00b8641049a00b41ff80c7041a22da016c16f07fe22840168171115a005c320822103de287c11a818f0aba288c0bd8a47119a10bc28188d0831f0dfc0c8818f118a112c03882a711960b7440443ff87fe1924123864487ff025c30f82470c49005e00b81a3018e084200bc0c702e222ac0b7889f0346003c00b81a700fe201a116c21304590fa619386e481af035c45283f887cf02fc0a743d987260fda1e7c3db07610f261c984d086c30d844f1835c877f08bc52243bd81a6185a008c08f007e0042066c8f110c6033440943b187820fda1cbc15b096d004600885f28723004425a41138022044a1c7c0111475030600880c0871b0044503435f802224f21a9c011097d0c8e0088420804b00440124307809a17bc09042c3808a15e2017c0ef007200ba136c23f04d90486026812085830cbc4f542a58022029444e42838fc61f941c787e884f711fc3784023865e041a00cc09910990046152801100320e64141863080330b0400c401f867627ba00cc019002218a200cc011003e006431f401f8046007c008861084d3162c2b18280804709741ef833b060e0fea008c01f04f6008c008828301fe09a433580f7073221ea134c2830032007c13d826913e60e6434542698506006400f827b04d2186c3458a8d0a961714140c33b07f509a61e2801f04f60b1a11cc25d147d086e12e83df041f0f1451f4119848e09a2020c4e70435007e00f804081f702dc2f840af87da09f2020c2a50082006407d8663015e08e4161832d11dd02be00c867d07be13ec11c8323067a0b0c33387fb078628bc17785fb0b86118c14182810cd624c405740fb8032010407d83d907da046434a8393041e0fdc00c82830d1617142a58a8d0c7d0466107825d05060464183c8170b85083e141820e858f0974157c48d0e9103ee02080fa8393284c15540fb84fa006450283d507ba03ec2e185c513ea152c1578a8d0d16180432840fb877e03ea020c04105820722161c48d0cf90b060b3815b0c510afe1ef85f0857b098c14a42b390d2142c4bd41f1916a240c0f88862856321c42e242af8c7e180430e42ab82b62a3205ac263092602d42fe42a580820722150c0bf151d0a0612e82610cb109fe13085fa8357056c0d5855684fb02fc0a9427b82be058430a42718d4e0fea122c47f0a8508e620c8415093200661f780230032054428d869c844b02fc2ee421b849a08e2107c3c5078218c2100c0a104d1076e42f85c483a7284c2ab41cf81ea04ea0e4c6770392056431c40e18bba038405841c98c72073c0ed869b0cee07240e98147097a15220e9c27b0502074a0edc1cf0392146c44141d387960f24340835f0d0d073e011801104f60a0408284c30b11072631c80f50cad06f62a5846e8357284c1fd413584c61d2208cc46d07ed03ee19683f881c302fc24d40b794720fd2057c3490cdd01061e88456803f007c08c82b301f602dc057827b055201040d58958816f0aa40708245016d038600f8119057203ec020827b01d203844ae81350541038602080e9003e046415c80fb04f60384074827b129d0386070895c823303ec08c8041037a09f413d80e912ad06f615480b7048a046613d80fb04fa0aa4020801f015e06ac4ab40fb8232007c15f82c5055a02dc02082a904fa06ac4df82a501f506ae20a841114ed046600f82ad058a06ac09a8118835709f415088e48233007c16282ad04fa25444b280e18082076c0d540b781c2007c0d5827b016d038600f804104fa09ec10781d9016f02dc15682b9136d02de13e827b13420b144e540af84fa09ec057899905962652057c2b90566269200fc27b0082086c138801f016e07640de401f81c2086c02080af003d038610d8041003e076c0e481d303b209c40d1827b09e213ac4ad8953121a25044b78971006a01642748a54803f007c13d827100820aa408c82af10da073c20c841504f6038424c8319135d046600f827110de046418c89da823309ec13880410552106420a8499039e03861a08345079e0f9a00fc01f00820384154824513b9007e00c804101c2007c0628271055e0104070827b055204644d782010555046608c827b04e20abc25089ac82330ac418382a904fe0a041de82c1058609fc158830705020af41de8419082a04644ed83ef09310466158804101d2038410d82c304fe0c1c14083bd04e207240ed8419082a008c00c8953128225b413984050932080c4b883eb023208942098660858709c402082c301c203a418c8866858709fc158830705020ef415482c187d20d1215ec27100820aa413d8467055e073c13d8345054a26d2158c4190822121a138c27d04f6265c10d804104e226f416089c303b2258a155c41f0832105420880230032004420e801f068a0d040628499079e125a138c27d00820aa44b180e91392091615283448437004400c82a90082020c13e827b0356073c4cb8963138603a416089bc839f02dc074896b055e256a0dec9690556256a0d5c2a9082a104423940b7816e268c15789d0816f) (ReplayFast.packedGroup 6 0x4447b40638062016c47e88f7086a011c1aa829311d20b7c4788069116a00460928893062a218c031801080d3016c47e88f7026e234c0e388bf04620adc045405b806200a4154805b116a06544748449019a0a5c48288f7018222a40da8229026e04942eb88d311262924034822f053a28b2060c03111ee016c45a84410182033c03488d3024e224a066c0290516016c45a8031008e030400a80fe80b700a41548031089606bc06685310a5e288c52481210516016c16a8305060623dc47488510006015c0bd8893068e22a202dc02902420a34081803102fa016c454417d91e20484066852f093e0c440f7806f008622fc2538003061203ac1064121819a14cc2ed81af00520aa40188297120a10942f340cd835e00a4154806f006205f445484290242033416a88f711d2049444980ef035a0a5c48282290bae156c24f806315120c420d6c04705162902066c8f1008603320bec10302fa00c202dc05b06d1030606088be819f06e41b440c18182240c06781028183065447488f7026e234c0df80c10337049444940c182e200c402380ef045e066c060831910c5065601482d511e2060c01482d511e222fc23083c8805300a411e84670062166c27c40298062234c01488a902fb086402dc1cb117d00a6469805b005222d40df88be8053234c151805b035a00c42cd8905084a1ff43ff844b117e07544098029009a23dc2f381950bb2175c511849f02d605f40c9821704be0784092830c8547016c45f81d510260b4447b405b854622d402d88130062011c47b812511260d942d48069045e10345168a9307da0d5c19b42a380b6204c02681ad0062166c482842511ee0b440ca8221049d016e018857d00b6018443188e9117e021c13941ad8062068c0d688d3043222a40da81a9102605b445a421988820da20d6c1a3036e06cc0d6881311520a8c45a41d781d223c20c1c4a51205034603082b4819f06fc2cc40538a02241a018c88111ee075c47b81831152014c47480cf11fa112415c8429117e220401880d10abe176c23581a9116a170448184a5094223c421c800281a3033c47e8449007a22fc02b88930432034417080df010b102447840318346075401888d280a723dc0c188a9057222fc06788fd110202140d181c103aa22d402988d2810b00f416c806101090b2e4fe88b48573033c47e82b9059623a44788439028607ec0014313894e23c20c1c8bf007a11040e6818285c727f447440cf917e033c4318435062e204c50082e30b1e0c4a166c863140223a421a82e30b1e0b3218bc8f7025a2202045c863086a022c16f8a6908b20c4e4818307863223a2045c86311e20c5404542cf886a0b7c53482cd8632240a15bc86308b601b40a082b591d209ce18a88f083af04b440940cf819e220206ec231117d033e06788be802322fc0478813034e004415b80c701ba048418988510a62240c51181ff04e605ec0014011808623f445f808f102600440eb8103804e234a045ca2911d1009e09b88f6802322fc02188fd011e204c0d3804d0206004416b88e901160d9c0bb85a514ce14d428e802703de2a1c428408b917e010c47e808f1026069c08182b511020134045852f004e0dec428408b917e010c47e808f1026069c00882d711d223dc092808b11250ad645f804311fa033e0478813025a23da008c04311fa22fc0478813034e040c3578643019e214400888f682070b3447b408f80b6037c0ec85d0808722fc0818851011e037402183c8820702cc3fe87ff0206204c16780cf094a0c1a081c1a9089610a445f805b007a040c47482b511ee164c46981330062224c44080ef0ab5040e01e88bf01be016c16c808080b3040c47b402f88a60164017855d0b3e11441ce817685cf17040fdc4a11205001e47b81a308ce0aa446f831711d20b9c074836b116a1704481800711a606cc454843b067d001e2e089030892001c01c88810aca164452480570632224c43181fb077d0dae0d181a906d622a218bc2db11e20c5c45a81a9115210ec1e4c4a700050c5e2e08465120624dc18b8862877b01541c4c44905ee101c2eb88811492071402b889280ab109c0ea81cd0382234c45488b500aa040c2938893110200bc2ec4011825a0494440801111250a8e01d82a2863f155c509822281530fac26f851b0a29015602a80a88447056c1e44201848229aa0b7c3d502dd071601c80d083170564546416d838a10ca0a1c2db0a7504160b6818a81c32a1430240a9835a088a010c2630711007610083f6802f106c20b80e0801f005c18f86190a36003c00e80a90bba184c30780210162295c42c88c1028605844458617079a041218fc0170c26183c1de8161063d0ef600b89f30c250c7e0978616802f04bc20983bd002e100c312861f0c420cec1ee89f3047e096431d826f020e17741f78a710b060e8c059810914360c7c24a8489111d100e0978413002e0ef41e28405080605242a585c50581100e1e28403065e106612c83dd020d10561e28a08877b031c0978413077a19cc4f9851b0d2d104e32680c702d210fa208c3c511fd1016312890b0c91100e31080970c8d10062a585c5145d0ffe12e825b0ca50a5619d829487a30f144f643b1876229d41c9869687631a4c15f868c872f2794137437f87be143a061c4fb03c2123c06142a7812e051211ac3990761)))) (q (q (ReplayFast.packedGroup 6 0x443048563025e19cc196862503be0f141fc40118c020044327402b82c227ca013c02b004e19e2015c00f060219e400883ff04d6160c2c589f50ac6003c18080110ca604bc34b83dd065a0fec11a8a2f07360ec434486830cfe00a62618a94804f04bc0b38696802305c405f820480170784442400784c60a52001c02711fa004446f8003058a23da001c0270022000c01482eb0006001c008802705d200a2003c8bf004e23f400384430896111445a890303fa01b40d089311439001e00888df000e009c47e842714a223dc01388fd0006204c45f802b10c6038c0338137024a04b44698893110224bc45a831103de03140058a60805723dc01388fd000e004446f80031026109c01582c906a2168c0018813000e04b4440838110a2049401f8a41112500ae003802711fa004446f8427141d000e45f802711fa00bc0018313000e00a401388fd002200ac46f402f887622a401789030b8222d401388fd0896004446f8035000e014c48283f311ed00be01388fd0022237c0038029094a23c4015c0e905b623dc1de88e8800f00ac001802f000e204a017c1a3004e23f40da81811151001e014802711fa004400388be805722fc0148011004e23f401588b5035e001c409402b804e23f401588a9036a0b9c409402b8346009c47e802b0b3207ea015c02711fa002402f8813036e05fc46940298052204c01581a3004e23f445f81af116a06d445481810006128448181fd041100ae018802f11d2004446f8029102600ac01388fd0bb614cc01b803311e100de01b8851004e23f400888df0052204c01585d9143227ec17a88bf01ce0d0201bc02711fa004446f8029102600ac2ec8a1913f60bd42ed8533005e23a42ce838111e2218c1be8465116a01341428078805f004446f8029102600ac01388fd009e0bdc2ec85db143214cc4fd807905ea031c194802e8067012c4318379030500c600888df004e23f42138a5f08d623a401388fd08960b2a014c8bf006200cc4748029116a07042e9885111ee009c47e801111be0e2408f81d6806323dc01488b5004e23f401888a90366234c0b68881117e1704481803311d2112400888df0aca164452480570632224c0cb8862806300cc4748029116a22fc199803b00ca00c2019c029059500c60748084805300a44548031000610ec45f4031805222a401388fd094e22fc47881cd010d00a601388fd035200a42ec8038805300a44748061117e004446f8035004e23f40d48a1913f60bd402185d7093e011400182fb006623c42ce8851006e039401880828067061c0a1837d10c601440194045804e23f40d4801111be00d4511816b143211fc4fd4043804e23f401cc01111be109c2f34029804e23f445f81a90022237c014803180aa23da017c34111e100a645f801111be009c47e81a900de1ff43ff802911e203a4357803102ee00e42ae802e80730f8401a84271432288c4fd843102d60bbc1e38349050e15041d7403183521694533802f84161472014c8bf004e23f40d483310d5e037c2044027804e204c01888bf0086220401c80290b26218c017857d010e0342017c8bf004e204c0218881007200a42c9886305ca0b7415a40298086220402d88a9008a009c4098029116a004446f88d3034a23dc02c82dd11d204cc017889280b3016c4548029116a234c0d28043110201140188027102604c422a8892808700a445a805b1152011400888df0086234c0d2805880b7009c0948812808b009c409801111be0aa447b82ad053e23a2018c0270062204a013c027008900ce45a890303e21132014c0630066204c01488810256046c4698289112500ce00888df0052220401981291152016c42880dd10c6023402e88f105f2032c45f85c1120601a405181e5000615fc16e830680d314dc2ca84a30156000c154857e80bb22fc172808680b7017c01b805b01b601fa02dc86300be016c53988e880b722fc18c85c11205011602188d2805300a4021c4f7120d00a606e8863008a00a440988d308b6010c0ce81231125010e02182e2808b00a440988d3055223dc16180451152004446f85f5120a13c44834045836222a4022807c80870c6448181fd117d00a60b8805f00722734014813101de071417282dd004a02ec478840911d100a622d8237033d004601488fd0022204c45f808f059900c60ec88be80530044409802905c223c445f8031116a17040c14031805200c42af85db00ba22a421482a90352179a018c0430022204c01482e111e223dc154805b11d211240188057062a224c43181c501be22fa021c05d11520044409802905c223c402d88e9062a218c02188b5038222fa02ec03100ba0614482405d80520aa402d88e90892004440988f700ba224c02b855f0bb60b844788229094e068c2fb800280bb0044409805d116a06ec2df405d8022204c014803101de0614482842500ba0aa402d88e90ab6068c10c405b8022204c50082d9005223f2008c03100b623f447b80111152074409b88d28023016c47e88f7002223a416b806b0335004602d88fd0022068c0d388bf116a08c422d8863028209ca008c05b11fa004445a80dd10c60c5447882cf00c7070c45f40118062016c47e88f70576018c21a8047024a224c00888f1023a0b7c4ef82ff10a22a4c00183590856079421180c9029a218a008c05b11fa) (q (ReplayFast.packedGroup 6 0x66077812b0032035435280ab07da24c40a8870d04b20f74197810702521c8a06ac019025603fc05480d50db103fe095801901de02ac07f83c504ba02ac016811f020a1afa08fc2c10d6d03be1f8812b015a006405587170d9a1dac04b80ef109904062ff87a881ff097408040e584861e8206bc33b121103564858778816b0ac41fd40ab82b605943524051848202d2020c47f023d006605483250032059c09580510266010406a80ab0082059c1e184190d9503560b383c313ca03fa020c16707862a3c05980d70082026c07280d48083059c1ee8a2f0b9e14b4020894d0d65035e54780b302ce1aec1ee80d7008204b2099c01902630f0c0b3804c80330c941f6801902a602cc498816502b604ac35085110d59006619680188083045c020401982560fc405681310032026c4264019826204ac05683f100321baa098c12b0d6a0914351412d80e61cea095c3ed04fa0142094c34b07aa049e26183608247173c12c8243146d047e3e38251023d04862ff87430ec102de1ef80b70a11047e3a1809f0319047613184fb0e89046e1ee840081df0cbc077406987a601a201fc247007d044e1c583ce817b059c05e403d85b200f2011c169004504160ae854e81bb0b141f940b9891e0e64525406b82b61c5202fc15b064a1c5a028c32d00a1014e3a185ff0ead014605480b900a2017c02986f7078a0372029c06b00a61ca202fc0a9017201441e183dd144e17142a585c313ea017c08183fd031603cc0b78a9b0f31017e1e1805e82072a6c37d40b981721c5c1e2879100a20af405487e08173014405480b90f2a0f0c246827f12621e2a05cc0a90786014405c82bd0e3d02e602880a907861e1c15e877280a3059c49883ed0152056c38f87170dea02e402880b302a503fe4f4876681df0c9436640e9891e04d2073c21301ea12ba072c5390b920b0206fc32d0fe1033619680cc81bb01343cb40db84b200b2068c3c507821c62067c1e7004f138c01340cd868a23b2040c081101d032e123826e8193123412383b2818b162c2b18a2e81830f7400e40bd84ba046205cc26314c900be12182470f49009e1a5802f004e0a3c4ec4087848e0e6400e408394720afa008c12f002101fe03c85d680b7159c12d81e1042a095a01ac47d02f207b2009c51b0162285c0fb80348023004c3f48011010e0234009805b0021004e00880870106004c19d807f13e6242c399407f8dde10543bf401380fe29c41f781f50a36004c0588a1703ee296401ac4d7006901fe0088087015a01fc19d884c81570cec1e1809b08fe02e451783a905fa16ac296856b015502e62e285cf0ace14b4055c0ab04a209aa041c011010e020c3b7892d0676104438d40b581f204ea041c01106761dbc041871a8157026c23f81ea8147124452e408f878a0f0c392408d93e61fe2045c073049204f2043c16502c61fa2042c49107d1020e1e2815f146614f203fc07f01360264377407f8eea025c392407d88ee0382021c043020901e6021852280df01d419c406d848e26e2035c3c500bf0f7402a4007865e001a008c12f0dba00440ad86a880a3124c19286b08023004421e8050802300441f286de80a300441ee86dc8023004436e805100bd018612e89f10be1017e21e86de80a7097453c40118022146c029405584b6041a029c40b0dbe1b3c026c32d1411004602886df142e1b3c008825900990046367840b002101464f986ce809b1384363404b83b628ba021c04d00a601541ee804b0cf601441e28043065a095408340538096014c26f851909120182029c06b00a20134037806d098e01e402f866900a619b203cc051009a1974029865e80bf014402f89e880a70e2c029406f89c201b628c848900960186028804d078a0182035c06b00be01440fa80390cb61994136865480d70144025804d04ea09dc19285dd016616b202fc58b0ac6014402583d10099010e028804b009a0f1409f83dd00850156026804b078a014413c8277126a29f2028c04b02b60132013c4e309b2009a026c12f0cea012c0ac804d0d320974135858313ea04bc02680550d31013609780a90d1e29c408483ef02a602cc28d83e104f209d413b8a170162131c244805106ed012e097804b0c6d00c61f6803102a9012e02f83930c66012c026863d09be189c0b385190912018619680608097017c1cc862f072618cc1a5839b0c560f0c261804a8087010c1968a1080d30a2c19e83b50615018603089ec80cf09a4135406586960e12031c259003901862e18a1b04ea09dc1ee831a80bf04bc31b805f009b0134313405f8c7a017c097832d0c6d017e3138061025e017c31b4061825e059c31b405f87f6170c50d85dd016609d413b83dd06390176263851b142d009605e80b90049016e28d80d280b302f448d404d865a013202bc25d04d5015654d867480a709e413a8373142a0f3a028c5b3064101361f2827504ee013201ec03d00c20202027c10b0929013654d848d0b5d012e3168a910c5d001e00383a3016901162ff89750459010e13b827908bd00fe07a815914dd00ee2418026801f003c1524039801e0e4201bc00f022500d6007838e8067003c1c64031801e0d7a017c00f06a5009e0078322804b003c012401784c615ca008c32d020d003e008800f0a36005a008c011025e077c4f980268023009c180800f07ca) (ReplayFast.packedGroup 6 0x1714089404588d212aa019c1c9046900ae1e2815b13d9009601286f3004a059c1e289ed0056173c29689e9006500ae012878900561bca020c3ef0a360f5c0204025809e009412d80a9008a1c1401c816707b61c0c19683c1020d011601280a904b600e402287c107ba0e4c02a402580a60094384805b0e0a0234300405b82ce1c2412d805b01721c0a02dc3ed14560bc41eb805b019d023651c83aa80d30f14545405582c2083a024c0a10755011612d80f7141500960b083c50049010e00d85bc804b0f74012403383ea1e0a012c32d00a9008e1e280228043136c0fc401794c60122004c00901f9002e01987af0066002c3e680430fda090410980450066002c3e6877100861fb43c9871d027e04743018864801700cc49880590ee21ebc03487df07ae1c7407a800b04fa0f9c1db83b9021e003c031874b009205d409380050506221a005c0330f5e010c3f680690fbe1c7407a83d7091a24c41f280590ee21e4c24e81e1011a002c23c80170166053c0a9810f0772003c18785bb052200da005c033008624c43f687af00d21f7c38e80f5093a12343b88793011a130c13181e1027e0f5c02c84fb0042043c007808f076e0eec0a980b3004a002c148856f061607a40718978811f00cc3b880430fda1ebc03487df0e3a04fc3c9849d126203d4246808d098600841eb83608043098c0f0848d09f6053c059800b004215bc26381e9046e25e41268208811b0014141888c80d31dc43d7847f05de0c9c38e808f01ea0f2c2fc4043806608943c984910ee2078438e813f14e204242ee80b30f5e03d40fa87cd04be09041098a5d0bda15bc2b883a5075a13f427f854b0aea12c4076814b01ce0874115809d012a10bc021405d8a56219202dc4c306960d82022c0af01b21fa2020ca170162135c22e8039069d00ce022804100661ddc3788159002627cc3c0404580661bc4022805b00661d943a98a7102121d7c02e825b047e15dc258858704cd016e01986f103ea011604987808067016c019808d02e6028c0ac826b0b0a175412180690089028e39a87110e0e08040578730812705644f9408d844a00ca034c13f023d00ce02d8a5b006602340ac871100d2090c2c6408d94b604142c1858500d204fc022824701ea00b406d839f04260402034c7350df2030c388403380d20f5c1f7805b0a3602a450b81f700660bc4070406980b6296c0208727027e0564055405b80b6089403481590e6a09742da860b0a5a099c12580630dcd01a6020812100b608942bd8045048e09bc2c2854b03160314261806880c702fc0314069808a03d42c2854b028a024c0c580c50b0e151c05f8a8f011a27cc03483e680b707d402d81590e6a09742da860b0a5a046c123870680b707d453d825b04d6160c2b680a301662a3c02d40c593e61fda02dc1f5008204840228a7b04b609ac2c385470b0a152c2c1856d03c2127407f813f031600b402d839f012601843fc87f70922028c0f980b3030e130c0918069821203141ca80690fdd048e119823b049a13b410482b282431c9c0ac81f50241047e07a821301b502ae39387bd01561f4407a81190426047a090c9f30fe9047e06d8584809301240c0830e8237099c526825d0f3904160b9826a81ff1cd407f83e30e6104063e980610f19016e2a58149028a0e9402d40ff8e6a018437c40db8aea152c0a38145043a087c1d281e503c607a2022c9f30f95010602086f1079601143c0825d005a1d7a022c6f102b2146c0fa80a9142e1d943be84c704b2042c022875e8083036c28d804103ea1c4412c824304ce160c29280a9142e1cc4263810b045a1c1a06dc0db0083056402040db8e6a09ec2f1408f8ee2027c38e4063840e080a027c10100a6012c00c851b142e131c04780ff07260f6c02787a10e021ea41e280ab00c5013e18f870d009e1c5a047c7cf011e1c943dd80db0fb9037e06f858a820307d4029c04b00a61ca4025805300321fcc3f08167078a088c2e2854b0bfe1efa06ac39307be098426680d507421432029c04b00a603fe0b3815b0e2d014e08083df0096014c1e2871701921c02029c0530b8617144fa854b153603fa080c04b00321f74047804c81ab169c08580d481ff040438b40c5848e073a042c5490b621782029c3db07b1012e025851b010a014c0b38019018a07d4058848901fe0e4c192847f04e103fe0b3870f07ba048c51740c582ce1bbc1ed8a2f0b9e14b40fa89e90dd10216029804b0032059c1e181f5010a088c2e285cf0a9614b43a185ff13d21d52042c167048a059c07f83dd0189017e12d811880a7012c1e1801907e2014c0ad85dd0166017c1ad871b044a0f6c1c980850de9014e02583c3003204141ed839307ee17142a580530dd60f0c1ed839307ee11fc19a85c90bca146c501408587ea170c50d8084820b0f0c08d871b0bfe1eb2072c02f04dd032e0b3801e8097006402580e5023e059c1e1810507b60e4c1fb85cf0a5a032c384411f81ca012c0b38019020a0f0c1ed839307ee17142a58120820b059c39982450efd03fe4f4876281df27d415f40e58262012a06ac4cd06e9012e06a83db01ca1c7c0ad804b0ee5039606a839307b60f0c19a83f50b8617144fa8a1b09f60bbc2468a0d0b6a0c6c1b7825308bd035600c87eb00320f7c38d815b00961dba055c24701c901de234807705a5))) (q (q (ReplayFast.packedGroup 6 0x1fba00ec0070da9006e00386d10d9208fc361400b800e002a00cc007025e002a00bc00701a5003e00380d30da1001e0038167001e056c003400f800e059400e83df0d46006437e800f0e16080438d80af0dea020c15f86030dd604741d38842801f001c02783d70032007400d893100b21c6c196848d001e02341f380bf04fa00dc1dc807b00d6288414d80630dc602cc00b84691252103c493400f803a0f7c00d86f5001e034407d401d80361c7a003c02500460f1400f801d000e009c150832d091a013413f879e804f009401183c5003a009c1c9804d0f59009e011802507be001c00f804f00660f1400e83f70b8617142e485cf13ea152c29f852d009603cc02b87ab0f5a0274196879f09860d8c03187a70e7a0a6c03b4025803a006c3d88023078a007400d89ed0b9e14b400f8007016e253401780630e81008e00e86fd003a006c4f98708803f009c012801d003e00a401580c1004500a600d805307360e4c3db80290f91007e013801d003e0f7c01589110047008c3ab402b878a007402686bc803f0f1400d86c50676007a013c01d004a006c013805307360e4c26186ff152a1c12013c01b003a1c2437e825d00ce1a7a012c02507be0074013802b07321b0406b875c8057009c0168005005500b610d8024805700740c887aa804f007401283df0e060f0434f833b07f2170c4fa801d00361bf412e80b8804b006c00e86c5067600ac38487c50732007e05a876080330e4c00c401d8072007c00e802513e6006638d801907320e6c0428718804b0e4c00e401f803a00e400d88b900a60e4c1cd873300521c8200ec025005a007c00e83df009e001c021802701aa090402280bf0062145c084804907660d34244818704090126068834b0522130c4ec404593e61c6a013c0270e15010e1ef83f70b9e14b405e80950e1500b600f802500361c4c38f80df04d9007e00f83df00860074003801f07be00b415080c90e3500b600e8007003e018c016804f065a1b8c1fd80bb091a172419e85e5008a1c5200fc01f004b0f140de8556803f006c00e871f0036001c05382a10e65007602483df00860124012801d003e0804008801909862a5402d401f8e16091c00f401d80920f7c021804900a2009400e80a500aa0a042e7852d017901561d183df06760fec2e185c713ea286c2a3848d141a130c18d84c705360dc438a808b031e1b8a00ec049004a0074375805512621c6a02ac62306a22634051847d08f6132c26480790bd2130c25988f480a30f7c20582390d450126024832d0355012600d80550d59010e1e281d307ed0096012804304ba0b1c033840a80870014062887a804b006c0158049008600bc02885570a9616140124051803602443894043814a017c021404980361c7c36980930ee500b602480bc804f130405e402580360392003c025004e001c05e85850a96155c00d858313ea0282003c007004a00e437a4027800e009400d80510f2a1e6c37d83c50aae00b41ee854b0f1e171408b823509ce079c3cc4007804e001c00d8053004e0094030807d00d2180403686090c16158c29680bd065a1c6c1fd839b010b00a438a406d87be1804304860b0ac614b4036407d804e006c1c9808501d2003c0684061804e098c1ef802500c2124c2ab852b06fd01b611a80bd0e31018603086a280bf006c18f839300ab015438f40278036014c012807d00da021c02f85830b0a286c2a585570e660fb451583dd05da0bc41a5801b00a60cb4248831b0532009c1c140878036009401c871e80db009400d831f00d901f600d802500fa155c2a585850b8a017c04787e680fb00ac00d80250e5e1c7c12d83dd010d01b6061871e8087006c36d86ad00862a72034c55701de1522028c02500360c7c37d402b80360f141e0872e803702ac012801b005608940ad81670a0e146c054807c805700ac01cc0690aad00ae0558051009e02a401c806d01860f740154051809e004c283851b0152014438d401b809e004c00d40ab8026013a00dc3ef150a1774538851b00361a7202ac2470195010e2a58054808302c451e8477142e137426a80ab112a0fbc1eb80410a0a03c402140518dea1c7c37e8393009e28c450b80390e16131c38c810b04be01442a2822c80fb1c7c0278a3107de02c451e83d700f9031607a80f90e3102ce37586fd02ea1b8a007c32d0186009418f8393001e0fec2e189f50dea180438f400f81860cb4012831f07260f6c027871f0dea124437582010c0203ec0f0870b0c0e0e8c49180590a5202cc18d8153029e0a6c1dc810f001e01aa061c167004a029e03683aa810b059c012831f014e012408c400f801e021200ec247003902d60af80b481830f7c06b401d87be097400e40bb8dd61bf408686e2817316d438440b7878a05841cb40ab8a3602c451e847503b9029e12d825d0df50296498801081470cb424680b681431804081407b814e0cf403d80ea813b0984246837e812b0984157402387be0974011409387ba244200fc01f0d41024612c80c0811f0f7411a408d81760bcc0528090810b0cf4262405b87e20332018c0bf0a2e04540888031001e16ea025c3c5028d00ae11a872a804b00ac0128784805700ac012804b015207d428d80390dfa1eb43cf8a170f56042c26380850555012e02587a8805700943d882bf0c12158c01586fc80ab) (ReplayFast.packedGroup 5 0x60058001049a0842000c0050056002c261801d00360004007800d003e001e4f98006803f004c010804b005e0a2c1b1818f152216842728035044d00360058013006e00a400c800c803700141ea81ff029e054c1db83608003004c1108901003608441268199119e22cc0008039068a23ba000c1a308e20a2c47d88f311b6112c2e6800101b9006e00d8012803b01ec24e820d1179006e1a1801a800f091c02840058016004c0448005000e24c443d828310ea01e4108824d048e21da00cc01701ea009a00bc00b003a00c41ad89f3006500260248157009a00ec004801f00ee00fc04b80228013130c1ea834b02de00241b0835d008e006400b80c706620d0c46388ed11220e1c092803d101d00660638a95068a0cc400c8080805b009c016404d80560014003800b00260cc443c83450016004c00b804910ee13b412784f709e6000c0d1887d10fe111c212887514fe07540df820d0bae200c43981ef093e01c40c9404b952e004a024c04d00c6090402940258016004a00ac24b0049002600a8008808b002c00e4041802e004a014c48d0051006603a801880730cac00c402782ae014c4f9803b00a1007e029805f0092009a00ec03b0025006600c812f00b1006609780190072006400e801f0077146c00b403982c6007201bc0370496092402940378072091c0224007800e00ec016401f93e6007a015c00b06b500960b1813880370cc44774013802607d4012835b006d004e036804f005601ac00d825906b6012c512851b00d2004c020404b804a00de4f9806a805f031c056884b006e00bc025400d80e60032024c20100c5003e0078048805f00bc034809f005500be04d8097005d0136121824700cd00ee07b8054806f026404d8036806b121401d400f801601ac0078027006a018c019835b012e014c07a805d028900d600589310022002c035800f004e016c019835b012e014c07a81450a9215344fa85390ad217940378035091a0cc450684ab095224cc26584c908d611ec03f400f8016146c007402380ae008c0308201009900de0978036801b21dc404800d0975001e003826480f7001c0c44079800e192a03bc00702e501b600386c880d7001c3684069800e1b5a033c0070f45018e00387cc80c3001c3be405f800e1fa202dc0070ce1016600387d880af001c3af4055800e1f0a029c0070f5d014600387ca809f001c35c404d800e1d92025c0070eed01260038770808b001c39f4043800e1ce201cc0070e9500de00386f08067001c38e4031800e1cd2017c0070e4d00b600387068057001c3554029800e1d42013c0070fd9009600386e08047001c3c0401f800e)) (q (ReplayFast.packedGroup 1 0xb2000c0450016004c020802b000a0194008800f0002000c00388b6800708f412684ed04de22ec00185850b0e005c00c836d0a96151c15380150085) (ReplayFast.packedGroup 0 0x25e009400080170012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15791 : (runProg 6 (evenMask 217) (s15791,get4 s15791 0) p15791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h56 h64 h79 h80 h94 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s15791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6724 u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1193,Z2475,Z3881⟩,⟨⟨(R Z189 u76 76),(R Z7200 u80 80),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2759 u62 62),Z4604⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z7483 u80 80),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z1954,(R u126 Z3195 126),(R (R Z5118 u78 78) u90 90)⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z7690 u108 108),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,Z2235,Z3613,(R Z5502 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6838 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1360,(R u113 Z2521 113),(R Z4142 u78 78)⟩,⟨⟨Z269,(R Z7400 u80 80),Z269,Z269⟩,(R Z1813 u103 103),(R u56 Z2841 56),(R Z4756 u78 78)⟩,⟨⟨(R u12 Z572 12),(R Z7530 u64 64),(R u12 Z572 12),(R u12 Z572 12)⟩,(R u39 Z2003 39),Z3317,(R Z5156 u78 78)⟩,⟨⟨Z988,(R Z7740 u64 64),Z988,Z988⟩,(R u45 Z2298 45),Z3645,(R Z5589 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6868 u64 64) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u12 Z1416 12),(R u113 Z2558 113),(R Z4254 u86 86)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1830,(R u126 (R u124 Z2983 124) 126),(R Z4831 u90 90)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z7571 u24 24) u108 108),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R (R Z2079 u103 103) u120 120),Z3399,(R Z5351 u90 90)⟩,⟨⟨Z1021,(R Z7775 u64 64),Z1021,Z1021⟩,(R u45 Z2330 45),Z3756,(R Z5632 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7030 u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1566 29),(R u113 Z2614 113),Z4492⟩,⟨⟨Z386,(R (R Z7452 u64 64) u80 80),Z386,Z386⟩,Z1857,(R u124 Z3032 124),Z4897⟩,⟨⟨Z793,(R (R Z7651 u24 24) u64 64),Z793,Z793⟩,(R Z2185 u108 108),Z3503,(R (R Z5442 u86 86) u90 90)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7826 u64 64) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3823,(R Z5724 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6782 u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1249 u86 86) u96 96) u120 120),(R u49 Z2499 49),Z3885⟩,⟨⟨(R Z193 u76 76),Z7210,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1736,Z2787,Z4670⟩,⟨⟨Z512,Z7493,Z512,Z512⟩,Z1969,(R Z3232 u64 64),(R (R Z5126 u78 78) u90 90)⟩,⟨⟨Z941,(R Z7711 u64 64),Z941,Z941⟩,(R Z2240 u108 108),Z3617,(R Z5520 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6842,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1380,(R u49 Z2526 49),(R (R Z4148 u78 78) u96 96)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z7409 u80 80),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1818,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4762 u78 78)⟩,⟨⟨(R u12 Z578 12),Z7535,(R u12 Z578 12),(R u12 Z578 12)⟩,(R u39 Z2034 39),Z3335,(R Z5164 u78 78)⟩,⟨⟨Z993,(R Z7747 u64 64),Z993,Z993⟩,(R u45 Z2303 45),Z3675,(R (R Z5599 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6934 u24 24) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u12 Z1427 12),(R u49 Z2578 49),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨Z354,(R (R Z7437 u80 80) u108 108),Z354,Z354⟩,Z1834,Z3011,Z4844⟩,⟨⟨(R Z695 u30 30),(R Z7590 u108 108),(R Z695 u30 30),(R Z695 u30 30)⟩,(R u45 Z2084 45),Z3451,(R Z5364 u96 96)⟩,⟨⟨Z1025,(R (R Z7781 u64 64) u108 108),Z1025,Z1025⟩,(R u45 Z2336 45),Z3761,(R Z5642 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7117 u24 24) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1629 u30 30) u64 64),(R u56 Z2647 56),(R Z4527 u96 96)⟩,⟨⟨Z398,(R Z7459 u80 80),Z398,Z398⟩,(R Z1868 u108 108),(R u124 Z3080 124),(R (R Z5090 u78 78) u86 86)⟩,⟨⟨Z797,(R (R Z7660 u24 24) u108 108),Z797,Z797⟩,Z2197,Z3531,(R (R Z5454 u86 86) u96 96)⟩,⟨(R (R Z1117 u24 24) u30 30),(R u109 (R u79 Z2412 79) 109),Z3842,(R Z5738 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6786 u80 80) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1253 u86 86) u96 96) u120 120),(R u113 Z2509 113),(R Z3980 u78 78)⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R Z7299 u80 80),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,Z1756,(R u56 (R u39 Z2797 39) 56),Z4676⟩,⟨⟨(R u79 Z551 79),Z7514,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1976,Z3237,(R Z5133 u78 78)⟩,⟨⟨Z958,(R Z7729 u64 64),Z958,Z958⟩,Z2247,Z3632,(R Z5533 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6850,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1396,(R u49 Z2532 49),(R Z4164 u78 78)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z7416 u80 80) u108 108),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,Z1822,(R (R Z2942 u89 89) u125 125),Z4790⟩,⟨⟨(R u12 Z582 12),Z7542,(R u12 Z582 12),(R u12 Z582 12)⟩,(R u56 (R u39 Z2040 39) 56),Z3352,(R Z5178 u78 78)⟩,⟨⟨Z1003,(R Z7751 u108 108),Z1003,Z1003⟩,(R u109 Z2313 109),Z3716,(R (R Z5607 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6944 u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1474 29),(R u49 Z2590 49),Z4396⟩,⟨⟨Z368,(R Z7441 u80 80),Z368,Z368⟩,Z1838,(R Z3022 u60 60),(R Z4854 u96 96)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R Z7634 u24 24),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,Z2136,Z3488,Z5411⟩,⟨⟨Z1030,(R Z7797 u108 108),Z1030,Z1030⟩,(R u126 (R u109 Z2358 109) 126),Z3765,Z5675⟩⟩,⟨⟨⟨(R u12 Z146 12),Z7165,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1659,(R u124 Z2674 124),(R Z4533 u96 96)⟩,⟨⟨(R u65 Z447 65),(R Z7466 u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u109 Z1905 109),(R u124 Z3089 124),(R (R Z5097 u78 78) u86 86)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7671 u24 24) u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2209,Z3539,(R (R Z5459 u86 86) u96 96)⟩,⟨Z1167,Z2435,Z3855,Z5797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6805 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1321,(R u113 Z2516 113),Z4046⟩,⟨⟨Z262,(R Z7352 u64 64),Z262,Z262⟩,Z1765,(R (R Z2834 u103 103) u120 120),Z4707⟩,⟨⟨(R Z562 u76 76),Z7522,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u39 Z1996 39),(R (R Z3263 u95 95) u125 125),(R (R Z5141 u78 78) u96 96)⟩,⟨⟨Z967,Z7735,Z967,Z967⟩,(R u12 Z2255 12),Z3639,Z5571⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6863 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1410 u89 89),(R u113 Z2554 113),(R Z4172 u78 78)⟩,⟨⟨(R u79 Z328 79),(R (R Z7426 u24 24) u80 80),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1826,(R Z2971 u62 62),(R Z4808 u86 86)⟩,⟨⟨(R u12 Z586 12),(R Z7547 u108 108),(R u12 Z586 12),(R u12 Z586 12)⟩,(R u56 Z2049 56),Z3382,(R Z5322 u86 86)⟩,⟨⟨Z1017,Z7761,Z1017,Z1017⟩,(R u109 Z2319 109),Z3726,(R Z5618 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6981 u24 24) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1554 29),(R u113 Z2604 113),(R Z4472 u96 96)⟩,⟨⟨(R Z379 u24 24),(R (R Z7446 u80 80) u108 108),(R Z379 u24 24),(R Z379 u24 24)⟩,Z1848,(R u124 Z3028 124),Z4875⟩,⟨⟨(R u12 Z789 12),(R Z7644 u24 24),(R u12 Z789 12),(R u12 Z789 12)⟩,Z2180,Z3496,(R (R Z5433 u86 86) u90 90)⟩,⟨⟨Z1034,(R Z7816 u64 64),Z1034,Z1034⟩,Z2382,Z3794,(R Z5712 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z7194 u80 80),Z164,Z164⟩,(R u49 (R u1 Z1679 1) 49),Z2734,(R Z4550 u96 96)⟩,⟨⟨(R u12 Z475 12),(R (R (R Z7473 u64 64) u80 80) u108 108),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1937,(R u124 (R Z3102 u108 108) 124),(R Z5110 u78 78)⟩,⟨⟨Z901,(R Z7682 u24 24),Z901,Z901⟩,Z2229,Z3574,(R Z5480 u86 86)⟩,⟨(R Z1173 u24 24),(R Z2459 u64 64),Z3866,Z5856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6749 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1195 u85 85) u95 95),(R (R Z2484 u80 80) u108 108),Z3882⟩,⟨⟨Z190,(R (R Z7201 u64 64) u80 80),Z190,Z190⟩,Z1723,(R u126 Z2768 126),Z4618⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z7484 u80 80),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1962,(R u126 (R u94 Z3202 94) 126),(R (R Z5120 u78 78) u90 90)⟩,⟨⟨(R Z932 u86 86),(R Z7696 u64 64),(R Z932 u86 86),(R Z932 u86 86)⟩,(R Z2236 u108 108),Z3614,(R Z5509 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6839,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1368,Z2522,(R (R Z4145 u78 78) u96 96)⟩,⟨⟨Z270,(R Z7402 u80 80),Z270,Z270⟩,(R Z1814 u103 103),(R u56 Z2843 56),(R (R Z4757 u78 78) u96 96)⟩,⟨⟨(R u12 Z573 12),Z7531,(R u12 Z573 12),(R u12 Z573 12)⟩,Z2030,Z3318,(R Z5158 u78 78)⟩,⟨⟨Z989,(R Z7741 u108 108),Z989,Z989⟩,(R u45 Z2299 45),Z3649,(R Z5593 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6876,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u12 Z1419 12),Z2575,Z4274⟩,⟨⟨(R u79 Z343 79),(R Z7434 u80 80),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1831,(R u126 (R u124 Z2984 124) 126),(R Z4833 u90 90)⟩,⟨⟨Z682,(R (R Z7577 u24 24) u64 64),Z682,Z682⟩,(R (R Z2080 u103 103) u120 120),Z3405,Z5353⟩,⟨⟨Z1022,(R Z7776 u108 108),Z1022,Z1022⟩,(R u45 Z2331 45),Z3758,(R Z5633 u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7080 u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1568 29),(R u113 Z2615 113),(R Z4516 u96 96)⟩,⟨⟨Z389,(R (R Z7454 u80 80) u108 108),Z389,Z389⟩,Z1860,(R u124 Z3033 124),(R (R Z5077 u78 78) u96 96)⟩,⟨⟨(R u12 Z794 12),(R (R Z7653 u24 24) u108 108),(R u12 Z794 12),(R u12 Z794 12)⟩,(R Z2186 u108 108),Z3505,(R Z5448 u86 86)⟩,⟨⟨Z1101,Z7835,Z1101,Z1101⟩,(R u45 Z2394 45),Z3826,(R Z5732 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6783 u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1250 u86 86) u120 120),(R u49 Z2505 49),Z3886⟩,⟨⟨Z194,(R (R Z7237 u24 24) u64 64),Z194,Z194⟩,Z1749,(R u56 (R u39 Z2790 39) 56),Z4672⟩,⟨⟨(R u12 Z522 12),(R Z7504 u24 24),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1972,(R Z3233 u64 64),(R (R Z5127 u78 78) u96 96)⟩,⟨⟨Z953,(R (R Z7717 u64 64) u108 108),Z953,Z953⟩,Z2243,Z3618,(R Z5521 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6847 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1381,(R u49 Z2529 49),(R Z4151 u78 78)⟩,⟨⟨(R Z296 u86 86),(R (R Z7411 u24 24) u80 80),(R Z296 u86 86),(R Z296 u86 86)⟩,Z1819,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z4763 u78 78)⟩,⟨⟨(R u12 Z579 12),(R Z7538 u64 64),(R u12 Z579 12),(R u12 Z579 12)⟩,(R u39 Z2037 39),Z3337,(R Z5172 u78 78)⟩,⟨⟨Z997,(R Z7748 u108 108),Z997,Z997⟩,(R u45 Z2305 45),Z3679,(R (R Z5601 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6935 u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u12 Z1430 12),(R u49 Z2579 49),(R Z4350 u86 86)⟩,⟨⟨Z357,(R Z7438 u80 80),Z357,Z357⟩,Z1835,Z3016,Z4848⟩,⟨⟨(R Z696 u30 30),(R Z7598 u108 108),(R Z696 u30 30),(R Z696 u30 30)⟩,(R u109 Z2110 109),Z3452,(R Z5368 u96 96)⟩,⟨⟨Z1026,(R Z7786 u64 64),Z1026,Z1026⟩,(R u45 Z2338 45),Z3762,(R Z5646 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7127 u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z2652 u60 60),(R Z4528 u96 96)⟩,⟨⟨(R Z401 u80 80),(R (R Z7460 u64 64) u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1870 u108 108),(R u124 Z3083 124),(R (R (R Z5091 u78 78) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7667 u24 24) u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2198,Z3534,(R (R Z5455 u86 86) u96 96)⟩,⟨(R (R Z1119 u24 24) u30 30),(R u109 Z2420 109),Z3847,(R Z5742 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6791 u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1255 29),(R u113 Z2511 113),(R Z4006 u96 96)⟩,⟨⟨Z247,(R Z7305 u80 80),Z247,Z247⟩,Z1761,(R u39 Z2807 39),Z4690⟩,⟨⟨(R u79 Z555 79),(R Z7515 u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u39 Z1983 39),Z3254,(R Z5137 u78 78)⟩,⟨⟨Z959,(R Z7731 u64 64),Z959,Z959⟩,(R u12 Z2249 12),Z3633,(R Z5537 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6853,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1407 u89 89) u95 95),(R u113 Z2549 113),(R Z4167 u78 78)⟩,⟨⟨Z300,(R Z7419 u80 80),Z300,Z300⟩,Z1823,(R (R Z2967 u60 60) u62 62),Z4798⟩,⟨⟨(R u12 Z583 12),Z7543,(R u12 Z583 12),(R u12 Z583 12)⟩,(R u56 Z2042 56),Z3357,(R Z5182 u78 78)⟩,⟨⟨Z1004,(R Z7752 u108 108),Z1004,Z1004⟩,(R u109 Z2314 109),Z3721,(R Z5608 u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6945 u64 64) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1475 29),(R u49 Z2591 49),Z4418⟩,⟨⟨(R Z374 u24 24),(R Z7442 u80 80),(R Z374 u24 24),(R Z374 u24 24)⟩,Z1843,(R Z3023 u60 60),(R Z4858 u96 96)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R Z7636 u24 24) u108 108),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,Z2150,Z3489,(R Z5426 u86 86)⟩,⟨⟨Z1031,(R (R Z7802 u64 64) u108 108),Z1031,Z1031⟩,(R u109 Z2360 109),Z3767,Z5701⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z7189 u80 80),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u49 (R u1 Z1669 1) 49),(R Z2677 u120 120),(R Z4534 u96 96)⟩,⟨⟨Z459,(R (R Z7470 u80 80) u108 108),Z459,Z459⟩,(R u109 Z1906 109),(R u124 Z3091 124),(R (R Z5102 u78 78) u90 90)⟩,⟨⟨Z883,(R (R (R Z7672 u24 24) u64 64) u108 108),Z883,Z883⟩,Z2210,Z3540,(R (R Z5463 u86 86) u96 96)⟩,⟨(R Z1170 u24 24),Z2453,Z3856,Z5806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6819 u24 24),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1322,(R u113 Z2517 113),Z4048⟩,⟨⟨Z263,(R (R Z7382 u64 64) u108 108),Z263,Z263⟩,(R u39 Z1770 39),(R (R Z2836 u103 103) u120 120),Z4708⟩,⟨⟨(R u12 Z567 12),Z7523,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u39 Z1998 39),(R u126 (R u124 Z3291 124) 126),(R (R Z5142 u78 78) u96 96)⟩,⟨⟨Z983,Z7737,Z983,Z983⟩,(R u12 Z2260 12),Z3641,Z5576⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6865 u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1412 u89 89) u95 95),(R u113 Z2555 113),(R Z4186 u78 78)⟩,⟨⟨Z329,(R (R (R Z7427 u24 24) u80 80) u108 108),Z329,Z329⟩,Z1827,(R (R Z2972 u60 60) u62 62),(R Z4812 u86 86)⟩,⟨⟨(R u12 Z588 12),(R (R Z7551 u64 64) u108 108),(R u12 Z588 12),(R u12 Z588 12)⟩,(R u56 Z2050 56),Z3385,(R Z5326 u86 86)⟩,⟨⟨Z1018,(R Z7762 u64 64),Z1018,Z1018⟩,(R u109 Z2322 109),Z3733,(R Z5619 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6991 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1555 29),(R u113 Z2605 113),Z4479⟩,⟨⟨Z380,(R Z7449 u80 80),Z380,Z380⟩,Z1851,(R u124 Z3029 124),Z4888⟩,⟨⟨(R u12 Z790 12),(R (R Z7645 u24 24) u108 108),(R u12 Z790 12),(R u12 Z790 12)⟩,Z2182,Z3498,(R (R Z5434 u86 86) u90 90)⟩,⟨⟨Z1035,(R Z7819 u108 108),Z1035,Z1035⟩,(R u45 Z2383 45),Z3799,(R Z5718 u96 96)⟩⟩,⟨⟨⟨Z180,(R (R Z7195 u80 80) u108 108),Z180,Z180⟩,(R u113 (R u65 Z1695 65) 113),(R u56 Z2738 56),(R Z4551 u96 96)⟩,⟨⟨Z478,(R Z7475 u80 80),Z478,Z478⟩,Z1943,(R u45 (R u29 Z3121 29) 45),(R Z5114 u78 78)⟩,⟨⟨Z906,(R (R Z7684 u24 24) u64 64),Z906,Z906⟩,Z2230,Z3575,(R Z5489 u86 86)⟩,⟨Z1180,(R Z2460 u64 64),Z3868,(R Z6333 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6778 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1200 u85 85) u95 95),(R u49 Z2492 49),Z3883⟩,⟨⟨(R Z191 u76 76),Z7207,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1733,(R u126 Z2777 126),Z4652⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z7486 u80 80),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1963,(R u126 (R Z3205 u125 125) 126),(R (R Z5121 u78 78) u90 90)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z7698 u108 108),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R Z2238 u108 108),Z3615,(R (R Z5510 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6840,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1369,(R u49 Z2524 49),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z277,(R Z7403 u80 80),Z277,Z277⟩,Z1815,(R u56 Z2846 56),(R Z4759 u78 78)⟩,⟨⟨(R u12 Z574 12),(R Z7532 u108 108),(R u12 Z574 12),(R u12 Z574 12)⟩,(R u39 Z2032 39),Z3325,(R Z5159 u78 78)⟩,⟨⟨Z991,Z7742,Z991,Z991⟩,(R u45 Z2300 45),Z3651,(R Z5597 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6882 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1424,(R u49 Z2576 49),(R (R Z4318 u86 86) u90 90)⟩,⟨⟨(R Z349 u103 103),(R Z7435 u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1832,(R u126 Z2989 126),(R Z4837 u90 90)⟩,⟨⟨(R Z692 u30 30),(R Z7587 u64 64),(R Z692 u30 30),(R Z692 u30 30)⟩,(R (R Z2081 u103 103) u120 120),Z3432,Z5358⟩,⟨⟨Z1023,(R Z7779 u108 108),Z1023,Z1023⟩,(R u45 Z2333 45),Z3759,(R Z5637 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7087,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1627 u24 24) u30 30),(R u113 Z2617 113),(R Z4519 u96 96)⟩,⟨⟨Z391,(R Z7455 u80 80),Z391,Z391⟩,Z1863,(R u124 Z3034 124),(R Z5078 u78 78)⟩,⟨⟨(R u12 Z795 12),(R Z7654 u24 24),(R u12 Z795 12),(R u12 Z795 12)⟩,(R Z2188 u108 108),Z3506,(R Z5449 u86 86)⟩,⟨⟨Z1114,Z7844,Z1114,Z1114⟩,(R u45 (R u39 Z2396 39) 45),Z3829,(R Z5733 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6784 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1251 u86 86) u96 96) u120 120),(R u113 Z2506 113),Z3970⟩,⟨⟨(R u1 Z195 1),(R Z7274 u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1750,(R u56 (R u39 Z2795 39) 56),Z4674⟩,⟨⟨Z528,(R (R Z7505 u24 24) u108 108),Z528,Z528⟩,Z1973,(R Z3234 u64 64),(R Z5129 u78 78)⟩,⟨⟨Z954,Z7725,Z954,Z954⟩,Z2244,Z3619,Z5527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6848,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1383,(R u49 Z2530 49),(R Z4155 u78 78)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z7412 u80 80),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1820,(R u49 Z2895 49),(R Z4767 u78 78)⟩,⟨⟨(R u12 Z580 12),(R Z7539 u108 108),(R u12 Z580 12),(R u12 Z580 12)⟩,(R u56 (R u39 Z2038 39) 56),Z3339,(R Z5173 u78 78)⟩,⟨⟨Z998,(R Z7749 u108 108),Z998,Z998⟩,(R u45 Z2307 45),Z3680,(R (R Z5602 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6938 u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u124 Z1448 124),(R u49 Z2588 49),(R Z4352 u86 86)⟩,⟨⟨Z360,(R Z7439 u80 80),Z360,Z360⟩,Z1836,Z3018,(R Z4850 u96 96)⟩,⟨⟨(R u79 Z768 79),Z7625,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u109 Z2115 109),Z3455,Z5373⟩,⟨⟨Z1027,Z7789,Z1027,Z1027⟩,(R u109 Z2356 109),Z3763,(R Z5658 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7130 u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1631 u24 24) u64 64),(R u124 Z2668 124),(R Z4531 u96 96)⟩,⟨⟨Z429,(R (R Z7461 u80 80) u108 108),Z429,Z429⟩,Z1871,(R u124 Z3085 124),(R (R Z5095 u78 78) u86 86)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7669 u24 24) u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2199,Z3536,(R (R Z5457 u86 86) u96 96)⟩,⟨(R (R Z1121 u24 24) u30 30),(R u109 (R u79 Z2421 79) 109),Z3852,(R Z5746 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6792 u64 64) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1315,(R u113 Z2513 113),(R Z4008 u96 96)⟩,⟨⟨Z255,Z7312,Z255,Z255⟩,Z1762,Z2828,Z4692⟩,⟨⟨(R u79 Z556 79),Z7519,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u39 Z1984 39),(R (R Z3260 u95 95) u125 125),(R (R Z5138 u78 78) u96 96)⟩,⟨⟨Z960,Z7733,Z960,Z960⟩,(R u12 Z2251 12),Z3635,(R Z5541 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6855 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1408 u89 89) u95 95),(R u113 Z2551 113),(R Z4170 u78 78)⟩,⟨⟨(R u39 Z310 39),(R Z7421 u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1824,(R (R Z2969 u60 60) u62 62),(R (R Z4802 u86 86) u96 96)⟩,⟨⟨(R u12 Z584 12),Z7544,(R u12 Z584 12),(R u12 Z584 12)⟩,(R u56 Z2044 56),Z3359,(R Z5186 u78 78)⟩,⟨⟨Z1005,(R (R Z7753 u64 64) u108 108),Z1005,Z1005⟩,(R u109 Z2315 109),Z3722,(R Z5610 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6951,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1476 29),(R u113 Z2602 113),(R Z4435 u90 90)⟩,⟨⟨(R Z377 u24 24),(R (R Z7443 u64 64) u80 80),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1845,(R Z3024 u60 60),Z4863⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R Z7642 u24 24) u64 64),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,Z2151,Z3493,(R (R Z5431 u86 86) u90 90)⟩,⟨⟨Z1032,Z7810,Z1032,Z1032⟩,(R u126 (R u109 Z2361 109) 126),Z3773,(R Z5708 u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z7190 u24 24) u80 80),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2708 113),(R Z4535 u96 96)⟩,⟨⟨(R u12 Z471 12),(R (R Z7471 u80 80) u108 108),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1924,(R u124 Z3093 124),(R (R Z5104 u78 78) u96 96)⟩,⟨⟨Z894,(R Z7680 u24 24),Z894,Z894⟩,Z2212,Z3564,(R Z5475 u86 86)⟩,⟨(R Z1171 u24 24),(R Z2456 u64 64),Z3857,Z5810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6829,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1328 u30 30),(R u113 Z2518 113),(R Z4136 u78 78)⟩,⟨⟨Z264,Z7390,Z264,Z264⟩,Z1789,(R (R Z2837 u103 103) u120 120),(R Z4752 u78 78)⟩,⟨⟨(R u12 Z568 12),(R Z7524 u108 108),(R u12 Z568 12),(R u12 Z568 12)⟩,(R u39 Z1999 39),(R u126 Z3293 126),(R (R Z5143 u78 78) u96 96)⟩,⟨⟨Z985,Z7738,Z985,Z985⟩,(R Z2263 u60 60),Z3642,Z5580⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6866 u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1413,(R u113 Z2556 113),(R Z4187 u78 78)⟩,⟨⟨(R u79 Z331 79),(R (R Z7430 u24 24) u80 80),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1828,(R u124 Z2975 124),(R (R Z4827 u90 90) u96 96)⟩,⟨⟨(R u12 Z590 12),Z7559,(R u12 Z590 12),(R u12 Z590 12)⟩,Z2069,Z3393,(R (R Z5341 u90 90) u96 96)⟩,⟨⟨Z1019,(R Z7769 u108 108),Z1019,Z1019⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3735,(R Z5620 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6996,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1557 29),(R u113 Z2612 113),Z4487⟩,⟨⟨Z382,(R Z7450 u80 80),Z382,Z382⟩,Z1854,(R u124 Z3030 124),Z4889⟩,⟨⟨Z791,(R Z7646 u24 24),Z791,Z791⟩,(R Z2183 u108 108),Z3500,(R (R Z5436 u86 86) u90 90)⟩,⟨⟨Z1036,(R (R Z7822 u64 64) u108 108),Z1036,Z1036⟩,(R u45 (R u39 Z2384 39) 45),Z3800,(R Z5719 u96 96)⟩⟩,⟨⟨⟨Z183,(R Z7196 u80 80),Z183,Z183⟩,(R u113 (R u65 Z1701 65) 113),(R u56 Z2747 56),(R Z4552 u96 96)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z7477 u80 80),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z1948,(R u45 (R u29 Z3124 29) 45),(R (R (R Z5116 u78 78) u90 90) u96 96)⟩,⟨⟨Z907,Z7688,Z907,Z907⟩,Z2232,Z3589,(R Z5494 u86 86)⟩,⟨Z1181,(R Z2461 u64 64),Z3875,(R Z6341 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6781 u24 24) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1233,(R u49 Z2496 49),Z3884⟩,⟨⟨(R Z192 u76 76),(R Z7208 u108 108),(R Z192 u76 76),(R Z192 u76 76)⟩,Z1735,(R (R Z2783 u86 86) u120 120),Z4656⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z7488 u64 64) u80 80),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,Z1964,Z3211,(R (R Z5122 u78 78) u90 90)⟩,⟨⟨Z936,(R Z7704 u64 64),Z936,Z936⟩,(R Z2239 u108 108),Z3616,(R Z5516 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6841 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1375,(R u49 Z2525 49),(R (R Z4147 u78 78) u96 96)⟩,⟨⟨Z286,(R (R Z7404 u80 80) u108 108),Z286,Z286⟩,(R Z1817 u103 103),(R u56 Z2852 56),(R Z4761 u78 78)⟩,⟨⟨(R u12 Z575 12),Z7533,(R u12 Z575 12),(R u12 Z575 12)⟩,(R u56 (R u39 Z2033 39) 56),Z3328,(R Z5160 u78 78)⟩,⟨⟨Z992,Z7743,Z992,Z992⟩,(R u45 Z2301 45),Z3656,(R (R Z5598 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6902 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u12 Z1425 12),(R u49 Z2577 49),(R Z4322 u86 86)⟩,⟨⟨Z353,(R Z7436 u80 80),Z353,Z353⟩,Z1833,Z2999,Z4843⟩,⟨⟨(R Z694 u30 30),Z7588,(R Z694 u30 30),(R Z694 u30 30)⟩,(R Z2082 u120 120),Z3434,(R Z5363 u96 96)⟩,⟨⟨Z1024,(R Z7780 u108 108),Z1024,Z1024⟩,(R u45 Z2334 45),Z3760,(R Z5638 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7111 u24 24) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2628,(R Z4520 u96 96)⟩,⟨⟨Z395,(R Z7458 u80 80),Z395,Z395⟩,(R Z1865 u108 108),(R u124 Z3035 124),(R Z5083 u78 78)⟩,⟨⟨(R u12 Z796 12),(R (R Z7659 u24 24) u64 64),(R u12 Z796 12),(R u12 Z796 12)⟩,Z2189,Z3528,(R Z5453 u86 86)⟩,⟨⟨(R (R Z1116 u24 24) u30 30),(R Z7847 u64 64),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R u109 Z2411 109),Z3830,(R Z5737 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6785 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1252 u96 96) u120 120),(R u113 Z2507 113),(R Z3978 u78 78)⟩,⟨⟨(R u65 Z221 65),Z7285,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1755,(R u56 Z2796 56),Z4675⟩,⟨⟨(R u79 Z550 79),Z7512,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1975,(R Z3235 u64 64),(R Z5132 u78 78)⟩,⟨⟨Z957,(R Z7726 u64 64),Z957,Z957⟩,(R u12 Z2246 12),Z3620,Z5531⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6849 u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1394,(R u49 Z2531 49),(R Z4163 u78 78)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z7413 u80 80),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1821,(R u113 Z2927 113),Z4789⟩,⟨⟨(R u12 Z581 12),Z7540,(R u12 Z581 12),(R u12 Z581 12)⟩,(R u39 Z2039 39),Z3351,(R Z5177 u78 78)⟩,⟨⟨Z999,(R Z7750 u108 108),Z999,Z999⟩,(R u45 Z2312 45),Z3684,(R (R Z5603 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6939 u80 80) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1460 u76 76) u90 90) u96 96),(R u49 Z2589 49),(R Z4378 u96 96)⟩,⟨⟨Z366,(R Z7440 u80 80),Z366,Z366⟩,Z1837,(R Z3020 u60 60),(R Z4853 u96 96)⟩,⟨⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R Z7633 u24 24),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,Z2133,Z3456,Z5375⟩,⟨⟨Z1028,(R Z7795 u64 64),Z1028,Z1028⟩,(R u109 Z2357 109),Z3764,Z5674⟩⟩,⟨⟨⟨Z141,(R Z7152 u108 108),Z141,Z141⟩,(R (R (R Z1632 u24 24) u30 30) u64 64),(R u124 Z2669 124),(R Z4532 u96 96)⟩,⟨⟨(R u65 Z434 65),(R Z7464 u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u45 (R u39 Z1873 39) 45),(R u124 Z3087 124),(R (R Z5096 u78 78) u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7670 u24 24) u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2203,Z3538,(R (R Z5458 u86 86) u96 96)⟩,⟨Z1148,(R u109 (R u79 Z2424 79) 109),Z3854,Z5782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6798,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1316,(R u113 Z2514 113),Z4030⟩,⟨⟨Z261,(R (R Z7336 u24 24) u108 108),Z261,Z261⟩,Z1763,Z2831,Z4706⟩,⟨⟨(R u79 Z557 79),(R Z7521 u64 64),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u39 Z1987 39),(R (R Z3261 u95 95) u125 125),(R (R Z5139 u78 78) u96 96)⟩,⟨⟨Z962,(R Z7734 u108 108),Z962,Z962⟩,Z2253,Z3637,Z5558⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6856 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1409 u89 89) u95 95),(R u113 Z2552 113),(R Z4171 u78 78)⟩,⟨⟨(R Z321 u15 15),(R (R Z7423 u24 24) u80 80),(R Z321 u15 15),(R Z321 u15 15)⟩,Z1825,(R Z2970 u60 60),(R Z4804 u86 86)⟩,⟨⟨(R u12 Z585 12),(R Z7545 u64 64),(R u12 Z585 12),(R u12 Z585 12)⟩,(R u56 Z2047 56),Z3375,(R Z5317 u86 86)⟩,⟨⟨Z1009,(R Z7758 u64 64),Z1009,Z1009⟩,(R u109 Z2318 109),Z3725,(R Z5616 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6954,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u29 Z1483 29) u30 30),(R u113 Z2603 113),(R Z4452 u90 90)⟩,⟨⟨(R Z378 u24 24),(R Z7444 u80 80),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1847,(R u124 Z3026 124),Z4871⟩,⟨⟨(R u12 Z788 12),(R Z7643 u24 24),(R u12 Z788 12),(R u12 Z788 12)⟩,Z2171,Z3495,(R (R (R Z5432 u86 86) u90 90) u96 96)⟩,⟨⟨Z1033,(R Z7811 u64 64),Z1033,Z1033⟩,(R u126 (R u109 Z2363 109) 126),Z3793,(R Z5710 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z7191 u80 80),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2719 113),(R Z4536 u96 96)⟩,⟨⟨(R u12 Z472 12),(R (R Z7472 u80 80) u108 108),(R u12 Z472 12),(R u12 Z472 12)⟩,Z1936,(R u124 Z3096 124),(R Z5106 u78 78)⟩,⟨⟨Z897,(R (R Z7681 u24 24) u64 64),Z897,Z897⟩,Z2215,Z3572,(R Z5476 u86 86)⟩,⟨(R Z1172 u24 24),(R Z2458 u64 64),Z3861,Z5846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6830,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1330 u30 30),(R u113 Z2520 113),(R (R Z4138 u78 78) u90 90)⟩,⟨⟨Z267,(R (R Z7399 u24 24) u80 80),Z267,Z267⟩,(R Z1812 u103 103),(R (R Z2838 u103 103) u120 120),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R u12 Z569 12),Z7526,(R u12 Z569 12),(R u12 Z569 12)⟩,(R u39 Z2001 39),(R u126 (R u124 Z3302 124) 126),(R (R Z5147 u78 78) u96 96)⟩,⟨⟨Z986,Z7739,Z986,Z986⟩,(R u45 Z2297 45),Z3644,(R (R Z5587 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6867 u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1414,(R u113 Z2557 113),(R Z4188 u78 78)⟩,⟨⟨(R u79 Z334 79),(R (R Z7432 u24 24) u80 80),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1829,(R u126 Z2978 126),(R Z4829 u90 90)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7560 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z2077 u103 103) u120 120),Z3395,(R Z5347 u90 90)⟩,⟨⟨Z1020,Z7770,Z1020,Z1020⟩,Z2329,Z3741,(R Z5624 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7029,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1564 29),(R u113 Z2613 113),Z4491⟩,⟨⟨Z385,(R Z7451 u80 80),Z385,Z385⟩,Z1856,(R u124 Z3031 124),Z4893⟩,⟨⟨Z792,(R Z7647 u24 24),Z792,Z792⟩,(R Z2184 u108 108),Z3501,(R (R Z5438 u86 86) u90 90)⟩,⟨⟨Z1039,(R Z7825 u108 108),Z1039,Z1039⟩,(R u45 Z2385 45),Z3813,(R Z5720 u96 96)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z7199 u80 80),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u113 (R u65 Z1704 65) 113),(R u56 Z2750 56),Z4586⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z7481 u80 80),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1951,(R u45 (R u29 Z3125 29) 45),(R (R Z5117 u78 78) u90 90)⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z7689,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,Z2233,Z3591,(R Z5498 u86 86)⟩,⟨Z1184,Z2469,Z3880,(R Z6343 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15791 ok15791)
