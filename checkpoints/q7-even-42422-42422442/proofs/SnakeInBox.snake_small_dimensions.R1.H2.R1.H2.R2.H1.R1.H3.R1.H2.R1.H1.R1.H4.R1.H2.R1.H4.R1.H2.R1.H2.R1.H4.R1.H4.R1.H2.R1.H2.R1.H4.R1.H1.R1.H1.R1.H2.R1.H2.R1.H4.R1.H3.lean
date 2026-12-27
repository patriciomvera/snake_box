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
private def s9860 : Store4 := (node (node (node (node (node (lf 1106053) (lf 7584194641) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 3522881) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1892553) (lf 112160789856286) (lf 1892553) (lf 1892553)) (node (lf 6510321741) (lf 14228095060) (lf 6510321741) (lf 6510321741))) (node (node (lf 900799099506311300) (lf 8523800663) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583834159) (lf 3359103) (lf 7583834159) (lf 7583834159)) (node (lf 13490495625) (lf 14227767340) (lf 13490495625) (lf 13490495625)) (node (lf 1826975) (lf 8265105215404137693238) (lf 1826975) (lf 1826975))) (node (node (lf 1187857) (lf 7047159865) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 13423108168) (lf 1515577) (lf 1515577)) (node (lf 53331750395921) (lf 524340) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676933) (lf 8560262128882793775160) (lf 15906676933) (lf 15906676933))) (node (node (lf 10551960982613777399822) (lf 3449251) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 116557896908816) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061571222) (lf 14362001472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68726792233005))) (node (node (node (lf 1335431) (lf 140753663541484) (lf 1335431) (lf 1335431)) (node (lf 3154436111) (lf 3391835) (lf 3154436111) (lf 3154436111)) (node (lf 48933703852101) (lf 10604216350) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510338135) (lf 139652339056726) (lf 6510338135) (lf 6510338135))) (node (node (lf 1171471) (lf 140204310192311) (lf 1171471) (lf 1171471)) (node (lf 4362444817) (lf 3539327) (lf 4362444817) (lf 4362444817)) (node (lf 1679563) (lf 1015852) (lf 1679563) (lf 1679563)) (node (lf 1585320401457348696) (lf 1153022668803866632) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5570224147) (lf 1711436586065756252) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542185) (lf 10939269164) (lf 35737953542185) (lf 35737953542185)) (node (lf 16309199059) (lf 16107044916) (lf 16309199059) (lf 16309199059)) (node (lf 1958119) (lf 9076843020541638803512) (lf 1958119) (lf 1958119))) (node (node (lf 1843359) (lf 3326231) (lf 1843359) (lf 1843359)) (node (lf 8523341855) (lf 9664692240) (lf 8523341855) (lf 8523341855)) (node (lf 6510288969) (lf 17046683712) (lf 6510288969) (lf 6510288969)) (lf 1957999))) (node (node (node (lf 13221568645) (lf 7986896979) (lf 13221568645) (lf 13221568645)) (node (lf 130853629116558) (lf 3514795) (lf 130853629116558) (lf 130853629116558)) (node (lf 48933166948361) (lf 117659019165736) (lf 48933166948361) (lf 48933166948361)) (node (lf 6376054815) (lf 16107143280) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731956871) (lf 7986913369) (lf 9731956871) (lf 9731956871)) (node (lf 3691421747) (lf 1080953530431176720) (lf 3691421747) (lf 3691421747)) (node (lf 13758972100) (lf 109962840309806) (lf 13758972100) (lf 13758972100)) (node (lf 140752589668568) (lf 972852292208951304) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 118208171532435) (lf 14093884496544365527102) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515702) (lf 92368640737296) (lf 1515702) (lf 1515702)) (node (lf 1744981) (lf 112162400469046) (lf 1744981) (lf 1744981)) (node (lf 7584161865) (lf 972885277557784644) (lf 7584161865) (lf 7584161865))) (node (node (lf 417827) (lf 3490079) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 79169132527632) (lf 112713432342661) (lf 112713432342661)) (node (lf 778333) (lf 13422788680) (lf 778333) (lf 778333)) (lf 132507192058031))) (node (node (node (lf 1237127) (lf 68727329169461) (lf 1237127) (lf 1237127)) (node (lf 7583686701) (lf 3375485) (lf 7583686701) (lf 7583686701)) (node (lf 57729796874249) (lf 12214255660) (lf 57729796874249) (lf 57729796874249)) (node (lf 1827031) (lf 92363272060968) (lf 1827031) (lf 1827031))) (node (node (lf 11745222795) (lf 7986683961) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 11678277678) (lf 65424767508503) (lf 65424767508503)) (node (lf 1958031) (lf 131953073193006) (lf 1958031) (lf 1958031)) (node (lf 1892515) (lf 1153056754604359702) (lf 1892515) (lf 1892515))) (node (node (lf 963870386419851410) (lf 141304358904033) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592303) (lf 100065222246416) (lf 4362592303) (lf 4362592303)) (node (lf 65426915254295) (lf 12214829110) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040960235) (lf 9003056061838852423768) (lf 16040960235) (lf 16040960235))) (node (node (lf 100617059377319) (lf 3350935) (lf 100617059377319) (lf 100617059377319)) (node (lf 954875284611965060) (lf 10603626526) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1827019) (lf 131955086458956) (lf 1827019) (lf 1827019)) (lf 17114718383)))) (node (node (node (node (lf 1138821) (lf 141303419363561) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 3547567) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1892567) (lf 117658348077086) (lf 1892567) (lf 1892567)) (node (lf 8389402717) (lf 123159664394326) (lf 8389402717) (lf 8389402717))) (node (node (lf 900812294115631238) (lf 8523800631) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583686673) (lf 3383707) (lf 7583686673) (lf 7583686673)) (node (lf 15638012041) (lf 14362001452) (lf 15638012041) (lf 15638012041)) (node (lf 17114587295) (lf 9371954895824997842998) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731956873) (lf 1693418338057388088) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 15033720928) (lf 35737953558581) (lf 35737953558581)) (node (lf 53331750363153) (lf 13690830900) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676901) (lf 9002983986652628320312) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671546511) (lf 3547567) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 117657408552976) (lf 8523341879) (lf 8523341879)) (node (lf 1777753) (lf 15033172032) (lf 1777753) (lf 1777753)) (lf 132507057873101))) (node (node (node (lf 1204363) (lf 140753663541480) (lf 1204363) (lf 1204363)) (node (lf 7449468943) (lf 3375457) (lf 7449468943) (lf 7449468943)) (node (lf 57729796874309) (lf 139648580960286) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523620447) (lf 131956428636256) (lf 8523620447) (lf 8523620447))) (node (node (lf 25840603766799) (lf 1144050111280234678) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583834157) (lf 10939924496) (lf 7583834157) (lf 7583834157)) (node (lf 13758980235) (lf 17046683692) (lf 13758980235) (lf 13758980235)) (node (lf 1585320401457348688) (lf 882780299124572168) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1237015) (lf 1711436586065690716) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 131952334995500) (lf 4362543157) (lf 4362543157)) (node (lf 14295916691) (lf 1015860) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 1153049060304551992) (lf 2023655) (lf 2023655))) (node (node (lf 15100797073) (lf 3359007) (lf 15100797073) (lf 15100797073)) (node (lf 175926223028280) (lf 139647641436176) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709622493385) (lf 112163608428616) (lf 123709622493385) (lf 123709622493385)) (lf 16175194347))) (node (node (node (lf 1122439) (lf 2007157) (lf 1122439) (lf 1122439)) (node (lf 3154485289) (lf 3539297) (lf 3154485289) (lf 3154485289)) (node (lf 57729259970569) (lf 11275305000) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523603999) (lf 139654083887216) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938927759) (lf 7986913337) (lf 96217938927759) (lf 96217938927759)) (node (lf 92487031301390908245950482) (lf 10940039198) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15839371466) (lf 112161863598126) (lf 15839371466) (lf 15839371466)) (node (lf 1892581) (lf 1044909887320621064) (lf 1892581) (lf 1892581))) (node (node (lf 118208171532423) (lf 140754603131102) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515688) (lf 9664036880) (lf 1515688) (lf 1515688)) (node (lf 134704470319301) (lf 117659958689846) (lf 134704470319301) (lf 134704470319301)) (node (lf 132506789159081) (lf 1044942872669454404) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1351843) (lf 3195187) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 783705504295010320) (lf 125908377247941) (lf 125908377247941)) (node (lf 761939) (lf 139651399532616) (lf 761939) (lf 761939)) (lf 17114734831))) (node (node (node (lf 1368199) (lf 134706416615636) (lf 1368199) (lf 1368199)) (node (lf 4362461225) (lf 3391869) (lf 4362461225) (lf 4362461225)) (node (lf 57730333745161) (lf 524332) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114587351) (lf 783718698434543656) (lf 17114587351) (lf 17114587351))) (node (node (lf 11745222791) (lf 7852597337) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 1335348) (lf 135801968320663) (lf 135801968320663)) (node (lf 130856783528078) (lf 11677958190) (lf 130856783528078) (lf 130856783528078)) (node (lf 1089999768121016482) (lf 1071947978161913894) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 963870386419851398) (lf 17249059040) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592287) (lf 9664200720) (lf 4362592287) (lf 4362592287)) (node (lf 103367511432038939215151126) (lf 13422362688) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 130857723322570) (lf 9076843038133824847960) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 8486322021408760414342) (lf 3375425) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878649892996) (lf 100066161770526) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1728715) (lf 13691224140) (lf 1728715) (lf 1728715)) (lf 1974385)))) (node (node (node (node (lf 1335429) (lf 141303419347177) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 3342675) (lf 3154485291) (lf 3154485291)) (node (lf 126458200129670) (lf 123155906297886) (lf 126458200129670) (lf 126458200129670)) (node (lf 8389369941) (lf 131955757547606) (lf 8389369941) (lf 8389369941))) (node (node (lf 900812294115631236) (lf 7986667575) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362444841) (lf 3408255) (lf 4362444841) (lf 4362444841)) (node (lf 1044953874296242312) (lf 15033172012) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1843297) (lf 9371954913417183887446) (lf 1843297) (lf 1843297))) (node (node (lf 9731948680) (lf 1024123) (lf 9731948680) (lf 9731948680)) (node (lf 3825655861) (lf 1335420) (lf 3825655861) (lf 3825655861)) (node (lf 102158438002440724053245970) (lf 14362001460) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547845) (lf 9076770962947600744504) (lf 16443547845) (lf 16443547845))) (node (node (lf 122056462221454) (lf 3383707) (lf 122056462221454) (lf 122056462221454)) (node (lf 4228243487) (lf 123154966773776) (lf 4228243487) (lf 4228243487)) (node (lf 6510288983) (lf 16107044928) (lf 6510288983) (lf 6510288983)) (lf 132507057823949))) (node (node (node (lf 1335443) (lf 140753663525096) (lf 1335443) (lf 1335443)) (node (lf 11745411214) (lf 3408225) (lf 11745411214) (lf 11745411214)) (node (lf 44535120437257) (lf 11274715176) (lf 44535120437257) (lf 44535120437257)) (node (lf 6510338079) (lf 15033401440) (lf 6510338079) (lf 6510338079))) (node (node (lf 25840603750407) (lf 1144050110474928310) (lf 25840603750407) (lf 25840603750407)) (node (lf 7583670289) (lf 89619861700624) (lf 7583670289) (lf 7583670289)) (node (lf 1679437) (lf 11677368366) (lf 1679437) (lf 1679437)) (node (lf 15101321433) (lf 7969876220142187741192) (lf 15101321433) (lf 15101321433))) (node (node (lf 47832447049751) (lf 2089087) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639465) (lf 131952334995520) (lf 3825639465) (lf 3825639465)) (node (lf 16309215443) (lf 17046683700) (lf 16309215443) (lf 16309215443)) (node (lf 1892519) (lf 9076897063737167347768) (lf 1892519) (lf 1892519))) (node (node (lf 1843345) (lf 3408159) (lf 1843345) (lf 1843345)) (node (lf 680003) (lf 756683905188560912) (lf 680003) (lf 680003)) (node (lf 119311374647496) (lf 123158724870216) (lf 119311374647496) (lf 119311374647496)) (lf 132507192090799))) (node (node (node (lf 10134610055) (lf 8389566549) (lf 10134610055) (lf 10134610055)) (node (lf 4362461229) (lf 3539321) (lf 4362461229) (lf 4362461229)) (node (lf 57730333810761) (lf 11677319212) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843423) (lf 17046683772) (lf 1843423) (lf 1843423))) (node (node (lf 10671497359) (lf 7986815065) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864371) (lf 11275624488) (lf 64325255864371) (lf 64325255864371)) (node (lf 1663119) (lf 117659421818926) (lf 1663119) (lf 1663119)) (node (lf 1876131) (lf 8560262102494514708488) (lf 1876131) (lf 1876131))) (node (node (lf 118209782210711) (lf 140754603065566) (lf 118209782210711) (lf 118209782210711)) (node (lf 11585104751532353863706) (lf 95667175669776) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 134154915848402) (lf 123157516910646) (lf 134154915848402) (lf 134154915848402)) (node (lf 1080992019110461640) (lf 8560262135479863541828) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1368227) (lf 3359035) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 10603560990) (lf 117111747289221) (lf 117111747289221)) (node (lf 104576584825608356753915930) (lf 117661435084876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140203907735727))) (node (node (node (lf 92918464454789) (lf 16443654372) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154452497) (lf 3416479) (lf 3154452497) (lf 3154452497)) (node (lf 14564270277) (lf 13422362668) (lf 14564270277) (lf 14564270277)) (node (lf 14967038111) (lf 95661806960684) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745353871) (lf 7852597305) (lf 11745353871) (lf 11745353871)) (node (lf 135252279746710) (lf 12215148598) (lf 135252279746710) (lf 135252279746710)) (node (lf 53331750395977) (lf 139649654702126) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709733) (lf 1153029269094957112) (lf 15906709733) (lf 15906709733))) (node (node (lf 253979) (lf 17248944352) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 109960827043856) (lf 8523358271) (lf 8523358271)) (node (lf 16577650899) (lf 13690830912) (lf 16577650899) (lf 16577650899)) (node (lf 1941613) (lf 9076897081329353392216) (lf 1941613) (lf 1941613))) (node (node (lf 8486322024707295297670) (lf 3408193) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276696404100) (lf 10603724830) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14899888330) (lf 139651667968076) (lf 14899888330) (lf 14899888330)) (lf 7584211053)))) (node (node (node (node (lf 1204359) (lf 132507124990184) (lf 1204359) (lf 1204359)) (node (lf 3154468879) (lf 3424599) (lf 3154468879) (lf 3154468879)) (node (lf 1646665) (lf 131951999451166) (lf 1646665) (lf 1646665)) (node (lf 8389369933) (lf 14362312790) (lf 8389369933) (lf 8389369933))) (node (node (lf 13557153931) (lf 69826975031351) (lf 13557153931) (lf 13557153931)) (node (lf 3020234769) (lf 3506559) (lf 3020234769) (lf 3020234769)) (node (lf 1663051) (lf 16107044908) (lf 1663051) (lf 1663051)) (node (lf 12986944728738600517712) (lf 972878680487821339) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3422740499) (lf 1040507) (lf 3422740499) (lf 3422740499)) (node (lf 4362543159) (lf 17046986878) (lf 4362543159) (lf 4362543159)) (node (lf 14430150867) (lf 15033172020) (lf 14430150867) (lf 14430150867)) (node (lf 1908967) (lf 9003056044246666379320) (lf 1908967) (lf 1908967))) (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 8523341871) (lf 131951059927056) (lf 8523341871) (lf 8523341871)) (node (lf 6510288981) (lf 1015872) (lf 6510288981) (lf 6510288981)) (lf 131957302051044))) (node (node (node (lf 729663413244969092) (lf 7852679219) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15973343374) (lf 3490145) (lf 15973343374) (lf 15973343374)) (node (lf 57730333745221) (lf 11274813480) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523604055) (lf 139653010145376) (lf 8523604055) (lf 8523604055))) (node (node (lf 9731956875) (lf 7986913385) (lf 9731956875) (lf 9731956875)) (node (lf 7583834129) (lf 89619861864464) (lf 7583834129) (lf 7583834129)) (node (lf 129756131049668) (lf 11677466670) (lf 129756131049668) (lf 129756131049668)) (node (lf 17248821465) (lf 8560172030501967134728) (lf 17248821465) (lf 17248821465))) (node (node (lf 10256777044238822162438) (lf 14093884496544902398014) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362543145) (lf 86871082516496) (lf 4362543145) (lf 4362543145)) (node (lf 16309182611) (lf 12214337590) (lf 16309182611) (lf 16309182611)) (node (lf 1908841) (lf 1153056756886061112) (lf 1908841) (lf 1908841))) (node (node (lf 15033680016) (lf 3440927) (lf 15033680016) (lf 15033680016)) (node (lf 125907840344261) (lf 756683906530738192) (lf 125907840344261) (lf 125907840344261)) (node (lf 123159866671304) (lf 131954818023496) (lf 123159866671304) (lf 123159866671304)) (lf 16175194343))) (node (node (node (lf 1171591) (lf 8389566517) (lf 1171591) (lf 1171591)) (node (lf 3154485265) (lf 3219847) (lf 3154485265) (lf 3154485265)) (node (lf 48933703852041) (lf 426028) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114603743) (lf 1144001175226941470) (lf 17114603743) (lf 17114603743))) (node (node (lf 11745239183) (lf 7986815033) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796951) (lf 1335340) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826959) (lf 123156980039726) (lf 1826959) (lf 1826959)) (node (lf 1990887) (lf 1071934784022380558) (lf 1990887) (lf 1990887))) (node (node (lf 819742003734659206) (lf 140204243271902) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 9664102416) (lf 4362592311) (lf 4362592311)) (node (lf 1761367) (lf 131953610063926) (lf 1761367) (lf 1761367)) (node (lf 1049465172316979368) (lf 1044953867785797712) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 125355399856260) (lf 3522875) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026937276964864197) (lf 95668115193886) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1827027) (lf 123158993305676) (lf 1827027) (lf 1827027)) (lf 16175194287))) (node (node (node (lf 110512261177481) (lf 2023543) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362461201) (lf 3539325) (lf 4362461201) (lf 4362461201)) (node (lf 15638012101) (lf 13690830892) (lf 15638012101) (lf 15638012101)) (node (lf 2089183) (lf 918829989817319470) (lf 2089183) (lf 2089183))) (node (node (lf 6420178585566483398790) (lf 7852466233) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107986675685179542) (lf 1335360) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 62128917192781) (lf 12214255668) (lf 62128917192781) (lf 62128917192781)) (node (lf 15638241477) (lf 140749837041720) (lf 15638241477) (lf 15638241477))) (node (node (lf 10551960982613777399830) (lf 3416479) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 112159850332176) (lf 4228309039) (lf 4228309039)) (node (lf 16577650839) (lf 14227767360) (lf 16577650839) (lf 16577650839)) (node (lf 68727060930637) (lf 9076897090125446414440) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 828755251310133384) (lf 3506497) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1761481) (lf 109961766567966) (lf 1761481) (lf 1761481)) (node (lf 6510321749) (lf 123159530176596) (lf 6510321749) (lf 6510321749)) (lf 7584211025)))))
set_option maxRecDepth 524288 in
private def p9860 : Prog := (q (q (ReplayFast.packedGroup 6 0x41c0108043037202040da81d5039e0afc15b80bf058605a40068075043e023415e80c70522015e1478242801b00fc0028009020e0084021808d001200340338056817f00fc002800900da0082046c08d012a0ae203ac075017e0af40638095057202440fa8203079e0b1a12fc26704be0ab405582b084cf0abc16680ad0591097e05480af0595061615d8217058905fe1148276816f07d412b4071831605fc12f8184808f011c05b807104ce013a07dc17f0351016e0788130802700440098121020a016c0a380fa87a3060c0c583d0861b0c3c065830c87d3030405e41a78316069a0a9c15301a90f4612f824a839b073414d43b582b603aa1d6c28107990a0e06e82830825069e0a081aa82a7054c0d343a381ba03aa1cec13f03be06821cdc0dd03060e6a148c0c7074502760c5809d052109ce0c582728737100c039828d05260f9c1318233849208cc0754399831205940d441a183060fba01ac1a1006a08b2085c3ad02160ed21b9c23504c10bce0b48372836706cc082409d813a0a9a139c3fd035509ae0c58290843703740a2411382260f4203fc18302fe0e02039c18b07fd00fe039807e8007000c000803e80ff01d403f41c5831a09ac02f415d838a086a09bc15d026d026e0c182488127026c049409d84e606aa049c2f3013a024c1cc42f3873a0e6c05382f287cb0fa410a42ef831a036c132406187ca0182049c093012e0bba1e2c16706bd0e0e0c680db0789026e176809b05a90bc606382d885db027c05483148137025404d82ec813b027404982f0852f0c6c197809705b507361f5824a83870a5c1aa4077838601da0a6c38306c5015602a81cc81bf05340be40b181be02c211bc0dd046d023e1f182a1011d020603980750101104e06e8411819603aa141c27b05420a0a1d2c1f707810e8e06b80ea811f03a4047421d836608721d0c3a507420e8a1d2c223044a0e920c9c19301d2017a1f9c0e907e5103e0fb822c881b068c01e840b825207e409d425183d200a40484237846e0942204c1a302bf095c0af812a817b064c07483e3054202f20c8c19d00c900960c88024879f088c1e743a184420e821e1c19101d2063c02683c2880f039c1414405833208a41f0c1f304ad0aa60cf822c846f08dc15443c387c2017a05ec1bf017a017a11ac0dd0469023e14d808f07e508d614c829f017302e411b40e587ce092a05dc03b017500ae01580e504690e0e057838a852f0e0c026830484eb0f8c030423b81ae0fa211bc26301d508d60c8806083e3077c14b41eb83d607bc0dd41ed833204ea0e0c1ed03e206ea0a2c24704e903b609481c0816703b40a2407180e202ca0dfc193037d063e071818e843306541164185830a0862117c23b045e08dc11a83c2839b0684202401b803607320b0c0e907c60a840c981bf00be087c0258160849f022c14d41bf81d2093a0c7c18f037d02e60c983e30542017c05c824e880b00f40324403831606a20e0c1c1026100660cf803504ae0064095440184ba0fb2012c02500bd0ffe0d483fd82a6093a1fdc15b035509fe0f9827e87f30694037426584ca01820a3c129028d0fde009802087df0fbc12543f3832601821f2c3e501d504e609c804487bb06341e243cd81b603aa0bdc1e303ca06ea029c18307d2092a028c05100a6003a06ac0e301a905e60bd817902c10f16030826b84d606a21cbc18b031a0e5a1e0c07901210a8e12c81f504a90a760c181e6853703a40c98250852f061c125408f8052023a06ac18b01a909860c38260852b07dc01b813a8507063c141429181ba093a10cc21904910a3e1318294850708841274215830a0854124422787d609220dfc227049d0356111824e816302c406a40bd8096087c05e408d80f20232091c123050504de09a8136828f051c0df4289812a0b4a0bbc17702f604ea142c129025d07060e0811e8507004c00a412b83460192013c12b004d07360e68104802b071c082400b802a002a13cc22f07810986122826080c30174030405f80ba017a127c247049d079e12281e684930914124424b848a092a128c24704a109ce148828e82eb0a740ba40b3852e02ca0bac28902e905161428144816709cc059407780e601da13bc19f04ed00660e5801880fb006c03e420783ee081a05dc039001d016603a80bb00b109de0fc8256826f04dc0be40198032057c082427583160fca134c12902f90356151827501a906c60ca81b0848309e4134422d825204ea0dfc19902f9047e094813280f7071c08f81bf03ad016e090829a80b3006c03d400780b6001c02c40c98192033e067834083b307040ec422b845606dc116423d81aa0a0c13b423b848208f411d83c484830f3412083dc878308cc11883c08537004407e425f8536097c14681a884ff068c12a426f833608a4129426183c2092a0adc28f052209fa012c15b04c209ba011c0250002008a1f9c1ab04a2054e150828a80c7054c0be400b80c6015c005803e84d70fcc135408f83d2023a132c26b04ca0a2c0d543f580d20bf21f9c2a305150fc6094813087df0a1c0d543ed833e07e412a407d80ea073403e407b839a01ea143c3e705190986130828683cf085c12441d983b2079a1f5c2a105310fa6075828187ce09f2131c26305010f9e14e829a87cb09ec1f1c2a304d50f861538271852209c2150c2a30541) (q (ReplayFast.packedGroup 6 0x28c16d404f87220d9c0558328803300640278097071602842008336812f013c036808b8116025a043c06905e9013e1b1806d013a0d9200cc019071e0da41c980af00da0baa00cc09b00320e34036804e8033026c00c8087013b0b6c056831a810f0064045809a8033006403683628033026c00c806d06ed006603380dd015607c414c829f04c603ac060808700da0c1400c8354810f021c05e806d0609026e1b2838b00da025e17380a9064d022e05780ab05a5021e0358324809f0d9c05782e88033061c11a804e801300241ae8019010d015605482de803300640048379012e0d7200cc05500120d7400c808a812f02ac18f4055801201541be408785be02a418f405580120dec0f3835d007b03740c5839b0382007c13e82a107ce05e4135402184de065c12e400b80420a32004c08702420024005803d0016002402a8087012e026c054818106d20d3c07180d481370604175818b03560a4c131809b05b5025e02a82d30656069c14582a1012d026e05482f10745021e033800880a702ac1c9403d83f200f4204404b81520bd2004c08700a6012c18382fd001602740bf827701fe0bec10f82ff01ae031c0044053810e012c00582fd032e0bec06380d70612014c0f082f4810f012c18583090302021c17e818b013606aa043c13d01fe0bfa025c04b010e06040c681ab051a0f9c10d802d0156013c194404b8096002c0cb818d017204f405a812d03c2011c06d801700a502e60c081ab04360a4c13180b903a20a441ac40b985220c62059c0c1017a0c62047c0ab01720d5a025c18d009602cc1ca828d07ce0984195404b80160604093804b031a06ac047828a824f0604093813d025b03fc18e412781d206340d58273051a0a4c1f382630436073c1944121827a050407f82dc809704f407f804b06e1046e14c826081cf00dc1d240b3830202cc0d440c3806e07dc1e081bc8097060413081e107ce0f44025809c816b03fc1b840b381fe0bca04ec0ff02d20bfa024c2610625007600e8044805b0c9c1308390801703fc024802d00160dec1be836b02d20e6a005c049005a002c045c30106f601d41a1400b805a0ccc02480a100160de2016c12d005900460908010805b00b409e804901fe0cc404a831c810f04fc09e822480fb060c07d404b831a0a94136828d037e0a6c0c983f30352087c0f4804b0052056202fc2610635002e0d280650032002c13f404986ba00b409e804781fe0d6a016c20300fa00b4023811b0091013e0ef824a80930cec19e82f7031602740d5828d05260f9c13181ce808f0cbc016c1e7040601f40168049031a055c0d580470516030c1ca404986020c2c0c0819b05f100b603e820302ae0e5c1ae836905fa06640c0824701ce0514139805d035607ac0f4828b051a00a401680ff07c605dc0f6805f02c2049c0ba82110092058c0d2816f026e05440278241016501f6113807d031a0ccc19d81d1062901f6113808b02ae01f40f3804706f501f60c0807c808f036c0c681ab05160f8c02f829304c60a341f382ef005a01741228249079a021c11e820f016a011a03ec08b044e06341778153080a07cc014807c82a706ac1498263034a0974137829102a5089e10182f70116080c04a82f4811708a4113407d811601f2114c18d0435089e10182fc8113027c144407d876e022403e83ba844b03fc1b7421b86ba0d9c0e8831a803307cc07f80188407080c033806f05a9080e033820300de0a22104c095064d080e03382968133026418d419185da0b520afc0950655054e0508356826f062c0a940d584e60326111834e812f035418c406f85da0c6c04b832e8017069403782030016069412d81370191002e0c8800b034a080c12d819903e6057a101c1a504b9075e11783d8837b082c10481bd01fe040c0eb411b830606041cf410f8236043c1d5419b83160fec20941978336065a0fec2f105b507ae0c68264802f07ac00b80cb067d07ae00b834e8173037414580b90525079e0c1818106f5075604f80af067107460c181ab050e09820d9c2e306c202a4191419d805206d201fc215050e00fa0adc1fd0435026e0ad81c0803f09ec145829901d6007c11f809a80cb08a4032415982c605620cbc229016d05e6118824881fb036c1f24065833e03f2028c19d00a201920acc17903d903f6129825703e60972021c1830086079a001c3ed036a000c1f880ed01f903e60ac81be81ef065c12c81f304a9000607c80f7000206ca008c01107ed009611280e1009a00920e7c0db046503260cf83e0818b032418640c387c60a840614017818e03141a04015802e00520e0c0dd0736060c0758239047e089c13541a78302069a048c0330121001600281ea8177001405d41bb800a0702028c00500a105ee002817a837300140dd400f801e001615f8005014a0ada002c005056906d60f982a88037051c00d4149829209a20c2c0cb01f5041e0cc840e81f70ed40d440c3849e0fca004c1d1001102fe12c827e811b065c1514081818608ec12440758306015e06583ad03cd010e1438398801b0fcc128829a800b00140068067055500fe0b380fa80430f9c14e4005857e003400280c105560acc1e6827d07ce01b416182c503060614124401f830606a2006c2bf01520ada002c005007e0204160801f03a6097a004c05701d5001601f80050012) (ReplayFast.packedGroup 6 0x9a00fc1fb00b2007c02e4059801a1034035809680a70164030401980320194197404d86560da40298369016a0da402680950679013601e804d00190186030808b0139018e031815c805b04340164071823200b2001c0bf0005019e03b808280af015c028406580320322030c08b06c900860108125005901360ca804c80bf01440558032805b0d6c18e80a905ba01b401640178252005a02ec067004d0166036803280af0254024403f8086032c01f402f81ae00bc0da400b8456096c00583b8801300240e1405580120c12028c009064901260048336808f00241bf404380120d8a01fc009068d00f6004838e806700241c5403180120e32016c00906d9009e00482e4801b00240064025804a075c11783c704720f7a012c21304f208bc1ed823f0791008604380890042028c08683d480430464089401f8012053200bc19502f9002e1d0800980160d0404c80088017005c00580a7001202a4194400b8012010409781b30016050c023400b86ce060c00b818b0015005e00b8369002e0024054832a8013005c004801f06960d340538340803f009c01680250062008406e8127003d00860a88021004900c60c5807f00620374065803d01f6059c1c0403186ce0f14038835e805b010c1418366804f005c1ca836900ea019c1854009802e0bac174807303160b8c01f800905c100861b0814706bd007e0a383868013051c004401d8252066406f80d4802f00c400b801f034602b405b81f5004200940168033012204ac02c8345003a009a010c021002e026416b401f87f200940308017065a04b401083f90092063406c80250062067400f4049802e0d2a018c03100f2005c1a48021002e02bc16b4031802e0cb405080218682005e00b804903060694021821700a2015c040806700fa0c0c018802105f50146024829d0532010c00b8025048a0c6c1b08061034a014403382fc80a30174032805e802f01240c181a50086085c0d98017024e020406c819100420c6405482d8802f012414e80430366002414c83f9048a069418d840d028e03fc032805f078a05bc0688017074d0126024806706ce0334194404986520c241b380550052014417480250092067c046822c80bf0cbc02f834e80fb0bd403a831a80f30184012400b801606aa039c2d700860ba202fc0850161013e01b8106805b00940168341009e0d34033834b05f206740c181650705013e0168341014e0d2a016c12f00ce00b40218049804a0c240ce8054805b04bc141802c80630bdc04a82fc805b010c1ca4025804a0d040978120804b04ec0048031068a00b4012833e805b00b4024803106960d0c09d818d073a0d240fa8009068a045406d816507ba01f401483c1018900c609d80310012013a024c13b001201241a2804f80ea0e1a024c03101720cb2018c115006204ea016c02d06d204ec0048389069a0df40c0803181b6043a016c13b01d201cc004802d01660d0a016c031022a04ec0c68117009e033c016808f053100c608a813b001200c41a2834b07860cfc079811b062d00c602f813b001201241c3832301c6039c0184049822a017c09d818d078601240708079022206a2024c13b022a0024073813301e60a64052804881e703cc05e80c1021102ce1418374811f0f0c0798109011e02ca02fc05f067a057c1b4405f8276042c1ae812106ce0c6c07c805e8217042c1998095063d042e0858095062e042c04a80090265042e09d8009066a0cec085831480e70d740398120822f00241c28137022d04ee03382f900120c0c0218308826f0e741c3413386460a0c195412f80860d9a096c0ad05f1007e13a801e80ab063406d8054824f1044140829c819f060c0c680cf02b60682090c00906c1025e0fd8096822f00241ba408982c6022208ac1e70019000e12c8002822303cc14c410983160422087c18902ca0612085c0f904c1033e0c180ce8213037407d40f983c20a641e880f387c60a8407c819281c30a2c14682a107ce063c03c40d78296035a012c1650049023e06d818d035203ec04783e90515023e0c6808f035101360948294804b0384026802502e6071202fc05f06b9038e191837306a501e61a8831904c20d62028c0a906cd009e019802700a100c60528310805f04a4018802f00f2003a06bc19f04d101ce0c0807281ab040c0bd811e819f07fc10081cc819302ac18a40c7836e0872056c0ad068101ce0b28072814302841a4400583de04a40a4800502f603cc09740ad80ce0cb404f82d6814f060c01e4073844201ca04cc0a9062d0236094813303b20fc2043c0870113022408780a28113042408a8117075d021e08583b080f303d40984061833e00dc20540558196018200cc01904120d9200cc0a10131005600a813a801b02b400c8089001a0d7418f806d00a90036043831b00da0b6c046836906ce098414c83e30542029c18783f5001a06fc03c80c8810f031c1948187010e015c18b40cd81520ba2063c06d00d2033c03680c70152033406a827b08260b5a06ac3e3054206fc006822300f20b62063c06d018d033e05482ce819b029416840c7811a02d605482ea811302d414b8089032102e604a8316816b01b4056c36306ee02b417280a9064902b61b1838d030e019c1828057068d028e1e983d702220eca04dc30d019a033a04bc097065e075416a40978142))) (q (ReplayFast.packedGroup 4 0x84006840f025200e401d801d020a03c4077800f000e0052004c01f0011006601a820500f600da000c1c70396007c0db802f002e07dc080810300460084000813500c6034c0124001805e08b40bb8001018e055200bc01f012500260088008800f053c00340018002008200ac17b002d004e094802f0029002e0b6800b002600c4069809b004600b2009c00d001201ec009800b003200141054017837206ec0ed4007802e001a01ec0f7000d000e0018006806b06c4003403387ea001a018c16b000d00be0ca8006804f01a400340138026014a00cc1ad000d004e0068013004e0062009c00d01da0fc409c81c90025009e01a8006803307ec00c401f80da001a005c1af000d00261f8800c800f001c01980510156010a003c0430082009c003803d003e00bc0064007849a00c412d8007041608340f481dd007e0374075823704fa05c40724007800e010406e8027007e03ac13d83e300120fcc0148123008900260238054800f09340038041004e096c0618056800f010c006805700be0104013804f008e0024003800a808f0174020c0410086009c0548050803f00c400f803f0086011c07e8054806f0a14006402d805a0ea41df807100f60f2a016c3a9077a00b41df4035806e086200fc00d081a007c02980f703e6010c0248035013e) (q (ReplayFast.packedGroup 3 0x13414182d7000201ba002c01f000a000c0d9803d009a0b6c20382a704e200ac0194005865e0006006802f00020024103840f025207940f181010372001c02d80ba800703fc000c01f0002009c001804d000a0b3c17082db05d203a41f28215018207f405e8298800b009c002804b05f900160008003009a001413683e700160d9c10a835e801702a4194821506410016017800d07e600a4207806e8007007c0068003000300bc00f800d000a04a40a3801b002604c408f80f50022019c000400983a6000600b802f000200342078129007200ec00e800b00b60474080800f050a001c0bd4001800200bc00b80190012) (ReplayFast.packedGroup 0 0xf8061003e00f400181b3000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9860 : (runProg 5 (evenMask 217) (s9860,get4 s9860 0) p9860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h94 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u94 (R u93 (R u78 Z1529 78) 93) 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s9860 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u24 Z2856 24),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),Z3619,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z4928 u12 12) u76 76),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u45 Z2331 45),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z189 u76 76),(R u60 Z3005 60),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1210 24),Z3880,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u99 Z1848 99),(R (R (R Z4959 u12 12) u76 76) u86 86),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5693,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z353,(R u60 Z3072 60),Z353,Z353⟩,⟨Z1413,(R (R Z4082 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2045,(R (R (R (R Z4980 u12 12) u76 76) u90 90) u96 96),Z2045,Z2045⟩,⟨(R u113 Z2554 113),Z7712,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z748 u16 16),Z3333,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z4744 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2238,(R (R (R Z5006 u12 12) u76 76) u96 96),Z2238,Z2238⟩,Z2754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2890 u88 88) u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1154 24),Z3735,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1829,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1829,Z1829⟩,⟨(R u45 Z2383 45),(R (R Z5046 u12 12) u76 76),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z300,Z3044,Z300,Z300⟩,⟨(R u24 Z1215 24),Z3886,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R (R Z4964 u12 12) u76 76) u86 86) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6838 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3181 u30 30) u64 64),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1424,(R (R Z4326 u86 86) u96 96),Z1424,Z1424⟩,⟨(R u109 Z2115 109),(R (R (R Z4987 u12 12) u76 76) u90 90),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7721,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3430,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z4749 u12 12) u76 76) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u60 Z2259 60),(R (R (R Z5011 u12 12) u76 76) u96 96),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z2787⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2907 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1199 u88 88) u95 95),Z3763,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z1833,(R (R Z4946 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u45 Z2395 45),(R (R (R Z5052 u12 12) u76 76) u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z333 103),(R u60 Z3055 60),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1255 29),Z4034,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R Z4969 u12 12) u76 76),(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z6856 u104 104),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩⟩,⟨⟨Z551,(R Z3235 u64 64),Z551,Z551⟩,⟨(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),(R (R Z4735 u12 12) u76 76),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2136,(R (R Z4993 u12 12) u76 76),Z2136,Z2136⟩,⟨(R u60 Z2645 60),(R Z7741 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3465,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,(R (R Z4802 u86 86) u96 96),Z1751,Z1751⟩,⟨(R u45 Z2297 45),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2820⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z2965,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1205 24),Z3873,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1837,(R (R (R Z4954 u12 12) u76 76) u86 86),Z1837,Z1837⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5316 u86 86) u96 96),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),(R u60 Z3062 60),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,(R (R Z4066 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z4975 u12 12) u76 76),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u113 Z2514 113),(R Z7397 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3298,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z4739 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2199,(R (R (R Z5000 u12 12) u76 76) u126 126),Z2199,Z2199⟩,⟨(R u113 Z2708 113),Z7820,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z967,Z3613,Z967,Z967⟩,⟨(R Z1760 u97 97),(R (R (R Z4924 u12 12) u76 76) u90 90),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u109 Z2319 109),(R (R Z5025 u12 12) u76 76),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2871,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),Z3620,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z4931 u12 12) u76 76),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u45 Z2332 45),(R (R Z5042 u12 12) u76 76),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z192 u76 76),(R u60 Z3006 60),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1211 24),Z3881,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u99 Z1854 99),(R (R (R Z4960 u12 12) u76 76) u86 86),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u109 Z2424 109),Z5701,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u80 Z384 80),(R (R u60 Z3077 60) u64 64),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1414,(R (R Z4102 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2048,(R (R (R Z4982 u12 12) u76 76) u90 90),Z2048,Z2048⟩,⟨(R u113 Z2555 113),Z7715,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u80 Z755 80),Z3339,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R (R Z4745 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2242,(R (R (R Z5007 u12 12) u76 76) u96 96),Z2242,Z2242⟩,Z2763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2891 u88 88) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1158 24),Z3758,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1830,(R (R Z4936 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u45 Z2385 45),(R (R Z5047 u12 12) u76 76),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z308,(R Z3048 u124 124),Z308,Z308⟩,⟨(R u24 Z1216 24),(R (R Z3974 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z4965 u12 12) u76 76) u86 86),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6840 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z512,(R (R Z3182 u30 30) u64 64),Z512,Z512⟩,⟨(R u60 Z1426 60),(R Z4354 u86 86),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2116 109),(R (R (R (R Z4989 u12 12) u76 76) u90 90) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7722 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u80 Z812 80),Z3460,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z4750 u12 12) u76 76),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2279,(R (R Z5012 u12 12) u76 76),Z2279,Z2279⟩,(R u103 Z2816 103)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z2946,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1202 24),Z3764,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1834,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1834,Z1834⟩,⟨(R u45 Z2398 45),(R (R Z5053 u12 12) u76 76),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z334,(R u60 Z3056 60),Z334,Z334⟩,⟨Z1278,(R (R Z4054 u12 12) u76 76),Z1278,Z1278⟩,⟨(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R Z4970 u12 12) u76 76),(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R (R Z1974 u70 70) u104 104) u110 110)⟩,⟨(R u113 Z2506 113),(R Z6857 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z556,(R (R Z3260 u95 95) u125 125),Z556,Z556⟩,⟨(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124),(R (R (R Z4736 u12 12) u76 76) u86 86),(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2170,(R (R Z4996 u12 12) u76 76),Z2170,Z2170⟩,⟨Z2673,(R Z7742 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3555,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R Z4815 u96 96),Z1755,Z1755⟩,⟨(R u45 Z2298 45),(R (R Z5020 u12 12) u76 76),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u103 Z2821 103)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z2993 u124 124) u126 126),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1206 24),Z3874,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1838,(R (R (R (R Z4955 u12 12) u76 76) u86 86) u96 96),Z1838,Z1838⟩,⟨(R u109 Z2420 109),(R Z5329 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u103 Z345 103),(R u60 Z3066 60),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1406,(R (R (R Z4070 u12 12) u76 76) u90 90),Z1406,Z1406⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z4977 u12 12) u76 76) u126 126),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7608 u104 104),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z4740 u12 12) u76 76) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2212,(R (R (R Z5002 u12 12) u76 76) u96 96),Z2212,Z2212⟩,⟨(R (R Z2731 u85 85) u125 125),Z7821,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z986,Z3614,Z986,Z986⟩,⟨(R Z1761 u97 97),(R (R Z4925 u12 12) u76 76),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u109 Z2322 109),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z3706,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z4932 u12 12) u76 76),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u45 Z2335 45),(R (R Z5043 u12 12) u76 76),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z193 u76 76),(R u60 Z3009 60),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1212 24),Z3882,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1870 u104 104),(R (R (R Z4961 u12 12) u76 76) u86 86),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2435,Z5856,Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R u45 (R u29 Z3115 29) 45),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2107,(R (R (R Z4985 u12 12) u76 76) u90 90),Z2107,Z2107⟩,⟨(R u113 Z2556 113),Z7716,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z3341,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u29 Z1567 29),(R (R Z4746 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 Z2248 60),(R (R (R Z5008 u12 12) u76 76) u96 96),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z2772⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2892 u88 88) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z3759,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨Z1831,(R (R (R Z4939 u12 12) u76 76) u90 90),Z1831,Z1831⟩,⟨(R u45 Z2386 45),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z317,(R Z3050 u124 124),Z317,Z317⟩,⟨(R u24 Z1217 24),(R Z3990 u86 86),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z1924,(R (R (R Z4966 u12 12) u76 76) u90 90),Z1924,Z1924⟩,⟨(R u80 Z2468 80),Z6841,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z531,Z3211,Z531,Z531⟩,⟨(R u60 Z1428 60),(R Z4538 u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2121 109),(R (R (R Z4990 u12 12) u76 76) u90 90),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7730,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z3462,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4784 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5016 u12 12) u76 76),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z2817⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z2958 60),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),Z3864,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1835,(R (R (R Z4952 u12 12) u76 76) u86 86),Z1835,Z1835⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z335 103),(R u60 Z3060 60),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1311,(R (R Z4058 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z4973 u12 12) u76 76),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u113 Z2510 113),Z6863,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z557,(R (R Z3261 u95 95) u125 125),Z557,Z557⟩,⟨(R (R u29 Z1483 29) u30 30),(R (R Z4737 u12 12) u76 76),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z4997 u12 12) u76 76),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z2675 u124 124),Z7748,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3589,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R (R Z4922 u12 12) u76 76) u86 86),Z1756,Z1756⟩,⟨(R u45 Z2312 45),(R (R Z5023 u12 12) u76 76),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2822⟩⟩,⟨⟨⟨Z179,(R (R (R Z2994 u90 90) u124 124) u126 126),Z179,Z179⟩,⟨(R u24 Z1207 24),Z3875,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u99 Z1846 99),(R (R (R Z4956 u12 12) u76 76) u86 86),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u109 Z2421 109),(R (R Z5420 u86 86) u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z346 103),(R u60 Z3067 60),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z4074 u12 12) u76 76),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨Z2041,(R (R Z4978 u12 12) u76 76),Z2041,Z2041⟩,⟨(R u113 Z2549 113),(R Z7696 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z3316 u96 96) u124 124) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),(R (R Z4741 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u99 Z2229 99),(R (R (R Z5003 u12 12) u76 76) u96 96),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2734,Z7830,Z2734,Z2734⟩⟩,⟨⟨Z988,Z3615,Z988,Z988⟩,⟨(R Z1762 u97 97),(R (R (R Z4926 u12 12) u76 76) u96 96),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R Z5028 u12 12) u76 76),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,(R u24 Z2844 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2889 u88 88) u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1151 24),Z3719,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1818,(R (R Z4933 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u45 Z2337 45),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R (R Z244 u70 70) u77 77) u85 85),Z3018,(R (R (R Z244 u70 70) u77 77) u85 85),(R (R (R Z244 u70 70) u77 77) u85 85)⟩,⟨(R u24 Z1213 24),Z3885,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1871,(R (R (R Z4962 u12 12) u76 76) u86 86),Z1871,Z1871⟩,⟨(R Z2456 u64 64),Z6505,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R u45 (R u29 Z3121 29) 45),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1420 60),(R (R Z4118 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2110 109),(R (R (R Z4986 u12 12) u76 76) u90 90),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7720,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z3424,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u29 Z1568 29),(R (R Z4747 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u60 Z2254 60),(R (R (R (R Z5010 u12 12) u76 76) u96 96) u126 126),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u49 Z2902 49),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z3762,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨Z1832,(R (R (R Z4941 u12 12) u76 76) u96 96),Z1832,Z1832⟩,⟨(R u45 Z2394 45),(R (R Z5050 u12 12) u76 76),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u103 Z330 103),(R u60 Z3054 60),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1221 24),(R Z4006 u96 96),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z4968 u12 12) u76 76) u96 96),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u80 Z2480 80),Z6842,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R Z536 u12 12),(R Z3234 u64 64),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u60 Z1431 60),(R (R Z4734 u12 12) u76 76),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2128 109),(R (R (R Z4991 u12 12) u76 76) u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2628,(R Z7732 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),Z3463,(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨Z1750,(R Z4788 u96 96),Z1750,Z1750⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5017 u12 12) u76 76),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u103 Z2819 103)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R u60 Z2959 60),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1204 24),Z3868,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1836,(R (R (R (R Z4953 u12 12) u76 76) u86 86) u90 90),Z1836,Z1836⟩,⟨(R u109 Z2411 109),(R Z5267 u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u103 Z336 103),(R u60 Z3061 60),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1363,(R (R (R Z4062 u12 12) u76 76) u86 86),Z1363,Z1363⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z4974 u12 12) u76 76),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u113 Z2512 113),(R Z7148 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z3263 u95 95) u125 125),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1554 29),(R (R (R Z4738 u12 12) u76 76) u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2189,(R (R Z4998 u12 12) u76 76),Z2189,Z2189⟩,⟨(R Z2678 u124 124),(R Z7797 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z3596,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R Z1759 u97 97),(R (R Z4923 u12 12) u76 76),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u109 Z2318 109),(R (R Z5024 u12 12) u76 76),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u103 Z2823 103)⟩⟩,⟨⟨⟨Z186,Z2999,Z186,Z186⟩,⟨(R u24 Z1209 24),Z3879,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u99 Z1847 99),(R (R (R Z4957 u12 12) u76 76) u86 86),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5557 u126 126),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z347,(R u60 Z3068 60),Z347,Z347⟩,⟨(R Z1410 u89 89),(R (R (R Z4078 u12 12) u76 76) u96 96),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2044,(R (R (R Z4979 u12 12) u76 76) u90 90),Z2044,Z2044⟩,⟨(R u113 Z2551 113),(R (R Z7711 u64 64) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z747 u16 16),Z3331,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z4742 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u99 Z2235 99),(R (R (R Z5005 u12 12) u76 76) u96 96),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2748,Z7840,Z2748,Z2748⟩⟩,⟨⟨(R Z1036 u88 88),Z3618,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z4927 u12 12) u76 76),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u45 Z2330 45),(R (R Z5037 u12 12) u76 76),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u24 Z2850 24)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9860 ok9860)
