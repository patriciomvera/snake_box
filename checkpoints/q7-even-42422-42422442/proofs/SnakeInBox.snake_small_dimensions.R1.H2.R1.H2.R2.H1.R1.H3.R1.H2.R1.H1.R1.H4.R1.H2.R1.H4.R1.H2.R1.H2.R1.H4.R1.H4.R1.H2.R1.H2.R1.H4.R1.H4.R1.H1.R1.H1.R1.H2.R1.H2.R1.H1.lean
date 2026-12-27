import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s39262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 936830091722686484) (lf 57349)) (node (lf 10847144907794593103878) (lf 963877534855512118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 14362673238) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 747682759824424974) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205138888510980100) (lf 3547567) (lf 9076861023945032040484) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1135043456478969976) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 882796796832153638) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 3441023) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929043885775664726162) (lf 7379472334386467536924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 139650191573046) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1108013062084804712) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 94569275613228) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 9150395795362336374814) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 139654889193596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712106216) (lf 8707601870102859120652) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 1335435) (lf 3408159) (lf 7674584207470803320854) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 8264952087519248678956) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 747682760227078164) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3211601) (lf 1062946276330897456) (lf 13624254603)) (node (lf 61026049777679) (lf 117659019165712) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 117659421818926) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 882802294390292528) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013723795) (lf 112161125400592) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 9150395794262824747036) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974935) (lf 9150593972437638709312) (lf 974935) (lf 974935)) (node (lf 113038991888536552793096246) (lf 7231754255613330292744) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14832345229) (lf 1376419) (lf 14832345229) (lf 14832345229)) (node (lf 8389140541) (lf 9150548917749667250206) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 137997836550152) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 9002947933666353479692) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 1044917583901818902) (lf 10000343173)) (node (lf 1044931881915941000) (lf 1144024269602144328) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 663625) (lf 7896107278036934131756) (lf 663625) (lf 663625)) (node (lf 843815) (lf 1130537656821645332) (lf 843815) (lf 843815))) (node (node (lf 95118293049477) (lf 3195235) (lf 1062957271447273528) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 12080021520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122059750981774) (lf 109963242962996) (lf 122059750981774) (lf 122059750981774)) (node (lf 17114718383) (lf 138004279394360) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925125) (lf 783715955829489692) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730988573316399126) (lf 9371846795140289593372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120885321) (lf 9298276015816687157320) (lf 8120885321) (lf 8120885321)) (node (lf 140204310192311) (lf 8560081958509419560968) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843359) (lf 11544059948) (lf 1843359) (lf 1843359)) (node (lf 16980091037) (lf 11544100908) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 698136016963354636) (lf 17114587351) (lf 17114587351)) (node (lf 8523817057) (lf 7674593210272011567118) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 8560081973902582349860) (lf 2617368583)) (node (lf 59926672416805) (lf 14362632278) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 9371954890327439704108) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 747687708499165220) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603750407) (lf 3482023) (lf 9003056057440805912656) (lf 25840603750407)) (node (lf 106114751783081) (lf 14362001424) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709085556937) (lf 9150449851752004452406) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434676557187077582389300) (lf 1130538759554515012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159251) (lf 92369916772382) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 139648446742556) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007699) (lf 138552693194836) (lf 1007699) (lf 1007699)) (node (lf 8121147449) (lf 7674485122781442850828) (lf 8121147449) (lf 8121147449))) (node (node (lf 10773348923200854310916) (lf 1116988376039227438) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 12886278208) (lf 17114341567) (lf 17114341567)) (node (lf 843811) (lf 1130517865075179532) (lf 843811) (lf 843811)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 8560172037099036901396) (lf 155655)) (node (lf 96218610196615) (lf 13087719478) (lf 96218610196615) (lf 96218610196615)) (node (lf 55531042086981) (lf 1144037461929738336) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 137998239203342) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342520455) (lf 3260741) (lf 9002803832771928522790) (lf 11342520455)) (node (lf 8707655931444491223180) (lf 954848888546885648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 9298023799943902789678) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 1044926383417786406) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44533509398537) (lf 11275624464) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 94568469331996) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319253) (lf 7822338327135587500096) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 1099008061853302892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286299) (lf 98967322124340) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 7527136360068471586846) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1130480481410842632) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 792710503989641228) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1089541) (lf 3522847) (lf 9076536757075279380502) (lf 1089541)) (node (lf 97318121824393) (lf 1116999922857476160) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 7822239236948668891180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 85222083723284) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3178841) (lf 7674728336952530599984) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 900814488306286608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 9150593962542034059310) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 1044931880975925296) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 29139004465171) (lf 123156241842192) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098981675319459988) (lf 100066027552796) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164759) (lf 138551351017536) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 7231763262812585050120) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1302559) (lf 139649252352126) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 9371954882630858309662) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 936833943771676680) (lf 16980353181) (lf 16980353181)) (node (lf 2089087) (lf 6051207674188580175886) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 9076680872263355498518) (lf 11074117765)) (node (lf 3154468875) (lf 13691543628) (lf 3154468875) (lf 3154468875)) (node (lf 598025) (lf 7822338316140471222316) (lf 598025) (lf 598025)) (node (lf 16577847527) (lf 1130494776001740822) (lf 16577847527) (lf 16577847527))) (node (node (lf 918820095354028164) (lf 3228009) (lf 1062963868517138488) (lf 918820095354028164)) (node (lf 8781505959783715618958) (lf 12214255632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783528078) (lf 116560312827956) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577896691) (lf 138004682096696) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 864780749122306076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 7896161312436369653788) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967241) (lf 123158993305676) (lf 8120967241) (lf 8120967241)) (node (lf 9372063017957968232630) (lf 8560172030501967134728) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 123158188507292) (lf 1144008874291871788) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592303) (lf 864790095776448564) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 698140415009931276) (lf 17114587295) (lf 17114587295)) (node (lf 8389599297) (lf 9002803819577788989454) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 319495) (lf 3309881) (lf 9076590807967389319204) (lf 319495)) (node (lf 90671650296583557193433100) (lf 1117015863829921888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114362699776136) (lf 98967723868206) (lf 114362699776136) (lf 114362699776136)) (node (lf 136904835670185) (lf 882795697320525860) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961448981879698046982) (lf 3277175) (lf 9076861061328427384936) (lf 9961448981879698046982)) (node (lf 105564995961000) (lf 17046683664) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430150867) (lf 7896125297933001785398) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028083) (lf 1130533262801600592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429708439) (lf 819744752982736926) (lf 14429708439) (lf 14429708439)) (node (lf 1405189058262908980) (lf 7084324430306089467934) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810635) (lf 9150593984532266614870) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 666609714423037964) (lf 8121131113) (lf 8121131113))) (node (node (lf 125905692598437) (lf 900827139937992756) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 963880282695057480) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1130533258238197772) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 7674584206371291693076) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 9076680871163843870740) (lf 1204357)) (node (lf 127004935774343) (lf 1144014371850010678) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940561512800755716) (lf 1135043456814514296) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693605) (lf 1130531059349127182) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111941) (lf 3211591) (lf 7674728331454972461094) (lf 110512261111941)) (node (lf 1433647) (lf 10603446288) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 8265060175009817395246) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1071947981182058534) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035389090457605750792) (lf 95668450738192) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864341) (lf 7895990175650529263644) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 9371864829330008408128) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 1108015258960576620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286173) (lf 112161461657676) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 109961766567966) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 698140414741495816) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 882782497342423052) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 7231916392896497319958) (lf 4630585349)) (node (lf 128104984289445) (lf 918844288233209928) (lf 128104984289445) (lf 128104984289445)) (node (lf 179227241021446) (lf 7527136367765052981292) (lf 179227241021446) (lf 179227241021446)) (node (lf 7449944167) (lf 1130517865612050452) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 3359067) (lf 8560226095687728234544) (lf 42334217707533)) (node (lf 131403519221927) (lf 1116987273641295888) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 138550143057966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538450182190) (lf 1071953478740197424) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10182981059645553156114) (lf 1597456) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 31339772698647) (lf 105563585773596) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254360342678) (lf 112163608428616) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775440087) (lf 6124994647185017716744) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613777399822) (lf 819749701120606252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 9372062969021915398174) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 1062934733338279944) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443678942) (lf 738668407972724750) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 747687701855387684) (lf 13221798021)) (node (lf 11745452171) (lf 1008922875703066708) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 9150503889449974857772) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1130511268676403222) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707908) (lf 3178861) (lf 1099008059235991608) (lf 918828892453707908)) (node (lf 26941189365777) (lf 918844280247222288) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395921) (lf 9298167918430513791028) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 1044942876092203076) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327047) (lf 918841536836894748) (lf 30238650327047) (lf 30238650327047)) (node (lf 855784546461073558) (lf 117658213859356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549304248956272712) (lf 138552156323916) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2039929) (lf 9076680864566774104072) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 900827139535339566) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 12080971828) (lf 4228309023) (lf 4228309023)) (node (lf 794705) (lf 792710503452598284) (lf 794705) (lf 794705)) (node (lf 3187075) (lf 1062927584633225230) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 1062939679261130788) (lf 10134610055)) (node (lf 97318390292645) (lf 1144037461594194016) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 7822239238048180518958) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150634525732254580904) (lf 1062939682415673380) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 3557187603) (lf 9150296715071022415900) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 116560447045686) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 1130537660848177232) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488019) (lf 954852741804097566) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 7084333437505344225310) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 139652339056726) (lf 1827019) (lf 1827019)) (node (lf 8121032761) (lf 675616913677795340) (lf 8121032761) (lf 8121032761))) (node (node (lf 125906229502117) (lf 12080930868) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 954875282463555660) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1107970729880502284) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 9076536755975767752724) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 6125057705276382412822) (lf 1204359)) (node (lf 6715398561535624495238) (lf 918839888039215168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840344261) (lf 8264925065921484406828) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 1098963530759962638) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3342663) (lf 9076897053841562697766) (lf 1006739467)) (node (lf 61026184060943) (lf 105564391079952) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 8265096203806836424750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 96760781733915) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 82814444134824463330082835) (lf 105564055535632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573477) (lf 9297942725255005323292) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 9371900858127027437632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511223) (lf 1130538762775740532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020038606860) (lf 116561320149076) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1130494775062216712) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527069) (lf 7674728317161321299980) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 9002803823975835500566) (lf 2483200005)) (node (lf 1044931881915957412) (lf 1008916278633300040) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436416069) (lf 9298023798844391161900) (lf 5436416069) (lf 5436416069)) (node (lf 909415) (lf 1130533258775068692) (lf 909415) (lf 909415))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 9076861030542101807152) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 11677319184) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040730767) (lf 8265006135112823734324) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 107762541953080) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408787) (lf 734173611149213724) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 7527172387765978988572) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167561) (lf 123158724870216) (lf 5839167561) (lf 5839167561)) (node (lf 140204310421687) (lf 7674584199774221926408) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14966579343) (lf 918828892922937388) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 900814494748966956) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1098963530357309448) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 8781388847497343172622) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 8707610890496253411364) (lf 1543577607)) (node (lf 1417261) (lf 1135023667417153620) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 8265105209906579554348) (lf 5436416009) (lf 5436416009)) (node (lf 1621361843598311496) (lf 1062934734277804054) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 17043571204103) (lf 3162479) (lf 9002947964452679057476) (lf 17043571204103)) (node (lf 1369129474381430800) (lf 13422362640) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396644407632368042000) (lf 139650057355316) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329415221) (lf 1071964473856475204) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256777044238822162438) (lf 10940022812) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220062870) (lf 9298167905236374257692) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007709) (lf 9150548947436481200212) (lf 1007709) (lf 1007709)) (node (lf 991351) (lf 8707908112678497615880) (lf 991351) (lf 991351))) (node (node (lf 29140078338053) (lf 1008901984982138926) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341855) (lf 918839888374759488) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 137998104985612) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 9076734911060837531662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3408193) (lf 8707800041680603316260) (lf 1122313)) (node (lf 130304007577765) (lf 16912769148) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 9150404811357684154414) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 792724804284579878) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 3539325) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 1008898685977493532) (lf 12148170899) (lf 12148170899)) (node (lf 5704933397) (lf 9298167919530025418806) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028021) (lf 1071984265065775208) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659209) (lf 10940039198) (lf 10134659209) (lf 10134659209)) (node (lf 1564861) (lf 95668115193886) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 9372063005305799114848) (lf 2056403) (lf 2056403)) (node (lf 136905708437736) (lf 6493992581253686394892) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8412526037914533249156) (lf 900827140072210486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559217) (lf 1144026466813460556) (lf 12953559217) (lf 12953559217)) (node (lf 1925315) (lf 698140415144149006) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 7674638249566820237332) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3358995) (lf 1062930883168108564) (lf 90117)) (node (lf 10847144912192639614982) (lf 1008906383028650038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 1117010366607327318) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130494775464869902) (lf 1876069) (lf 1876069))) (node (node (lf 1188989884648439812) (lf 3178821) (lf 792724797640802342) (lf 1188989884648439812)) (node (lf 130304812884109) (lf 1144052854756982908) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921925) (lf 8265006131814288850990) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 1130511269750145062) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 89620666875920) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 7527046286976412385308) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 7822320312737077985344) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 1130538761970434152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237595) (lf 107213927809068) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 7896026205547059920926) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 85221278965768) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 9002749775282748817420) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3440927) (lf 8560027923010472411158) (lf 1597579)) (node (lf 97318121824421) (lf 1008913531800387648) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 98967589650476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1130494775867523092) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3244369) (lf 1071953475719856176) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 1376272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 9150548926545760272430) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1130511270421233712) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 112163272884240) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574676) (lf 7084369465202851627036) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 712727) (lf 9298167925027583557696) (lf 712727) (lf 712727)) (node (lf 113039213253971785714155574) (lf 7674476113383164837896) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 103914386137229) (lf 1597608) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 882790748243132424) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054572732) (lf 9076861010750892507148) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 7674728322658879438870) (lf 11074084997)) (node (lf 1400875) (lf 954875282128011340) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 8265042159511796252716) (lf 7047094345) (lf 7047094345)) (node (lf 16040927463) (lf 1130538756333289492) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3309923) (lf 1098986069003108408) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 1116991671687872528) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855844003982) (lf 7822338320538517733428) (lf 130855844003982) (lf 130855844003982)) (node (lf 1144045712696983726) (lf 129752774836280) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408773) (lf 878297595318222876) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 7896125283639350624284) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256201) (lf 8265096220299510841420) (lf 6510256201) (lf 6510256201)) (node (lf 135805189939383) (lf 936823494652919816) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1581213) (lf 13087637548) (lf 1581213) (lf 1581213)) (node (lf 9298023808193998979228) (lf 819750800967778350) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14967038111) (lf 698139315498287116) (lf 14967038111) (lf 14967038111)) (node (lf 8523817025) (lf 792711603501269006) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 122887) (lf 3178809) (lf 8707655926492527198244) (lf 122887)) (node (lf 59926672416781) (lf 14362894422) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 136350985551916) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 792723704772952100) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81604190059559036492267526) (lf 3195253) (lf 9076843033735778336848) (lf 81604190059559036492267526)) (node (lf 106114751766697) (lf 15033171984) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329734856) (lf 9371810780636921724982) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187077582258228) (lf 1044949473161969744) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642899) (lf 774708756708950046) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023605) (lf 900812295054622750) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 139652204838996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131113) (lf 8559928838321111941132) (lf 8121131113) (lf 8121131113))) (node (node (lf 10773348927598900822020) (lf 1135002774548742190) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 1144019869743693888) (lf 12819292335) (lf 12819292335)) (node (lf 13060808272824844976162) (lf 1044920335097200652) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9518673074317735018500) (lf 3277077) (lf 8707745989688981749780) (lf 9518673074317735018500)) (node (lf 127005338443943) (lf 1116992774085738550) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412128261) (lf 16644374648) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 882790748645785614) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 3293509) (lf 9076590809066900946982) (lf 13490004103)) (node (lf 8707709976289488486540) (lf 10469212176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 9371810776238875213870) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930162339885) (lf 1130531060959739942) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035244958226898321416) (lf 13087604752) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987412517) (lf 9150359765465805717532) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 112163071557696) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 1130537662727225452) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302683) (lf 100066833752118) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 105563719991326) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 698136016694919176) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 7674638245168773726220) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3178789) (lf 6494001593950499291158) (lf 872488965)) (node (lf 128104984289447) (lf 1144019869408149568) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 7896026213243641315372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 137998641856532) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888523) (lf 3211609) (lf 8560172052492199690288) (lf 24740957888523)) (node (lf 91277957943850287122137102) (lf 918828887084204048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 9298167915131978907694) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1130531061630828592) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 123158389325840) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 9150404801462079504412) (lf 1499191) (lf 1499191)) (node (lf 135254830145746) (lf 139650862661696) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204444672231) (lf 7674485120582419595272) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10551816850382935736334) (lf 783720904101576748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 136350046027806) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1130517864806744072) (lf 1826911) (lf 1826911)) (node (lf 8523800687) (lf 6493929531958414721038) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 9076734915458884042774) (lf 13221601413)) (node (lf 11745468587) (lf 13691805772) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 7896125292435443646508) (lf 7047028745) (lf 7047028745)) (node (lf 16040911015) (lf 792718756635082774) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3260777) (lf 1098992666072973368) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 1116992771199516688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 117659824472116) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 138005084799032) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 900809546141335580) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8265096193911231774748) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549291054145634376) (lf 9298167931624653324364) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9150697582724241866934) (lf 8707745983091911983112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 303139) (lf 810743601377476654) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 900818892795478068) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 738675560435449868) (lf 1843297) (lf 1843297)) (node (lf 8389402689) (lf 9076590795872761413646) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 882795691481956388) (lf 9597689991)) (node (lf 90673421184014633310388236) (lf 1117015865977405536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044949476249731208) (lf 9150395804158429397038) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129425608) (lf 936838892849070116) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671480971) (lf 3309943) (lf 9076870070726705397868) (lf 10671480971)) (node (lf 105564995944616) (lf 7084261378811794538524) (lf 105564995944616) (lf 105564995944616)) (node (lf 16309199059) (lf 8265060179407863906358) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320661) (lf 1071971070926241872) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 864780749256523806) (lf 12282159239) (lf 12282159239)) (node (lf 1405189058732695606) (lf 8264916051025648255006) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056413) (lf 9371954913417183887446) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 8707529812508821061644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99517145063557) (lf 918833290969448500) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 13423149128) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1071941932861472780) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 8560027921910960783380) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 9002947938064399990804) (lf 1335429)) (node (lf 100617059360903) (lf 1144021519950659638) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565910847266820) (lf 1144050656069271672) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852564549) (lf 1062934733740933134) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490266249) (lf 3227975) (lf 8560172046994641551398) (lf 13490266249)) (node (lf 26941189349415) (lf 1144001175226662928) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 112161863598126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 1130534359494672422) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035389090457605734408) (lf 107214061027344) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 8264925057125391384604) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 8265096213702441074752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040562678857908) (lf 1130538762238869612) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478020865789331144716) (lf 112163273637964) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 112160789856286) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1130485978969063432) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 936825693676175372) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 7674638250666331865110) (lf 1409392645)) (node (lf 128104447385737) (lf 954873085252239432) (lf 128104447385737) (lf 128104447385737)) (node (lf 1468229559387750406) (lf 7822284272944942678060) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 7986815079) (lf 1044920335634071572) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3391835) (lf 8707800048277673082928) (lf 42334217805837)) (node (lf 105015240155279) (lf 918829986595848208) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 139649654702126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627318318) (lf 1098975076504469552) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10182981059645083369476) (lf 136350381572112) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424767508519) (lf 9150449837458353291292) (lf 65424767508519) (lf 65424767508519)) (node (lf 135254830145686) (lf 116561655005256) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775440055) (lf 7231799291609604079624) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86441664369572064459407374) (lf 864785697394393132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 783720904437121068) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 1130533257969762312) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678910) (lf 7231862345302922264590) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 7231871364596804927524) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 1008922877850550356) (lf 15772016811) (lf 15772016811)) (node (lf 4899512329) (lf 9298077842039919706156) (lf 4899512329) (lf 4899512329)) (node (lf 1621361843598311524) (lf 1130517865746268182) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1171471) (lf 3195245) (lf 1108015258624950328) (lf 1171471)) (node (lf 35737416622097) (lf 954873077803057168) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 9371954894725486215220) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 1130531062973005892) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 954852741669879836) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220161190) (lf 9150548916650155622428) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549304248956256328) (lf 139651667968076) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147509) (lf 8560226073697495678984) (lf 8121147509) (lf 8121147509))) (node (node (lf 1400995) (lf 918829992434565166) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 918834390816620598) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 792718755963994124) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 7674728318260832927758) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 7674728330355460833316) (lf 11208351879)) (node (lf 97318390292621) (lf 1144037463741677664) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 7896026214343152943150) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 1071946881670430756) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11745353871) (lf 3391869) (lf 11745353871) (lf 11745353871)) (node (lf 7717953587) (lf 774711505353801756) (lf 7717953587) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 1130538760359821392) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 963859941058854942) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 7822203200455068467230) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 136354475212896) (lf 2056415) (lf 2056415)) (node (lf 991289) (lf 8707538819708075819020) (lf 991289) (lf 991289))) (node (node (lf 125905692565637) (lf 1135006073083625524) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362543153) (lf 13691584588) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 1130538755796418572) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 7231871355800711905300) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 6493992586751244533782) (lf 1335431)) (node (lf 8486322024707362447522) (lf 954868685058244672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713432342661) (lf 95669054717996) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 698140415546802196) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3391821) (lf 882802288551723056) (lf 5033271307)) (node (lf 25841409253391) (lf 109962437656592) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 116559910174766) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 96767425577008) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 109955994902544) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 7084360458003596869660) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 8265105220901695832128) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440148023) (lf 5239505895649074839560) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663780156267462668) (lf 117659019165731) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 9150539910550412492830) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 792718755695558664) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527037) (lf 8560172032700990390284) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 9076590800270807924758) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 13423108168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 598085) (lf 9371810775139363586092) (lf 598085) (lf 598085)) (node (lf 7449927719) (lf 1071941933398343700) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 3318163) (lf 9076897059339120836656) (lf 95118293049483)) (node (lf 105015105872015) (lf 1135002771930857488) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681615) (lf 105565196386356) (lf 16040681615) (lf 16040681615)) (node (lf 17114718439) (lf 138001863180344) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626131) (lf 92369916755996) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 7822320292945868685340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120885333) (lf 136352864600136) (lf 8120885333) (lf 8120885333)) (node (lf 135805995245751) (lf 8707601867903835865096) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140077751713934) (lf 918841537910636588) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 918828893258481708) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 1130537656016338952) (lf 1843423) (lf 1843423)) (node (lf 8523849849) (lf 9002749776382260445198) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 792723698129174564) (lf 2617319431)) (node (lf 26941055131685) (lf 1144030864524427348) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 117659287601196) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361843598295112) (lf 1130534358420930582) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 25839664226311) (lf 3285391) (lf 9003056050843736145988) (lf 25839664226311)) (node (lf 1369129474381414416) (lf 13690830864) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027432137) (lf 9298276004821570879540) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 1098986071620747332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777044239291965446) (lf 13087506460) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 9371954881531346681884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 123159530176596) (lf 778323) (lf 778323)) (node (lf 8121147449) (lf 9076861008551869251592) (lf 8121147449) (lf 8121147449))) (node (node (lf 55528894341157) (lf 1008913530592428078) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 954868685393788992) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 882790748511567884) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 9076861011850404134926) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133315338245) (lf 3440961) (lf 8781587017975575740452) (lf 40133315338245)) (node (lf 103915728511117) (lf 16913031292) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925323) (lf 9297978763947629002798) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 1130500274633703462) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 3359103) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308936883) (lf 11275567132) (lf 16308936883) (lf 16308936883)) (node (lf 7852433477) (lf 9371954895824997842998) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205973) (lf 1130534363923857512) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237129) (lf 13087522846) (lf 1237129) (lf 1237129)) (node (lf 1548467) (lf 9150368773764572102686) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 9372081019704308629600) (lf 1728667) (lf 1728667)) (node (lf 16712122612) (lf 738667308461096972) (lf 16712122612) (lf 16712122612))) (node (node (lf 8412526040113556504708) (lf 918834390481076278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304816) (lf 963886879764824148) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925283) (lf 738668406630473742) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 8707655917696434176020) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3424531) (lf 1098959680723943444) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1008913531129298998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 15033761888) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 792718756098211854) (lf 7315726437) (lf 7315726437))) (node (node (lf 1188989885118226438) (lf 3195205) (lf 7231916401692590342182) (lf 1188989885118226438)) (node (lf 6936768500368374268044) (lf 92369445945360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162635) (lf 105564793733166) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 936839992360697894) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361882121) (lf 89620801110032) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 7895981168451274506268) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 109964048269376) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 1071986464089030764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253979) (lf 95668787241006) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 100066161770526) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 129752774959212) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 6494001588452941152268) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3473695) (lf 8707601875600417259542) (lf 1335443)) (node (lf 92919941079177) (lf 12886237248) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 7084369473998944649260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 792718756500865044) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3424597) (lf 1098975073886732336) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 783720896249823248) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301325) (lf 9298122879135705120814) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930401964) (lf 936845489918836784) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 116559171977232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 7896026204447548293148) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7986667543) (lf 9371954901322555981888) (lf 7986667543) (lf 7986667543)) (node (lf 140204444672243) (lf 8707493781512778776584) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 121506572181645) (lf 136350717468792) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 9150593953745941037086) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 882780302010253320) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 6051198666989325418510) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 8560172038198548529174) (lf 13221568645)) (node (lf 3154485291) (lf 1008918477656555596) (lf 3154485291) (lf 3154485291)) (node (lf 5436416009) (lf 109962706092076) (lf 5436416009) (lf 5436416009)) (node (lf 16577798375) (lf 738675561106538518) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3178857) (lf 1107993268392067128) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 900819985864507408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159822) (lf 112162266251316) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1990771) (lf 138004547862584) (lf 1990771) (lf 1990771))) (node (node (lf 14295670933) (lf 810737553593761820) (lf 14295670933) (lf 14295670933)) (node (lf 135801968418983) (lf 112160655638556) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967253) (lf 116561923440716) (lf 8120967253) (lf 8120967253)) (node (lf 9372063017957968363734) (lf 1062924286098341896) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1843357) (lf 1116987276527599660) (lf 1843357) (lf 1843357)) (node (lf 1564735) (lf 864786797241565230) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 666609718919331852) (lf 2089183) (lf 2089183)) (node (lf 8523620417) (lf 7231916388498450808846) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2617434119) (lf 3211577) (lf 8781442902787499622436) (lf 2617434119)) (node (lf 59927477723173) (lf 15033720928) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 138550008840236) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 1130500274499485732) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961376916589078724614) (lf 3277173) (lf 9003074071839315427408) (lf 9961376916589078724614)) (node (lf 97318457409704) (lf 16643981328) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728595) (lf 7896107283534492270646) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 1130531063778312272) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671546503) (lf 783715955963707422) (lf 10671546503) (lf 10671546503)) (node (lf 1405158271937331252) (lf 11275583518) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827037) (lf 9298276022413756923988) (lf 1827037) (lf 1827037)) (node (lf 991349) (lf 6051198665889813790732) (lf 991349) (lf 991349))) (node (node (lf 99517413531813) (lf 1144009973803499566) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 918844286421270600) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 1130531059214909452) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 738671706507608084) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 8781532965983954173972) (lf 1106053)) (node (lf 100616656707719) (lf 1116999922186387510) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940565911115726917) (lf 16912810108) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852630117) (lf 936833944174329870) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520453) (lf 3342661) (lf 882796790993584166) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 1116978477548142608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 7896107279136445759534) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1062940781927301158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389073414974177288) (lf 94568939094032) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 7084333436405832597532) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 9150503900445091135552) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 1108015258624950299) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269907) (lf 105564391891008) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 9150449838557864919070) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 698139315229851656) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 8707655913298387664908) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 7231871356900223533078) (lf 1409359877)) (node (lf 128104447402121) (lf 918844280247222307) (lf 128104447402121) (lf 128104447402121)) (node (lf 179227241136200) (lf 8264961094718503436332) (lf 179227241136200) (lf 179227241136200)) (node (lf 9003074085041038983332) (lf 882790749048438804) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 3277145) (lf 8707746005082144538672) (lf 24740957921293)) (node (lf 131403519221931) (lf 954857684640038928) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 9371954891426951331886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 1062946279485440048) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465157) (lf 286736) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772796967) (lf 7527136358968959959068) (lf 31339772796967) (lf 31339772796967)) (node (lf 122060220809366) (lf 9298276011418640646208) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204444672215) (lf 7231790284410349322248) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960965571011592206) (lf 878297596391964716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107741) (lf 138549069316126) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 1044920334828765192) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 6125057700878335901710) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 9076861016248450646038) (lf 11074183301)) (node (lf 11611234443) (lf 1144026466477916236) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 8265060173910305767468) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 1130500273559961622) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707914) (lf 3309929) (lf 1107999865461932088) (lf 918828892453707914)) (node (lf 1450033) (lf 12885426192) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 123157382692916) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 138005219033144) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 900827138327379996) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322647) (lf 116558702215196) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248956272724) (lf 9371954907919625748556) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372063017957162926262) (lf 8781532959386884407304) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 319523) (lf 819750800632234030) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 954862088324022324) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 747682759690207244) (lf 6510338129) (lf 6510338129)) (node (lf 8120967233) (lf 936826793187803150) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 936838887815708708) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 1135030262339436640) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127556839309448) (lf 9297969756748374245422) (lf 127556839309448) (lf 127556839309448)) (node (lf 1117020816129425576) (lf 1130517866685792292) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222795) (lf 3449251) (lf 9076897092324469669996) (lf 11745222795)) (node (lf 1466419) (lf 8264852999531353325596) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 112162400469046) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320629) (lf 1130534362313244752) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429642887) (lf 900809546275553310) (lf 14429642887) (lf 14429642887)) (node (lf 1405189058732695604) (lf 94568603549726) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1810587) (lf 136353804124246) (lf 1810587) (lf 1810587)) (node (lf 8121131065) (lf 6051207673089068548108) (lf 8121131065) (lf 8121131065))) (node (node (lf 125906229469349) (lf 1008905283517022260) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 1117002670025932872) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 1098963530625744908) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 8707601874500905631764) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 9003074038853966594068) (lf 1597573)) (node (lf 127005875364007) (lf 900825489529700416) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115702276) (lf 7527055302971760164908) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852564517) (lf 1071941932995690510) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812293645844612) (lf 3260743) (lf 8707745999584586399782) (lf 900812293645844612)) (node (lf 26941189316623) (lf 94569274638352) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 9150503890549486485550) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 1130537658029604902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 98966985670672) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364884) (lf 116561118134336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1099009161364930670) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 116559507521571) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056347) (lf 9150503881753393463326) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 738675560167014408) (lf 8389369885) (lf 8389369885)) (node (lf 8389566573) (lf 1044912086343680012) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 8560081966206000955414) (lf 2483134469)) (node (lf 128104984289417) (lf 963880277192015907) (lf 128104984289417) (lf 128104984289417)) (node (lf 179227241136134) (lf 8265006130714777223212) (lf 179227241136134) (lf 179227241136134)) (node (lf 860263) (lf 1130531059751780372) (lf 860263) (lf 860263))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 9002947953457562779696) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 954858784151683088) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730827) (lf 8264961099116549947444) (lf 16040730827) (lf 16040730827)) (node (lf 17114718443) (lf 1107982275759226928) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981059645553156100) (lf 138549404860432) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 65424767508503) (lf 9298023790048298139676) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 9150539933640156676168) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775308983) (lf 6493992579054663139336) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671546511) (lf 900814494413422636) (lf 10671546511) (lf 10671546511)) (node (lf 16980123837) (lf 810742502201393196) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 1071941932593037320) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443547838) (lf 7674584203072756809742) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3244337) (lf 7674593222366639472676) (lf 1105927)) (node (lf 15771984011) (lf 14228414548) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 8265096202707324796972) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 1044920335768289302) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 17043571204107) (lf 3244397) (lf 8560226106682844512324) (lf 17043571204107)) (node (lf 35737416605713) (lf 963880277192015888) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632368042000) (lf 136351522422836) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224480056519836713138) (lf 1062957274601717828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256632915856606773254) (lf 1008895937198424092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220161174) (lf 123155772080156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778333) (lf 9298276018015710412876) (lf 778333) (lf 778333)) (node (lf 66528440393785) (lf 8707800026287440527368) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1466531) (lf 918841538044854318) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 1008906383364194358) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 792710508485935116) (lf 15101305041) (lf 15101305041)) (node (lf 3219847) (lf 8560172033800502018062) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 8560172045895129923620) (lf 11208417415)) (node (lf 130304007577771) (lf 16644333688) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679563) (lf 8264961095818015064110) (lf 1679563) (lf 1679563)) (node (lf 1117020815994978472) (lf 1098968479434702884) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 783713206178758790) (lf 3416479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691405331) (lf 864783497901375516) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 1062977065811017832) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7896026205551422750854) (lf 1008895937332641822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 7895990176750040891422) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 138553498501216) (lf 1826971) (lf 1826971)) (node (lf 8121032761) (lf 9076473701182937939980) (lf 8121032761) (lf 8121032761))) (node (node (lf 8412526040113757855906) (lf 1144013272338382900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779568176) (lf 1117004869049188428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 698139315632504846) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 792714902036152340) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 738672806019235862) (lf 1597575)) (node (lf 8486285992611741450374) (lf 963875884313002048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111478853765) (lf 9297942734051098345516) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1130485979774369812) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3457357) (lf 936845484885475376) (lf 9597722763)) (node (lf 61026049810471) (lf 112161460944912) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 9150539919346505515054) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 96765278093360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 109962102112272) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 8264952078723155656732) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 117660629778496) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 6493884492663606050824) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10537312397) (lf 117660831776854) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 9371900839435329765406) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1130500272620437512) (lf 15101304989) (lf 15101304989)) (node (lf 139104127525053) (lf 8560226075896518934540) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 882787994900561942) (lf 4630814725)) (node (lf 1044928033423917192) (lf 13423370312) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047028805) (lf 7527172396562072010796) (lf 7047028805) (lf 7047028805)) (node (lf 974951) (lf 1130534358286712852) (lf 974951) (lf 974951))) (node (node (lf 112710479093899) (lf 3514795) (lf 936856480001851448) (lf 112710479093899)) (node (lf 131403384938639) (lf 900818886352863248) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 9298023803242437673012) (lf 16040845455) (lf 16040845455)) (node (lf 140203773452463) (lf 138002668585016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147990677) (lf 774708756574732316) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 8265042150715703230492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272585) (lf 138551887888456) (lf 6510272585) (lf 6510272585)) (node (lf 140204310323415) (lf 7231916385199915925512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302685) (lf 954857689941966892) (lf 1302685) (lf 1302685)) (node (lf 12684992669) (lf 954857690277511212) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 1107970729612066824) (lf 17114603743) (lf 17114603743)) (node (lf 8523849825) (lf 9076536752677232869390) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 73735) (lf 3359031) (lf 7231916400593078714404) (lf 73735)) (node (lf 24741897609229) (lf 1008923977362178134) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 123156845821996) (lf 7047028745) (lf 7047028745)) (node (lf 136904835915977) (lf 1130537656955863062) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 25840603766799) (lf 3309935) (lf 9076861041537218084932) (lf 25840603766799)) (node (lf 97318524526761) (lf 1117004865827602448) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101206733) (lf 8265006136212335362102) (lf 15101206733) (lf 15101206733)) (node (lf 66528305913909) (lf 1130537660042870852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84023517546408279781031942) (lf 1116982328255512604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558581) (lf 136349911810076) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 9371954912317672259668) (lf 778315) (lf 778315)) (node (lf 8121147497) (lf 6051171644292049518604) (lf 8121147497) (lf 8121147497))) (node (node (lf 10773132750418740527108) (lf 11678277678) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 963875884648546368) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 1130511268005314572) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 6051207677487115059220) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188959098322862084) (lf 3473729) (lf 9002947946860493013028) (lf 1188959098322862084)) (node (lf 130304007577741) (lf 17046986878) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 9371765740242601426990) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 91269867438118) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 1144006674798854172) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 136351656640566) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205941) (lf 1099005862830047336) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220745) (lf 1134996726899245086) (lf 1220745) (lf 1220745)) (node (lf 1548459) (lf 9297942726354516951070) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 138555109113976) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 7674584201973245181964) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1368103) (lf 954863187500105782) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 14228455508) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 738675560569667598) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 9002803822876323872788) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 7674728321559367811092) (lf 90119)) (node (lf 100617059377319) (lf 12215148598) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336097181701) (lf 1117015864165466208) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852597349) (lf 85221681070094) (lf 7852597349) (lf 7852597349))) (node (node (lf 1188989885118226436) (lf 3227973) (lf 8707655927592038826022) (lf 1188989885118226436)) (node (lf 8707709976289488486564) (lf 900805692213133328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 9150449847353957941294) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1130517866820010022) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398541) (lf 11274575888) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579221) (lf 8264916049926136627228) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 9150485886046581620800) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 1130534364192292972) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 221203) (lf 107214062026798) (lf 221203) (lf 221203)) (node (lf 1564827) (lf 9150404802561591132190) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 698134917183275016) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 8707610877302113878028) (lf 1007731) (lf 1007731)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 9002749780780306956310) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 13087801408) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 7527091331768779194412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 792714906532446228) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 1107982273275691056) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 810742494416699408) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323533) (lf 123156980039726) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 1130517867491098672) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 117660831105040) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8264961085922410414108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667543) (lf 136352327729216) (lf 7986667543) (lf 7986667543)) (node (lf 136905775538391) (lf 6493893499862860808200) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8117414155484147122316) (lf 138549740724348) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 9298167906335885885470) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1130511267736879112) (lf 14832738461) (lf 14832738461)) (node (lf 9335178535360133824700) (lf 6493920524759159963662) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 8707745990788493377558) (lf 10000375941)) (node (lf 3020251147) (lf 1008918479804039244) (lf 3020251147) (lf 3020251147)) (node (lf 860233) (lf 9371846803936382615596) (lf 860233) (lf 860233)) (node (lf 15638257831) (lf 747682760361295894) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907278172292) (lf 3211625) (lf 1044949469739221048) (lf 774704907278172292)) (node (lf 8781505959783715651726) (lf 963870381587218448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783577230) (lf 9150503893848021368884) (lf 130856783577230) (lf 130856783577230)) (node (lf 7986913395) (lf 130852286480440) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 819744752848519196) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 9150503880653881835548) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120868937) (lf 117661435084876) (lf 8120868937) (lf 8120868937)) (node (lf 9372063017957968363702) (lf 7674728314962298044424) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1843393) (lf 1135001675037114412) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 11678318638) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 1130484879725854732) (lf 1826975) (lf 1826975)) (node (lf 8389599329) (lf 7674638246268285353998) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 188423) (lf 3277113) (lf 9002803831672416895012) (lf 188423)) (node (lf 59926403915789) (lf 15033983072) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112516) (lf 139649520484396) (lf 127557309112516) (lf 127557309112516)) (node (lf 128108474212521) (lf 90170355810340) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 9076861048134287851600) (lf 9961448974183116652550)) (node (lf 105564995961004) (lf 16912449552) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 109963377180726) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187076642734132) (lf 1062963871671484496) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282224791) (lf 810737553727979550) (lf 12282224791) (lf 12282224791)) (node (lf 11511308769138242404404) (lf 1144006674933071902) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810643) (lf 123159664394326) (lf 1810643) (lf 1810643)) (node (lf 8121131065) (lf 6493920523659648335884) (lf 8121131065) (lf 8121131065))) (node (node (lf 95119098552453) (lf 819754099167117364) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 954873083440300104) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1062934733606715404) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 7231862348601457147924) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 9002893894868871446548) (lf 1138821)) (node (lf 127005875314855) (lf 1135007172595253302) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953868503918762827780) (lf 17047027838) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7315693637) (lf 1044920335231418382) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 3162439) (lf 1062940778772758566) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 900806791724777488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 109962840309806) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 1130533259983028262) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389090457605750796) (lf 107213926793232) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 7822203199355556839452) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 9298077853035035983936) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 1108015261108060268) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1269899) (lf 109964250382408) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 7896107270340352737310) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1130484879457419272) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 9002803818478277361676) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 792716001547780118) (lf 2483101701)) (node (lf 97318121808009) (lf 918844286085726280) (lf 97318121808009) (lf 97318121808009)) (node (lf 179226167279622) (lf 100067101294636) (lf 179226167279622) (lf 179226167279622)) (node (lf 1892455) (lf 1130511268542185492) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3342681) (lf 9002893910262034235440) (lf 42333143965709)) (node (lf 97318524477583) (lf 11543085072) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 136351119769646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 1130533260654116912) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 1335312) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930775) (lf 8265006121918684200988) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951382) (lf 7822338331533634011208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 8707529810309797806088) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613777399830) (lf 810742501865848876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 139648580960286) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 1130531058946473992) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388927) (lf 6493992582353198022670) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 6494001601647080685604) (lf 13221666949)) (node (lf 15772000427) (lf 963886881576763476) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 112161729380396) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365787996326) (lf 137998776074262) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7527046286980775231620) (lf 3342697) (lf 1099005860212703288) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 1135012667535654928) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 9150593965840568942644) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 936856485035114564) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 918823944650850332) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 9150539909450900865052) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248285167688) (lf 136353133035596) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372058511608756486326) (lf 9002893888271801679880) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351843) (lf 864786796906020910) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 1008905283852566580) (lf 4228309039) (lf 4228309039)) (node (lf 6510321745) (lf 1130494775330652172) (lf 6510321745) (lf 6510321745)) (node (lf 3162371) (lf 1044913185855307790) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 1044925280483213348) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 1135030264486920288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127557309112456) (lf 7084369475098456277038) (lf 127557309112456) (lf 127557309112456)) (node (lf 1049465172316979368) (lf 1044925283906158628) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 3187075) (lf 9076897093423981297774) (lf 10671480967)) (node (lf 3691421747) (lf 86871887822876) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9150503894947532996662) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 1098992668690514000) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905047) (lf 918823944785068062) (lf 14429905047) (lf 14429905047)) (node (lf 499763) (lf 9150359766565317345310) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 138552827412566) (lf 1827027) (lf 1827027)) (node (lf 991337) (lf 6493929530858903093260) (lf 991337) (lf 991337))) (node (node (lf 99517413499013) (lf 12080021539) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588483047582) (lf 1135017068535447624) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 1130537656284774412) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 9002749779680795328532) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 9076861015148939018260) (lf 1138823)) (node (lf 127005338427527) (lf 900827140743299136) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747322053) (lf 7822203208151649861676) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1130534357884059662) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3293511) (lf 9076861025044543668262) (lf 1138699)) (node (lf 61026184060967) (lf 95668786282512) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 7896161322331974303790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 1130538757541249062) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 100066497314832) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9150368772665060474908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 9150539929242110165056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511255) (lf 1130538762373087342) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020038606868) (lf 116559508168788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 7896161313535881281566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 747682759421771784) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 1062926485121597452) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 8707655918795945803798) (lf 4630618117)) (node (lf 792726454291169416) (lf 963880284506996808) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646665) (lf 105564659515436) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1062934734143586324) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 9003056039848619868208) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 963865983540641808) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415695) (lf 100067638165556) (lf 14027415695) (lf 14027415695)) (node (lf 140203773485231) (lf 1130538758212337712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147925139) (lf 139648916504592) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 9371810766343270563868) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272597) (lf 117661166649416) (lf 6510272597) (lf 6510272597)) (node (lf 140204310421719) (lf 7231862342004387381256) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095695) (lf 900827139401121836) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 864785697729937452) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1130534357481406472) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 8560027918612425900046) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 14228676692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047094345) (lf 116559775957036) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757368004680) (lf 1130531059885998102) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 25839664226315) (lf 3309933) (lf 8707800059272789360708) (lf 25839664226315)) (node (lf 1369121227842879504) (lf 1008916274136809488) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1513254010118275088) (lf 138550545711156) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2007157) (lf 1130533261996294212) (lf 2007157) (lf 2007157))) (node (node (lf 10256777031044682629126) (lf 1008913529384468508) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 9150593952646429409308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761931) (lf 117661971955796) (lf 761931) (lf 761931)) (node (lf 8121147497) (lf 9002947931467330224136) (lf 8121147497) (lf 8121147497))) (node (node (lf 1351717) (lf 954858789453594670) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 12215189558) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 85221546852364) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260675) (lf 8560226076996030562318) (lf 3260675) (lf 3260675)))) (node (node (node (lf 747680011046158471) (lf 3375425) (lf 8560226089090658467876) (lf 747680011046158471)) (node (lf 97318390243469) (lf 16644595832) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 100067235512366) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1107975678689460260) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 954855490448949276) (lf 12282405043) (lf 12282405043)) (node (lf 5704933445) (lf 9150593966940080570422) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028053) (lf 1130533264412213352) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237141) (lf 1008913529518686238) (lf 1237141) (lf 1237141)) (node (lf 94905178124558540946620442) (lf 8264925058224903012382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 139653010145376) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 6125057699778824273932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412490009117514285188) (lf 864791194952532022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575601) (lf 1135019267558703180) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 1130484879860072462) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 7231916391796985692180) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 7231862349700968775702) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1008911876090232867) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 7527082324569524437036) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 738675560972320788) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3178833) (lf 1044931877552980016) (lf 11476770955)) (node (lf 34637770711055) (lf 116559507521552) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 8265105211006091182126) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 138000520904752) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 109964249595920) (lf 14161191059) (lf 14161191059)) (node (lf 846776247694688404) (lf 98966515908636) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 712787) (lf 123158187999296) (lf 712787) (lf 712787)) (node (lf 113039213253971786519461942) (lf 630578718380752904) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 12684861581) (lf 123156577935456) (lf 12684861581) (lf 12684861581)) (node (lf 4362575901) (lf 117658348077086) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 85221278416904) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703836) (lf 8707800028486463782924) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 936831191234314262) (lf 9463472261)) (node (lf 1044931881915957384) (lf 1135017070347386952) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4899512329) (lf 7822320301741961707564) (lf 4899512329) (lf 4899512329)) (node (lf 7986798631) (lf 1098963531162615828) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835723) (lf 3162467) (lf 1044942872669356088) (lf 112711552835723)) (node (lf 131404458745999) (lf 918833285130780688) (lf 131404458745999) (lf 131404458745999)) (node (lf 130856783577290) (lf 7527172400960118521908) (lf 130856783577290) (lf 130856783577290)) (node (lf 16040911023) (lf 127553751547960) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474325) (lf 878296495806578716) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967255) (lf 139651399532616) (lf 8120967255) (lf 8120967255)) (node (lf 140204310323383) (lf 7674638242969750470664) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1581215) (lf 1008900885470511148) (lf 1581215) (lf 1581215)) (node (lf 16980091053) (lf 1008900885806055468) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 1130538755527983112) (lf 1827031) (lf 1827031)) (node (lf 8523849793) (lf 6494001589552452780046) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 7674638258362913259556) (lf 1543626759)) (node (lf 26941055082509) (lf 14362001443) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 9298167914032467279916) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 1130538756467507222) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 25840603750411) (lf 3342703) (lf 8707908152260916215888) (lf 25840603750411)) (node (lf 106114751783085) (lf 14227767312) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206729) (lf 105565330604086) (lf 15101206729) (lf 15101206729)) (node (lf 68727329169461) (lf 1107993270875504708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546515) (lf 1144003926019784732) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136309) (lf 138548935098396) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 136353669906516) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 6493893502061884063756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10773348927599370608674) (lf 13087653934) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 1008911880922333248) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 936833944040112140) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 6493929535256949604372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3506497) (lf 9076734923155465437220) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 17047249022) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 7527136368864564609070) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 137999849816102) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 3408255) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 7084324429206577840156) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 138550679928886) (lf 7852433429) (lf 7852433429)) (node (lf 136905641074869) (lf 1130537662458789992) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10067542152) (lf 1144003926154002462) (lf 10067542152) (lf 10067542152)) (node (lf 1548443) (lf 98966650126366) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 139654620758136) (lf 1663131) (lf 1663131)) (node (lf 16712122600) (lf 8560027917512914272268) (lf 16712122600) (lf 16712122600))) (node (node (lf 56628540203047) (lf 963870386754863158) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 1135023665605214292) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 738668412469018638) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 882786895388934164) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p39262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c234846f0c3a19a41158f39086e496c83d863900ba417c9308433111e23bc3f28083010a00a4002802d249203f47f4819d1f6a14cc0d481b5248e4082930c05d20be148c810926101060214014802d249203f47f4819d1f6a06d429952618c72017492fc7ef10ea2264218525b9e7201741fe905f03a20af47da80fd010a1fbc3f6887511762264434842f0a461484810907f24b61b2483e876d07e60db4188925d82ee3fa292dc7470d6e1802299d05f01fa3ed48fc82bd056e483c255849f050e12fc1d885bb039114c6298856f0a654966274852ea4af1b243138600a4ab05f47f4525389fa104a928d243248a0562882c3fd2209493e02c8159000a020a926c047249706748fc5235867248d2924c02f00563df2923c43302ae49161948894a48718f42938432a483486c91fc05d247b233491dc08306b322ec3f6435786ae0e0c1ac5239807e481291bc05f0132002a8d9c1cb236548d60e69228a46707341998203239e1962918c83b245f239c3fd522d839a0804915d1d9010548a631b80650405489e0e681170662080c912c159244720f4194c8db101d0c96194837b064948862df852aa27f0fac89f521f88be1874335521d8ad615941f387b48e271cbc8c1470d88ea1302354c7130bd21c32352c6a90bce1a92423c8e1108d486e31a8656a433091415452178c5607ea283c5070b01485633d86c2a41f0274063413b8d921c2a05ec3fd0c5607ec09d8147004e02f4215520987c60d42863d209241e431a909c5e52423179c36150c7a412431a907c76d21c1483643a88cea41723bc447843083c3072c01a826703c148263ba87692195481e04e80f4a40b02740655203a23a0e5c36883008e9b1b2438747498e9217c43a6520183a247fe3268220a3fb0ff42cb8599085521864768860a3f71d1c3a2834f0a5947e604e80c8a3ef063c0c480c8a3eb13ac36a51f39122238e47888e2a3e3074c1268026a3df10c48e38084a3db01748e551eb8666080a8f4c01b0c01479e3208430a3cb01a421951e39062239646d88e4a3c30bdc1cb51df86fe0e4414251dd83a2192c30051db8406476645f87e4a3af16ec260482d810220b48eac8f10fcd21564738854a3a719548e8c201239f22fc462485391de214a8e6d1bd113d472e21891c98102471e44788ef0fc9229647688a4a38b03d426051c3809e10a28e0c6430cd946fe005882b11de1f3a8dec8ef111d46ee2b6857f095d46e60e581e0a36b1e3c8da51b78c12113c20851b58d9616028d9c30d0c1600e40f151b18c12114432b51af839a01941988201235b0da441b88ef10c5028e12580a301e946ae38287a2a35305a42e181ba8f6f17241f687b6819b033400780d0a34f134408751a58b3e105c25751a38f1a17043a087b4a3430f848cfc78d0e4a1ed23d2c7010dde18022abc78d07c216f43da8649076a166c3d2867b232512662de919a892b12542ab8498a33b1e2c2d086f70f4d466e3c683e10f6d466668f8d770f7e35d28cbc5a50f49465623d87910b8a1ad43db83850d09464e3c587a30f4a1b243108600a323013c212518f8fce1f5600587d50fa546363c687250f6a15bc36a518b87d61ee28c4c61d0845461e30f82270cdd461630581e0a3070f9c3d9450b8a0a142c2c051818b9607228bfc647043d45f60e88647045608728bdc7ab181d45e63188658a2ef028c15b80f4a2bf00048af517585fe0e5a871c6ff0ef9433687190c70eba4332871c7750ec2438a5a3d16310c91f663ec88ad0a9d2c2e5588b4701622c2a3dcc78d0f71219e46d8866a2df0ff48b7517387fa073c0288026a2e313a42c0516f8856136c214516d89ea153a8b5c01102e945a62cf8580a2570024000912a901323c440448d991de236270bce171c2a16028b3d163118d45963158051084d222e45d888aa25704cc895854ea2c723c441651618b96154241ac11d072d1f7e3ef8834814f063c053515f8c12195c8928412a2bb02bc0588b08a2b7236c45651598b3211d426e84aea2af1ef4632515583ce009a8a9c78d0f6d45463c682210c9619343dc514f8c9a087a8a6c1d10441452e1d882e307f5452609c8143004d451e079914584960b1a8a1c59f0a2545062cf851aa27f1e342e286c10f6d44f62cc84e1095d44ee44387f591ce1fd2405c8db1015235647388d4a2731b24384512ba256202289bc78b0f4944d64788884908b23d4422513385c20fea898c88b117620ca897c54f225b2214895c8f1115544a642d88ed102d449e334877e8f671e343d95125910a23c4463512384960b0a33ac6450cd519ce33985e50ce923de3f188f6a24319243a3511f87160b2a88ec1d303aa0e5a88dc24b0515446656c82d51889445e3c583bf0d3a1e9a88ac3c7220d1f863f08801021d444e43c881591ea2052888c1e5076e0a1242cc8f510b1443e1ff84010b01247e48f891d004d443617b910b84960edc1cb5109830616540cb510785de0cfa882c6270851440e41588bf91de20da3e8c7d1117e178a427c8e1109d212e47e884aa203046c01350ff89d21452479c8f511e543f643b881f91fa207a413c8bd104d23ee47e88faa1f70edc14347e38fc6206a87cc183015a066487bc10f15bb205447a87fe95632b7462880af15612b7605680b315b943d60c285b1079606ba879c68507221602878c47b097d) (ReplayFast.packedGroup 6 0x4a42299c5dd0bb206e6198820282ab15dc29540d181a2492429940d1a0da03442ed85d902aa06e483f4155a0da055406886030eee41f4306861320f241cc31f866925b6450231fc3fd00964a5a1b5c5db0bb2149c9218335112e4ae4390415582aa0dac836453380ba03442ec925e86d70dac06886030a6600140168fe9258e4154965927a8a67017404192e10fde415443a889925a90dae115928c833f4a949454155a0da034482f80fd1f6a040c7be809d00ba180c2ed85d900f239b473581b920fe1914972905503a2055410e821f0ce20adc1a7834508d240840cf83fd0096148c29980270352045492341b980ba4a2c2908761112e223c45d88ef11d61f943908083066a4b8a068c0d120d903a60e6863e81a322ac0dc92db20fe0344358905481a303440dc88ab25b641fc02e875103a2191c83d821f22fa08847be832b05224b547da8897111e224c45d88ef11ce21a43f288a90ff601741b5808307e2000c01680e91fd206a40ce852122c2072296dd2db0c8a01740e8821f06560d3c96a9021111e225429188ef11b61f94407924e915706e411592da8d63016c19986b1253d0aee44284fd11e222ac2a941b981a20aec8a0907f20da01740dc928b20aa4a969528896a5bb0b4c5e35141a0da417c0818f7d01fa3ed404e877720fa0fcc5f092f307ba0fec0cf83af07620334063804b008e41cc7f484fb062245045e642bb81a219a482f81031efa03f47da807920da08dc97882bb037241fa15dc079046e19a43bb907d25e641b404e82bb07f6067c1d783b11982031c18892dca5e706fc90352f187e63412347c6790d1d1ac6420887511321ac2977c84110ea2264976c52308654bae0ce80c8a5cf19b4339861d08d14b4608b8158a0f7040c07b905f1f6a0886157917c81a3088483d8029006200b4924925b20e63fa482f84ab033a09f4068527f8be617d401346b180ba479a110c05d044241fc83c86b120aa49d4810925d20f2017435892df20a949d619c9243253e492e93a8896a0f7088483f805d24fe4a2a358c22120fe18f402e81b922fa4a1c14892d520f6225c33c88bb11ba1ac20dcc1d100ba39b4735905f01fa040c7da8f7d013a4a2c44788ef0fca0d2c0148031005a41cc7f483fd2496067401384a9093e047c2c081b90a66481a1a5c05d01050886110864525a21864836834b25b74b9482a52c980b6020a110c22120bd4a5e255842684434b4492d82212519496e0818f7d006200b48398fe90956492a110d06d03a201740818f7d01fa3ed496886190c8a01e47368e6b01061f9c3f788f110ea221444c92db252e41cc10f822124b64b22968d2d1251b415402d928d20da016c97352e98b7e1602972d2e525c14b9e04192e5800a4b2c971d25d20414b2e02d83310a464b2c0ac52e180b64b7e93f91e6a5bb011c7f452db8062040c7be84110826120427e924b1fd14b460e890790c8a0174968821d043e0cac1a7902125b6020c002852302b2203c46d889525aa10cc82f863901fa41ec15e8fb4a5b70a4402e87ef10ea226446f92d520be03f47da82bd20f64b6633c92d78c721aca96ad28720f64b4e31c8430a497011c07e924b1f694b46115905f01fa040c7da81551ef94b3e0ce804701914b2604e81d107fa012c2138429004e12a424f84ed2591055602e864500f205548398469006219ac041861b0fce41f4966c8f1110a49820aac09d20da074432283fd0c3a012c335802724b60454110920706560d3c0d4902102aa148c965c81124ef49dc21752c98b0216fc0dc92070b8a081c3a452c78c8e19b2962c75125754b0e02e8430a5831c9430052bf80ba4a2a95ec6cd072d4aee1f9836a869708ac3364345868a0d2c1cb52b18bb247b202cc05925614aa631e92a8918323c446085e2a57322ec47552b78c8a19b295ac1d1043d1ac63d586b0a5671f9c03f52b180624984957c72300fd4aa602e8523255210ca956c89123cd4aae023819d013e09cc06352a9911e225447788db0fca203c03f800502b14a9e00f80cea38713d48e151eb839a016c31fc63f23d5021e33d86a2810b02140008086a5370fcc1b65291a5364a42952c333117620fc94f529ba0ee41b432381d100ba02143f787ed10ea22ec44c8857252e087c94d8220a52f4a2c94b907ea54719048f65263a4c61a7a8e1c4fb09fe41cc8e18fe8a3ab205441042d98fda22ec42b82d88e47475444241a38346052238fc5510f8a1c8c2ef871ea54300c4930529f839a1904101529d8c7a47b294dc22b0522417c16cc3f305b1476e0e6833123b6021294cc29504014a5e1a7928920414a560e68641040610cc195851d0e954a4e44b927504014a4682a928f80ba0214946c7ef10ea22648f3528b8c7a148421952898a4610ba943c2b122f94a16027817ea4fb015493e8f3900da408431a84470a4610cc44b88bb119a4a0e3b78656a4fb117493e5281919e020a93ed27d0c6a015492fd25f010549fe44788ef0fca020a93ec02d1fd218d402a906d0eea486c46288ef111e10cc291927b82ee4082467c7ef10ea233c32a5279a26a224293bc875113149d645d883ea4e715c425652718bee1b0a937c00d002e181483c860904fa41cc25580caa4db181432b526b8cae49a62189267a37a231292ec02d24b9499614b8200a4c717dc38452618c2613ec209525b8416)) (q (ReplayFast.packedGroup 6 0xff48c451878c8e461a8bbc07322ed04960c681248dab1e3c36a425783a6095a3d8c78d0f611ed63c687b4843b074410e421b83a2086a0d3c189034d07ee0e781fa83f3073c0fc41f5839e07d20fbc1cf03ed08660e88218884b0ff4212442b87fa10aa342c7910d091e8e3c587a28f431e2c3d0479f8f161e7a180c1d5060113ce20084f28377062c0dd47a78f161e9a213c3fd084d108e1fe8422a29f01d48a752238b8a496a110c0730441468e1f391a28f6f1e343db516587fa459288bc5a5222d474e31b8f38a3a3018c0348faca21b128c213507f89d214aa810c15f004d3ce622892e280b33ce40bd8058840718dc0e6925504050166810806700b141f603781d104520abc10e428f88fa1602144c28906fa0a3a45bc7c519b1223e2b18377111e22da83cc065039a4b449119228a0e7114483c506d8132039a82ac03b20f13fa600f80c6917b19ec34f463f8c4618fa456c3e32219206e40d8377111f22f4439484190ea210202ccf3902fa0162407c1cd22f20a5c8e84429839a0a5c8e9421f8cf643c202ccfe900b218d4836821f20aa4bbc913436d87e20db210fc05920da1dd42238fe90c6a3ce40e8806f25de408408b8523115a10cc83f888f112a193447788db1152203c2a792d109ea13fc27e832b20fa41cc10f862707fa01140498428a5df05ec79c5227a042148c91352e78c924b9633d8600a5c700ec8d8912520f14b563af80e924ab473c32b514f83a20d3c8a75249a4d2195291ec5c708ea12fa79ccf3900b2117428650798c12494a82fc03101051436286906c90a706a40e4450d9e7201643ba88530a3a1944237863500ba10cc2868897111e41cc45d88ef119a1f9432b926d0106180c83c863f249121a688983f48a1b00c491e91b08a0f143428348539e7241b402e885320424b5443448539e72017402c865108de495482f88ab0a4641544298c8d055e4b8a937c1cd040506e60e686370371214e14880590c6a3ce402e8433111e23bc3f2808501060014924924724de06a406e8852a5c70ac426152db856247fa949c1cd25a60a84949527d81ee02028ffc07503a20d3c8ff526fa4aa417c02c926f24f94b563f7887511320164965c63508614ae60168082a55b18cc3ae8658a4bb03b40134869a4ba020a3f6c8690fd94aae19592baa553165c2eb5265839a4992434c8bb10d24aea952c63710214a6630486310ca94a5e303876324354a4631a9268a4ab3ce402e8059089618d492a8430a4ef449490d520da41a1fba92dc6c12315495602c844b0c6a225c44788bb11de23343f28083010a496c83c92518c0a195291bc7230105489603e82630fda0b5c45d8856a0f703f403e507780ca489a469c2350cdd20de47888d280b341dc02c84491e7241b483d8647106d41ee836907700b210ec839843708923ce483d8837906e41528e1c4750b0141ee30e84c7845a19ba261c4c30ae2131a7dac333235a03a27bec0e70fef23bc3fb4e6d84c6183c248868e9cd70ce42939225253d20de41b864100d2148c913925491bf1acc420887511bd21ae04b80e681a323f4435837680b3034402c907699cb045c27e803b026523ae15683969023073494c47d38b76175a38fc6c90e89016602c806f20aa1904836806d20420cc402a87d28ce3186404343678bb210c202ccf3900aa016403a905502ee3fa413dc02d25bd016679c906d00aa003400c80171cda39ac810805920f620440bf84690a46187491b905500e619c47da875101fa03dc82f8f7d033a4aac06380c904f609f420b849f02920c0c672907f257e0cd444b888f117623bc43488eb11521c7c1b34ce58c8e006c00e8777068a0c8410d86d105621a1430048ad8a4e0cd49284811a042204479c46718c8e4b9a0adc3bb063d01668108f3920da015483d805902fe148c93b90210a46015400680170c8e01cc7da80fd01ee417c7be819d0192031c13d827d0ce222b483f8531257e0cd444a8ce511b6084c4078c8d01ba056a456d0791cda1ddc8cb907d0f2a2fba338d0791cda19c43b9861b232e41f43ca8d4080b3408402a801d2522415432380590ce21d44456907d0eee41fc19a92a8915b148c8e1854f115a236c3f5808480b3187430d907300b241f2948c64123b541ee8108f3920da0154291881120f649de82a92378c8249ec28d507b80e608ac7da80fd20bd20462918055010a1fe693b87ee8a370cc494f40d181a23ce483b817b20da1fe404990210a36148c033846320e64a4492a451b86560cc428d47f9906e41b4033907b012a004c022804120e63fa491b87510ff241542918647043e0cac4085237a0f602540208fe9008a41cc00980670a4648dc82a833125231dcc40852378c8e087c338832b0c061ac283dc06720f545fe39a83568a3741540e8917e8a2f145c2b3851a833f01a40cf48af87620a12408c11709fa05642a7881110ea22ba3fcd06d0662190403387d38a4610cc44a88db101e056408b925481c7190403481cd01320a5491b87dd0fb61f4c43a88bb11e2226441f87f9086608140a980e2a51b0ff4214527ba49610ca8b0c0e7245e224a8a0c5770ae214aa83dc22d20aa22ae0e6864106624bbc1014885910a23c403492ac90a7481c7da483782f64082406c853106d1fee1be82c08d6300ec27e81170826056444185dd91de2032068d07701a2) (q (ReplayFast.packedGroup 6 0x1dd48284f77813610dc7bb8463203e3eb47d991d10c8205ec7d48523086622548ad817d0a9e13f47d2501f81363ddc2318437203e414c031817b2032148c217889522b605f42a784fd1fc1407e04d8f77086e016480f817b02fa479c44a915b2662148c99353319fba13f4987531f89fa103a80fc09b086e479c44a832900c2118c7f3c17b02fa4c7c80f8fe7265f148c968532d8c3619143bb866ca65716642eb532587ce0e5a7bbc09b086e3ddc7d68fb70c8247440bd8fa90a4610cc44c884103723ec28b6d15b11294076945852126493dde04d8467008a10dc02c901d20ae018c31a8431112a46f48ad88c524da4164311817b2032148c99480fb1eee12ac8b6842aa653148c57053118b361e7a80ec09b086e407483791e7112a0ca4030817b02fa408c979cfeb0a464bca80ec09b02f610dc02c9311203a479c291889522b64c9e2e88550a62310dc98988c526214c9644a915b0aa14c8e03281b8a64321c440942bb857621d298fd01f066241aa98ec09301354c6e3b9905aa633165c28953178cb24c564629313a37a479a988c43720514c0e33d88b8a5ff18243ba8202a39b473426b52bf8c0e1dac32b527b806e4afa922c613082548c693d926ea0f3171c1f281ba9f7701147aec61d084d28d614a923081374bfc04d803f02f628d47ae8fa90a46019c0be8fa50e3e3ec47d683310c824b4492284329ebb28d497f809b007e05ec02c871f1f7641e47ae52f386624b4283cc0630a4610bc56a88990202210482d851b209d3eee97f92f3146a05ec97f817d013600fc38f8fdd2032479c44891351f76409e30e861b203e409c01d92609f77230c2614a35a5fe05ec51a8fa91f6e18d42918067086646f446290291f6128d651a806f25fe026c01f817b00b2025411480631f76018c2918ad5085e04048de906120b62314814c7750cb13eee80e90230c6a1dd47bfc43124ce19627b6c52120513d7680c8061248e406a51ad2ff013605ec0be8a349bff148c83b4a35946a4bcc80e4a35a5e628d26fdc89506524b4251acfdd204640643ba863723ce3ce48de901f118a18fc9369024814302840644829958a054c56a471f845a01bc04a45cf8c8a1ddc38f45cd83a2192c95a802705fa049227cc5d90821131e93c8432813705f402c809b088205ec88a92750a26131c0be92f31eda407c7ee848d09fa34ba263c475095d0cbe114806f2459026e0bd8f7f1eba4bfc02283fd00b2026c7db861d251a131c21341578c8241da04dcfa91bf637fc02280670a4618d451a843311222254194915b1f7617342e7817d1f4a3ec408b803325a21dd40ab87d5065e153c04d81b109f220a42b14fbb8aa2152c3b484f51f753dfe0228f7f0c3a109c94683fd098f05f426186431186131c9814f7f808a05f47bf911524ea16ec3868427084a189c28a465b918a196632d85d90cb13dfe97f804502f601647bf81fd00de41e2979c5231a6d41e604a92f326213dfe0be8f7f01f64c427bfcf6d1efe3ddc7b28f7b0662148c83c53118ba22b5a882c50f22094c3e2e88552a61b190c337530b845a191c33753098b9206ea983c7770cd54c162de85d6a607167c261927508ea1c3432185150962171433d866b0d861bac37b86010d42074c1428379058111e623c80a6a6030ca400552ff8882016297ec1cd24de4bee3ed883e86cf0d9c20852f98c3219ba97bc10101f63de297ac7cf11054bce08080fb1ef208a47bb5125a24a4bba3b1c7631a754a9603092a4a5e318dc10052ef8c121952971d1e725ab492c91452bf891a46da94fc7810d921dfa94ad24123cd4a4e3118426a4eb15bc2bb84c09f774a343138fbaa4b70cac3a7523181ce48c4100525780c6491e8f38641052a490644c923390820802916c2b123f7192c10e51158aca44528d5c5bb0e194616405800aa2a31dd479c51158ad21302886c0692529038e07c80e2a1f319348fd50f380ce491a82ac63724653ed602d922c9cd7112c92040bd839e02f247ec3a921f110a631b8428901f18dc40748f58c6e4b52478c639252523be02d8fb491db01a4735436b80ce0daa455c069115523a60e8915091cf1e4487948e187fa443246dc447252d230e32188d29177016c408453380ca14ca45cc3fd24ad22d603492748a3701a428d48b3839646122abc78b235512662ab8498832f060c0cb41ab830a06aa0d8c18503611e5e3c1879683bf072c0ef41dd839607720f1c1cb03c506660c181988337060c0cd41938306064a0cac183032922061ae9114836706140d941af830a06ba0d6c185035908160e682048403073410047ad8f0a1eb243ac45120a920a64408828903b220440e47dd90ea1f723f7c8750fdd1f6e45d87da912f22ec44b489d91c22272400c8e110011f5e47687d690b723b442d486f91ea21ba401c8f51005226e47a889a90e323f4438411991fa046242ec8fd10b922c646d88e89147239c45147f391e21fca3e7c8ef0f9d178e46185e28ac722e42b14873916a158a438c8b10ac521be459856286ef21cc1bb486d90de0dda402c87106ed200e43683768233200c08c47d7900a0462005c7d700151f3e3e7800a8fb71f6c00547dd8fba002a92ac06325a548a6034929ea44f112495f5217839e485a8fac78f23e9078630881e0a3cf01a48f351a9831646a28cbc78b232d46461fe9190a313) (ReplayFast.packedGroup 6 0x241e0be90d3202e13f42639081044a08cc32dd0971fd643a2263c617237244c4209432f80d602a40ae90b9012a011402190dd21020a2412f843b1771086682680e31fb601ac04982190a4614c45504219886e057485c810721ce49dc232817d21ba43a480b80670a4600dc31a84c720e5038e197904d02fa405c08b803302fa405c869808b0126023c21b815d217203e404c805f1e263c3c10c90810cb643a48df80e3212d196e3ba865b120e1f3a32dc4370cb546fe323861f256a08740fc88ad03ed414e31581f8865f0cbc0b847dd870a0a2a197c033209a045c0ae90b90132017c86982192102010c197809500de4492197d0d3209a0894119909721d20cc431b92fc843300cc0e5825f061a46fc0ee415d8fba425c037822902ba414c93b8fb682bb1f7484b832f21d608a4037815d1fb6018c92a8893245e48e47d1809924f6439c07d80e705220864195817b23a2413293dc7dd212e01bc114927721ba05f480b92391f4600cc0ae8fdb065e43ac92a8891226a13f4839841321d2180c32384650cdd49de0228461012948e60ae8fdb0fba425c19790eb24aa224489a822900de05f480b803f012a414c232846121d221d486e50538fba425c0ae9052a3f718ac0fb51d182ba3f6c3ee9097065e43ac92a8895065205f480b811700c605662918158a2c3045c9808158a0fb09dc0fb47dd82f641340be90170fba05747ed80610c82249c291889506524b4419890d2a0af249c29187d98fb222527dec6371f73458c46392828fbb1f7422390e88fbb1f747dbc43b21b91f7622090e7046a10dc0ae8fdb00c207340be9017008a18744cd88e10cde01b47d1862f209a026401981170a461f7444c843482e305f480b415d82ba08d4874817121ba10f40b88fb921b905c60ae823521d2415c114909702e210dc98a8fb682e301140ae822f210208d487481711f4600d430590d30452425c7de9017220a05e4876904d061e01940f1910303713ef60ae90d3046a43a4117908120ae46cc8b188c7088e3eda672c80b10610576035817d202e0574874899b21ba00ec83e80432102185c869830d03c620c44058ce51f7941f60358095086e3ee24cdc04508c602520aed0d302f6415c0be90170eea3ce486e806b008a025421b81711f4600cc8268531022e249c033852320fa224444a899b212e1f5419482af012e05727dccfb921d20884892d09720fb19040bd817d21a641346ff9016a0af18bc31b907d212d3ee631a8fb89fd7019419892fe82e33fac8738171045208bc84b90811f67115c305863708334c5432a4171813a00fc0358095086e1064840860b1f6643741fe86350caa23148de9313124e425c82681d1055e05c410c4fb388324204035803f012a10dc7d99057212e18bc83e441980d600fc04a8437013a09dc06581f70bca106483e90dd1f66425a7f5c06b097243ac318803f1fd602541179081224a4374251923923f20b740de9206a24b10f482bc03d0c161954463913522c610448dc848104b248e27f5c4b921d618c421b846121ba3ee67dc91bd124e3ef60bd904c9f731824462921b0eea434a7dbc22f21a642043ba860b0cad3ece31b92ef118e231489a88bf10ea405c0bc90d3264641327d8c05b25713ea63208069052e4a527d2c03b263d3db6304927724f537ee15e864b22991ac615e91fa82e3009c0b880f482bb086407a832b035205722a7d12524f5026e2a78f6d013610dc04986b11f7218e40bd8fa900ce148c4938895065201bc0be8fa51f624b441958335256a19347de46b1812601bc21b864b256a0cac0be817b1f4a3ea4033852325a20ca444a89270bb218d43588fb708c63eca493c06725d9173637486008a9f3db42a7822d00de191c95a832b013610dc02c817d02f61734080806309864a1c80d8dfb1fc517360bd817d0136023c7b6854f045a01bc323821d0522118c21b84c3222a49d4435851312622b7c2e6847d098216ec29b8ae290d7018c2178927112649d4917886b0b993f9633f8fe49fc3120434f4367806e12341b3489f908e20121b3c4d71142227c89a91bd06cd153e82b806300b2026c21b8467008a3fac08092f720c23f8431a8431112a46f48ad88c524da418c31184ab085613d40bd854f0a46406a811c06324aa0a648b04feba3a2026c0318f6d0986192c0378437012605f40bd92b51fd6408c1958dfb8a4637ec21751d18136119c2618f6d0c96018c04d84370c6a10c4449922f008a0ff4037809302fa05ec10e829101ce025c93a85cca2770bdc18f50f384a61802837c47508fa4baa82bcf6d20a701bc114922d098541462ba857f0981409e287842aa03318d4304926a9fe317bc34f4fef8b8e06ea7f3c6831fcb027c12b4fe18eea416a7eed31525dd3eb63078099006e098c05c913b08213dde32186190cd93db67bb8f6d0ee63ec27b6cf77013610dc7d684631eda414c031817b2032148c2178891112a2024194817d20a23f84672835f25a13db67d68f77263a018404d843723ce224444a91350652456c04d8463086e05ec0be8fe70ea23db47ee854b09f613f47f28fef0ec2186c95b8ff09fbb151482b8d569edb148c7b68fdd0c8a409c3365057a22a49d4289501f8c8201840e6811700761f5406a90f29f5b3ddc04d843702f605f47d691e7112a0ca4030876f20464bcc8374fada0ae)))) (q (q (ReplayFast.packedGroup 6 0x5dc80b535d8d9a0c0299bc0e31eb600bc07e805700fa1f9c8b1931d21da186c3f588670fca46f40f185d908f219ac3a8929a88f3038c7ad805708f10d260718f5b20be42e499e90e921a601d47ed80fd0432192c02b8f131e1e0cac1a493372102187c8df82270052470403e87510fd6219c1b4533781c63d6c02b802f00fa1f9c3f287eb22c646f443381e306d2176430187510cd611e621b843086930d0c1a482190c963c4c7878479072e0ae434186c3258b17143da447982c20cac0718f5b20be42e499e90e921a63f6c07e8057043211e486e803100fa1fac4338177202e0c4418690ed2102186c11392c5238111e61be8303267a43a4869807503a23c4c78783fd0c3a4cdc840830f061a43b480b804f0a1e068c013847908554cf67ed905f2679068e02381a2a67b42e40718f5b267a03f40428359119a1dbc99e8658a6b70134314831d03f14d660258424a6af03f48f6533381fa4cca9aac0e3010a3d6a9a9c60b235d4d46315805108554d3e12f8a94a69b1f948de9288a6970674067534986b2233432c527d8c6a112c017860b267d417e10c864b1fb649f48749287045601d482692e920be1f948de80e31eb63f6c02b9288a5d3038c7ad8437087e4ba4337527d9fb6038c7ad927d08ba417e0718f5b00ae43ac7d1905f210200bc041505f81c63d6c1118277009207dc315905f21b949f60718f5b1fb6015c93e534387ce1ed299dc11f09e549f63f291bd01c63d6c22592caa1d700ac02b927c8433038c7ad805d2676086487490eb268623149a3c76f22f14d16028928ca68746f499d90eb043243a43188430a68300ac3188105267f233c040533d81c611747ad533b81c63d6c10c845d21d1339667281e28cb7120420842d98c62492210cc0e31eb6086485c82d90212439c0818fa311c24374018865b21d618e402e925ea673185c20891b9090209649025335a41620aa470c61d08be238216cc0e31eb61124875821921720b647d4909685b34cd486e90eb0c72038c7ad82d91e263c3c0399337210200bc8f6533780a246fa470c04b11c14cd6875863901c63d6c999c03123d921ce44e8872a4f7420402491bf844e46fa932c63b24c90b6616c8fda9efb020426b88a30fd10b6686980e31eb6086485c80fd21d649ec7d182d90052000c01780312102437430f8f7d0fca021421b845911c2439a7bec0e31eb603f414c80571ef94c76187931c85b3086485c90eb0532038c7ad80fd00ae0b64998527b81c63d6c10c90b901fa43ac14c80570056026493d933181c601f47ad532789024c7e30b8410a63b18540f153018c724bfe21f8430a5fb038c92f8f5a843349e40718f5b04323e8c01592fd21d618e492f52f7828a0c8a23bc4770d0908660718f5b25ee4bfc014802f0432420297fd2fd01c63d6c97f909726021f9432d8082a60343ac31d92fd237a196c21852ffa5fa43ac0718f5b04423f6c32d80830fca46f492a4b47968e0da297ec0e31eb6016c02b909704423f6a672cce50265131e27e84c6a5ef08ac84b80e31eb6016c1189081005e196c96f52f3a6261f9232dc0e31eb6196c21f804b21b94bb61489294a5d3187486e5283912e10c293dcf7d0fc949e607184491eb5472e31c805d005604148e5465b81c63d6c21b8445087e196a10cc277043149de2218654a47312042189279082147460308feaa39f4c4c84b51af806a097c8dc516780760c340f15125806a078a839c51d08690196032833124dd3fae04c80f914692a9e0339018954318a40fc4907807a10f40f19167243521ae17b83e306a9202e2b2852e8e3f051487f432f82c6049210cc61f03ed06e640891cf236105c627492e882bb00f430b9253061a22343ef81e2822b114426340e382f6413408a8fdb00be038c7d1803f0a4614c40b8815d212e01bc38f809521d2089431a844721a6420421987750c1606e20aec52300be00fc0ae90b9052a190419790e91016226442082189017148c21981590876196e87390dd0c3a2382197c641088e49042194171886e41342918fdb00be0cbc87486350866224489a865b21ce118486e887502e1196e82685231fb6057485c810115c10cbe21b904d0a463f6c02f815d217211948738101085e226426188410c86086484b822d00de130c10e817d052221aa10cc51b21a5045608a904d0a4614c46004115812604520dcd267243504560718fa321a61dcc08a41598a4611042194115807e413408a908102b22194431886722c622fc4658219037243a41169229212d06e60dc9080843301ac1958331212e1c7c6fd90e921d6182c318865282b342040ac832b04320cc4874822d212d0866840806b02ba194430582391bf643ac3188653118e458c0dcd1b302e105661b4830d02e1045604e806b044a08cc869909721d2019431b81b906621dd441e88bf065223148d890dd22e604540ac40e3a09a038c7ed8219065e2a8432d80a902ba42e48408289006a097c554843b21ba434c022817d2102405c08b830d154e077419288310c4e202c94684f50265196e197865b21ba01140be90d3202e045c01989071542420418681dd1062202c09984f509fe4a3431390ec954308948924907808a057485c825904be0b4484082250466485c84b90e9060618dc3ba91ae8cb70cbc0ae90b9006e10ec483825f21020894119865b21a5) (q (ReplayFast.packedGroup 6 0xf442da81530e3606cc19f92bb90c2208a949c627084d4916325821aa46319248c951cf89da04928e4c28b050a18940fc51c7827a0c8a8d3c1e5064144be274852ca20b01cc0135101a36a1c3a876c38b050d439e2748510a1bb0e1414350d38aba125a85cc68d16bd425e38e8153067d0c2e18580d0a1030bbc068507b87461634059812f0335417e127869ea09b14542889017809e4a4a7edcb6d01662bba7d1c20705813d6e30f81f49e6302c406e82d10362469c789c801104912f602e806900ce3cc2254c05b0892190424fc083238e10ca14fc617235d086627e803b225e104a0d2c05720f5038e0238149031206942c040b79fb6127c05b821901c63d6c7898f0f097a12ec14f8029005e00c4016908121ba405c30f850725190a7e14f8219016e038c7ad84b921ce1114254905e853f086405b8fdb01c63d6c25c90e7088a12ec25e84a9093e0a7c7898f0f0fce1f9489a9163237a479c21890970bb20744039822b044e42e484090d3235e00bc98e91b903c63e8c8768259061a027480b8047220a43742088481019e06948878581023e009a7edc4a9093e0a7c05b80e31eb610dc7ed83fd23921f9c3f29163237a479c218842f212e176429181d100e608ac113904d2172420486991af005e078c7d1830d013a012c8809016a393127c7ed845f21ce10dc25480e31eb6472482fc08120be042485c51c9893e3f6c22f90e7086e0a7c0718f5b005e420411890b902120212874c64104013f6e21b80e31eb643740188fdb2172417e24f80b70442425c25480e325be3d6a7edc0e31eb64374018849f053e19a43338437095202dc10c8f0f097212f425d90e7021202048f687e70bb2190489a91630822104c84b8481091a13d41138fa32102434c04e91b903c64c748b38259060643b480b870f008e46d40d280ce9f7b46bc081882c8953038c02e8f5a893f038c7ad805d21d218d40718f5b08963f6c014803121ba00b480b802b1f4610c40718f5b21d2112c31a8897119a3ef4840862b21d20a7c05b821901c63c4c78790d3257e43b418e81fb04ee08fc039809d07fa073c013811f02724d44254849f097a16027edc0e31eb643a4225863525f937ee0398dfa8faf182c01787e70fca458c45f88b303c64bc41d182450fad3ef60718f5b21d2112c31a805d005e497a788c02f020620b49a947d78c6e016c97887d724dd201642682a88faf0bbc1e782a9109e201214fcf1101c63d6c14f9081005e1f5a7dbc5bd0f693c460718f5b089643a410c864325d10a7e10c80e31eb60a7c21b844b21d2190c30f866e9e1b00c491b9260853f038c7ad829f202e00b43ebc219016e11e497090968d6306d40ba451f8a02491214fc2190a3e038c7ad80b708f2425c02d829f02361f5c3f286b1010521b628e832b24611f5e10c80b708f2473a358c031005643747d1809d22e5147e05b807101c63d6c28f90e908960a7e10c80b708f20a7c84b451f843202dc23c909700e24134006861f03f20c0c869851b066220f443383690ea2470223cc0730d610d2631b8775236102de05b905f0692425c0bb829fa1a622ac82640b79f6e02dc7d18fdb01c63d6c14f90e911c2439c07f84410a3d0a7e14f80b71f46417c1a4909701c63d6c7ed845d08f2147c07e80ff2172439c0ce84a3019a096413b9081005e3ef4459451f853e4d5223cc0b71f46417c0278fdb01c63d6c301860b0c0e4204876831d03f609dc85c80fd01090a7e1a4909701c63d6c7ed80570fca22fc23c90e90c6e0a7a23cc7e5237a02dc7d18349212e2384873844123cd02de82f804f0692425c7ed80e31eb602dc874863708f24414876860708ba1da4875920d0cad11e61a4909701c63d6c05b90e90c6e3f6c21b90eb0fca22fc02b829fa4de434c1a4909720be0cc40bb904c816f3f6c0718f5b01ee00ac1a4909700ae190422480b7239211e205bd05f01c63d6c2248349212e190430e8fdb01ee0264015804f024e073402b8f0d1e22109c24090eb0fce1f943f987d5117e46f405c80b7040248a4493843307520a6c14f82f50a3e1f5c43652a7805a114c92941dd861a077282fd05f202d49e63159344a37f0d6403e505f81c63d6c0168fdb00ae417c93c8082a0bf49e43f291bd0692479c84b4349a67a43a40718f5b1fb6417c85c80fd0432192c02b8349209a46fc86e90d3254e42048c38437269a0212953c0e31eb6187407e8057005e4cdc1869331061e405c3f290ed0a1e013c8de928d251310dc94451bf81c63d6c7ed905f217203f402b8031237e43b403e87e7226a114c93051bf81c63d6c0188349267a43a47ed905f217203f410c864b00ae10ec03f87e70fd644d48b1886721a64a9c1139081266e038c7ad80311fb6015c82f90b901fa4cf4874843b00fe1f9c89a834922c61fac43392a7044e420430b84110902434c8d78fa3237209641869017237e011c00b934aa54f038c7ad821921a6192c21d861b006247043a8817f26b64aec840832b0c2e4ad48d78411002e00347d1848125d549ee11381f8a37f4cf48748f131e1e46fc30b927aa37f0c0c0718f5b00623f6c02b905f217203f499e90e9087601fc3f39163226a3c4c7878413082213d42409253202e011c8df9081237209640ce92a702910d2699e90e91fb6417c85c82190c9601d48698349256a089c8409337061a) (ReplayFast.packedGroup 6 0xe441458aae8d8b23541bf83910516248c40688df250615b42ba857f0af6239c0148dcb1b0e18448dc882b117e1b146e6805b24c91b1633c8dcb0c2200a48dc9163118e20ac0e58013002a0dfc1c68e3b1bc6191c6eb86390fa21b14300861b1bda0c841878c229c7718c422e865493870dfc1c8828b178123561bf83910516248c40688df250623549238dc1053202345d948d58ada15fc491804509660dfc1c8828b101a237c941818f0316270c0f0882f11aa21547368c1501ea382a60ac29901f20b5a4e1c045031e062c7348491182a0a6407a8dfc91bf4a0c2bf856d1bd639cc46f8e3b1b6a011425989c31db138ee46f8deb02062a524e1c4911775237e3088deb0052078441983591116237c0228db5020626ee02e807c91bf37ac0148ed90922104421f808d1b692036491837f07220a2c2bf818d031215b42bd818f22e60134259880d1db237ac71d849104c62c0c5dd81eb183e235e0978513189120362b6857f031e06348b984b31246010c1bf8391051619e440688d71bb6361c30788df1b9a08743238de3087e017416c49518922313a46bc263178120360268043031e06348b9802903d6254413188d71b46040c4dd8e81052e18ec02d82d7101a08024ddc18f031a45cc1138ed10c62117491f925091af098c0c484910c1e39b460a8b03183e235c14b888b082210540978e211b1a089c22a8e3292a319e4021818f031a45cc6ed8d870c1e237c6e682271bc618c49d348df852e18ec02d88df0401248e1bf8391051606341c3818f137625440e781d722e64ee449180271386483413192811bd63734161829713bd48362b6857f09660e440c483871bce3c1476a920d05863a3414b89d50166250a906c639006e08941138db11dea040c21f805d0102483497749c386fe0e4414589c292a30dfc1c8828b12a24a0c4e1c18d031e270a941d2832752379a941c25f04c639c270bce1705320a547484e178afe15d42b6857b1c020a5c70b5247831e062c07a495193760dfc1c8828b0afe06341c3856d031e062c7568dd31d62398c4a8826709660ff401381d1058639e44d682a1241703d470249bb86fe0e44145857f031a15b40c7920b1d5a374c4918e6304ce254425884b307fa009c0e88e7903c220ac3208069117e08040c589630972381406e890c92a3398c133818d031e4edc24784911d4a3a841fe802703a217b4213846108be08ec4c049239ba63ab41bf8391051615fc0c681890ada063c0e79173004e12cc7508491137625440568922a4170dfc1c8828b0afe06341c3856d031e4eac941920b05824ef48b993b909664f046e68dc11bb60184923843d087e378c1198d86a783098c9e189aca77b0e1c1bf839105164eac90582c1250615fc0c6856d031e4f0413193bd135a009c1fe84b327874edc2488e81052a382a9e0cdcd1b82372c14a826113594ef61bf839105164a0c13189c09387270c9df53b9831a063c9dc520ba5060dfc1c8828b275615fc2b684b9096212e40c6818f277a098c9db93b1091e0ff48b98e85004e016432080690bda0784213882b086e482a9dec4b9031a063c9de8dcb04c24edc9d883fd277f270401353bd897206340c781cf22e6009c9d88a4aa777476404053b983ee073c2f58026a76f06340c789b91376009a9d8d3b1091e122c6ed53b19bbe1244767528386fe0e44145818d031e4a0c0138de7039e39c412f8189127a4ec44dc80af12194ec66f381cf1ce2097c2bf856d096212e448680f91c254a0e1bf839105164eac7468de70afe15b41fe84b31daa00dc3208069250639c412f8617137646e4246882b1dce22fc40884b91c254a0e746864107fa3b5401b85eb03ee4a0c77a82331b62040c952c43f23d94a0e74680690c820ff476a843d250601a4320818f031620fc95282011c260a4407a53ab8afe06342b6818f03a2009c1fe85eb09664eac6f38ed5006e4ec473881f7044a089c6d88ef502064ed622a93b38c6a47b29d8c18904be26ec49f93af815e243a9d5d3ab25014eb67dc88b2a75709844e152818bd60ff4940826313854a066ed8dcb0c1e07dc11282271b0e378c018845500ba18d494049ad831a063c4d689ab004d4ea61308dcaa74f063c0c691731bb600a40218d8708aa48fc32a53a586b20d2a2abc5a10776155a3ecc5210fb24a2a9d1c0b303314e86103823ea73f023c0468a9aa73b1004296539b8c461884288487b90c221ea9ccc7910d031a042c0539783a607441605395863a4e229c9c6f10e0618029c8c5f10bca1c3a9c7c58b271909be2bb85710a5d09ae137837104d54e361d480ad03314e2e1e087a2a69b16a49a65383873a0b3c9c153898c5207ea164c72d0b821ed2162c2c9070a0b129c3c5bf02c614ba9c2c72d24454e0e122826ca703081c1ab53758e824dd29bfc34504794df62de937b87d6454a9bcc6df062d4dde1da9136a6eb05bc1aa53738b82466a9b8c47d014d4dbe0548268a6db18940fb52718be249c29b5c6cf09e54da612d8314a6cf4d8415453658b8a466a9b1c72f0f694d864138850a6bf081c16153558c5218943d3534d878244da9a5c209004d4d1637c87a2a67b1884043421384264822918c59b077e16f41f391370f6a454c3499230a66f191c335533183ca08da97ec62325194bc61df92eb8b361e8a974c1450a290cf60fe833c8367))) (q (ReplayFast.packedGroup 6 0x4560228d9b0052184408a86470c8a39e475a8521095118460228d9b0c3210dc20d845f1d4a472c0438eb0822b01146cd804f0ada15ec08a84a1243e462435284d58dee145208acea5020a116404287e911463a940c485750ada17442eb8b3d188602cc26a40b5924602d47568dd3022a3a840228d9b089201146cd80511cc600a446b81e0822b02d46e98ead124600a4307811504ce398c021804d1b36389422992a705b722343f7834a822b15b42bf8403096602d46e98ead0922248c1bf8391051604540268e250806235208ac56d0afe100c25980b51ba63ab4248892300520dfc1c8828b022a366c73184910c1e0784419888b08a6104208ace630082389408a830d1d3504561bf838d11b102d6491802906fe0e44145857f0ada02d46f382db09663b543088db1008601049418e711c6e19e44068ee708ca3bd427e8114901b041c2468aaa8cf3062421d8aa9160202bc61e4611816a0dfc1c8828b12460b6c76a8de70052040c30893b51de9184676a843f1daa1074738861f11a21f943f591bd10ce479c74682270c8e07d495a83031d860d9619583f306c9107614f883306b210fc1a542db80520144022804f250639c46d88e3711a21f9c8b181dd1d850b5e21b8084816b248c1bf8391051615fc2b682d705b62034131841d008a12cc05a882f0d6619e423286111da120be1318950816b15b4022857f0966203413180b50922237a05ac57b0ada0114020851304c600a43598e2d016a19e676793b1020e2aaa05ac1cb04c60784415882f0fea12e4705809901f2018c05a8aad02561f3a308c6110c6a111c33c441d86fe0e44145892305ae0b6c406826311ba10744dd84910d66368c308804f03c2458c46388551b5a18d4223865490ab12042b6857b2312215428a49bb85b60b5c491837f07220a2c40688dd083a098c01488df0d660784467c82f0fea233c473c09901f202e246fc57f0ada100c21d84b31879107649182db06fe0e44145880d11ba15fc2b688df08061244259841c91bf10dc3598da30c22117c6d686350cf33ee40f0441d886e248c16b82db06fe0e44145880d11ba098c25c8d8b01f219e420e48dd84c60dfc1c8828b0afe15d42b684b11b52123c2eb85d1189910760c48b0306fe0e343598da303ae013c6c6841d189204bc46cc31f183d233e25c8d8a901b00a42bf856d1b0e011402180410966376c9418dcb101a378c46793b11b86376c46ac56d0af6144c27e8c48919f370c6ed856d0af61194289843b09fa34ca406c60f1166458c463843d0c6a195216dc2db05ae248c4678dc1089200a407e805d01021f9c89a9163101a372c30888d4901b06340c79173009a2032467c029119e23646f184b91bbe111402e808123da1f9c2ec864122c6373423c822711ab4a0c8dc8dca919f042425c8dde85b70b5c491802902060b6c46a88cf11b212e470748d980ba18142258635267d233e02e81030052233c46c8ed100a239bc0f091bf10652366081843f0cf1233e302844b0c6a233c87548d7a74a20ca46ac57f0ada12c416d826312460dfc1c8828b189e0174081848f27623b8c028927d00b10b6e16d89230c2246bc419835911cd2346224834a90ab12048c4864306fe15d41c3921f0eee46741fd87b518ca30dc3f6c7bf18cd1b161f98c3685b7040c131892300520dfc1c8828b0afe06342b6857b031e0b6c36287ed22e6013430f81eb0966215446884911d723a0402d807d0fca22fc0748edf0d921ddc289870e91a30dfc2b6913703122c0c60f856d0af6235c60f8387071a38b471488d118a21c2c1af86c906a6309a468c66908a630f242ac56d0afe12cc1bf81890af61e9c28c8855183e2c0c6298c4910af1b7c0978e3e90ab124475c8edb1c5a0c4461147ed80f208da362c26313850b6e131837f07220a2c5e082d70c86040c1318923005200542b6857b044e1fb46fe82db0d8a026442a87e70fe602e424084911cd2013c30e845f243e46248ee86eb0a291fb608188e70fd212e44518059091e111426b46c58d8a0b5c321810304c6248c0148dfd05b6026442a87e70fe602e42488e69243e1fb435c914c90ab00a40d247ed8ea20cac3f688e68d8b1b141138e668d8b0b5c081818d031e11e47339173230e10dc7038eb90cf312447d642db86fe0e44145857f0ada12c402c848f15550b5e16d892300520b5c33c86b304c218448dc882b11b21b146da80451db11b1614892d88cf30dfc1c8828b052215fc2b684030966215442b86790d8a361c73688d111b24b5a362c56d0afe100c259804325061b146e548579b6a010c73948558c1e00a413091b91056236496c8deb1b6a1b16248808d17751ace3598051008a3652359cda3008639a216bc2db0522248c01486b325061b1430891b9105620bc46c885505ae0a4408192d91bd51ace16d8291124606340c7917310ae040c6f588d50cf218e402e86b30862225c46e4857809a063c0c69173052200a402e8857244a235621f8dda90af063c0c6917301021f9c3f4913510aa0b5c131880d9bb6370c30792a68d8b00a49418dcb02060b5c42b835913750b6e40688d511be1b146ca810312464a0c73388e70fd221541f982da91cf040c01489ba91bf1b1446a837f07220a2c491880d11be4a0c0c7818b03c220bc42a8c1511ce03d46c548e78d8a2034081928306fe) (q (ReplayFast.packedGroup 6 0x2d433d85e11602107430c80870d42120451488551466361c6ca8da304be0a7c01a88ce946711245194a3f805e00ac6e54a33816a186404384db016a19ec30c80870d4228a40e8864306fe15b433587a30d421ba451e860090ab190c11388549453190c1bf8575070e15b442b84db0cd61e8c3bb87b4883b02d42f08b01148e04546f18dad1da200ac0818a29083a39ba514cdad1cda0174312808709022c0476889e981021f9c89a92b108212746026939490ab073c1bf856d277207d400a93930f451786523811507220dfc14289d110aa378c7368103005627a402e85e101020a443f284b90fee41b470749e9a53a3c022f0c02b00ba02043f287f7237a1f9c25c8e0f23da10bc8f3809901ca178474487d523fe053c72a48558c8602d433d837f07220a1431281cf0aea0e1c2b6885513d21ed442b918709b61a7c3d186e90df2180400a927a93d315d432186250cf60e1c33682270f6a215e1c883870d8612e416048558c86274408a80b506fe0e441428625031e06340e788550cda079c01384b9183e24c242ac643016a19ec1bf8391050a1894736818f031a45cc0e7857f03120e1c2b6857b03161ddc1fd85110f461a7c42a802710ae4444337913d0391215e0c6818903f205243348a33147e27a442b894c90ab190c0f3885493a3045452380b506fe0e4414286251cda063c0c69173039e0e1c2b6857b1b4636b44e88a29004e01340f38d8d0a2613f41fd8d9f07e62f6a514c18f031a45cc32186250aea15ec514866d1f5a36f4295852114c53eb66d1856d0af61ddc2888db91d6713ec4cc4a2986fe0e1c3348d9f07f61dcc1f98a2893a3190c0e78391031a0e1c0c7866f230e079c6cb84b9004e362c160829513a139b60c7818d22e6112471fc43b1b45115671f845508b63b3a71fcda9089e368a523c447148d38ee21e8da29a6718c494c88c5237a4b0a580c6231601314e15e8e6098a3309c7344c438212040c6ef4c2780ba49f260fc0fd0206370260ac57f0aea12fa214c06908512c0e04c80f92045291e08a818d031e291c5818d871b4645cc6ca8b41a6a6458c4638b3d8ede1962581c76f167a2c0c6ed4b3d831a063c8b98b031b9600bc91f865896074d241a54b018942021a1a5c02b0695291e08a876f148d2afe02e8432948f18240c681890c6a195c79c88c7119a44d48b183591246361c6c68037053e104c9308d9509ea36e4026831d0291248e018834a91b319ec8ee4115816a374c08a8ea91d361dd446c8d9b005611741a587e706b244d48b188cd12460ff475089bb8c6a46c2491c77512463a843049261069246c44dd8eb31cf218bc3188eb50c421b240e892e51d61248e0c6818f22e6248c73180270c16074432b86371cf1236608a8ea91d361dd405a8a47157e073c0e88e631cf2182c31b865711b2231255fc1151d523a6c05a8a47157e1dd40c6818f004e0ff4750860902fa05ec7128e4b0a46086255fc045008601047508e6302ba3892523c451148e2afa57ec523146d2afe21b845108ae2ab67508ea51557188c46f4a47808a3a824e1c67b22a526ee319875d0cad26de304860b1d420144731492380a2013c73191b31c49237e2508426822b374c2bf818d0ada063c08a88df004e0ff475089231d4a12bc2468ea50aea15b42eb85d1148d248e6e9818f031a045446f802707fa3a8401b85f911ae02d430c839106fe10ec49182851cc61a8c30b8481082222343f789b70696366a4dbc18d0312063c232894d136e02b448f492387fa3a8401b892306fe06241c3818b12a30fec26f81c8924710ec337866b230e08cc73c8d9b00d2234404148df9ba6073c731803506fe0e4414285fb022a235c05a861911be10dc351848112463a948dd84631b36017446c81050fca0202491c437039e398c22f8ea10c2e2364441841091bf074473c81cf1cc60dfc1c882850bf618640c68189070e15b41c686a10cd61e8c3bb86f70df23a6c1a98eb502920ccc712830d13cd237637b87a291b3074473c80690c8206340c588bf237a249c2198e4b0a3a05d4195922891af06340c7927e91ab0fec0e448d188a61f9c3f29135237a4a849138eb30eee3ad242ac4db0cdd20be2bf85750c23190c25f44158bde1a9a08ac1151d4200a405a861907220dfc308867b105e366c0218041050a398c71286a30c2e13f42408415111a1f7c8b38e9a905f184432180b50c32004c00a867b0c020454750802908a60d2c33cc05d08a61f9c3f29135237a4a849458eb30d923ad2308c1151d4219e46cd84531d6200a405a86191ba60e441bf81890aea0e1c308804d050a398c30b834b0fce44d48b192a10822104c8dc81e31d66120405984f506061a8c2fb870f22a61ddc75a87ab15fa19a45a04611822a3a8433c8d9b08a600a46e98391070e15b42bd8e2500a6144c27e834b0fce44d49538fa50bb220bc11382c30c2120be0c48af7101b02bc54f4679822a3a8405a86191ba60e441bf856d0af6010c02082851c4a144c27e867908ca4c2c758839103120e1c73c82c3248e38141508c17161e02b455a4679822a3a840208e2509fa15ec2b685130086374c75291bb091a19e45f846118c224a9233cce631c4a0e441bf8387071a063c0c5822d05863a6c18f80f5061a381407d8abe822b02d46e9839106fe014414281148c23063c0c580f72415) (ReplayFast.packedGroup 6 0x378c0488007031215b42bd88a102fa144c719843b09fa2bdc5f380af09b62fc2450c44f1bc6001c08a8391031a0dfc0c7890b004e010c142934f1cdd113e0488007016a15fc1c88575070e1864232866f0c86191c055c2c3248e1322048c007015607442278ddf182a04540c6818f148e11e470680f90122010c48580268123113c6ef81150156305452384791c1a03e400381d1083a3b3c05a867b0afe15b4257839106fe06242bd828511420d9c5dd804101222ee420286a3177a188428c4a47800e02ac0e8841d016a305433d857f0ada12bc1c8818d06fe063c1128285011a009c487c5eb0d45113e00380ab03a2107408a844f121e08b41128a471da239bc246803704be185c8dc843922621042523c443148e18d42a74a47968239a24c1c60b1f71243e055890f1829113e0558c15089e243e23c9050889f001c05581d1083a376c11682251bc6375c6e5808d007a1824227818d031218d493b88c7226a458c20981e3236613d418181491b8522866ef825f00b111ae2358dda905f383c14a8e888fe7398414a8dfc883b06340c783fd008a009a055c7f306fe0e4420e82850156001c08a80b50afe15b44508c15105e260c257890f088610e4768490f820e06244878091145b2b4454380b3155102460488a85153a02cc54a490f831a063c4874983831a063c022890f804e041c497482f816a19ec1bf8391083a0a14003856d0c3220bc33891bb0d42011423192fd11ba19aa450c18d031e37346e588a1237601140138fb31bc6118c2208a3a914306341bf85750ada063c4508ddb0c460114213842b004e118c2fd8de30d4e1e8c2eb85d10ede1bdc53448a18c8210e47d48deb0ce23f746f147f38bf20dfc1c8841d050a02d42f5857f0ada0ff4736446b84be39a220ec57f0aea1304055818f031a45cc0038115083a376c6e684390c8201a40c7818b25da03d220ec18f031a073c0218027020e24c220dc1cf0086009a055ce851bbe001c08a80b50afe0e441bf8575031e062c0348641015603e470680f5097e1afc148867b08360a1402c8201107220fc8b1889726a60a7c8d791e71dc63b3c3018615086e19ac02292fd0d421bdc777441b8c8201a40c6818f22e6010c7678201107e225c8f38437087a02541198ee286cf06340c789811306009a05cc2850d4502ae7428007031a063c0c580ab01ea0a4405c81cf008624c401340b98c8201a46ef8007022a0e440c6837f031e0a1402c825f121a243c1008027107201148b1829f1d9d02ae7428ddf000e04541c8818d06fe0e1c0c782c11c1a0a544898911004e010c142805904be2a92003c41d000e36a402e841b022a310c6ef8a47015615fc2ba84bf09820d9c9518e8501723d6c02c4367883a001c2248da8800f02d408a8a47083a02ac2bf8391031a0dfc2ba818f000e12041b38c43083612fc2608671050a45cc22480b908d61234391d2a31d0111ae9518dcc883706340c78a3f22e625421b3c00709020454523841d015602d42bf8391031a0dfc2ba818f1b0e12346d19173050a11aa003c0b5022a291c20e80ab0afe06342b6818f145a361c083841b1b2a45cc2578da3182a19c412c80068173089c23c4007887200dc26b83671142001c3f980b8883728b420e857f0aea12fc1bf839103ae0a146c3811504be02d4523841d015618640c6818f0cf6190c33886a123761c8c1fe8b3908364efa59cc2370cdd28b62248115083a310c516805d031a063c59c8dcb22e625444f48dda967301740178f7c945b107408a8a2d188600ac02e8f5a945b045420e8a47015602d41c8837f16720a1402e802b188618648e580811ce61f9433d8671237a28b259cc41d022a310c8e6841d022a310c52380ab00ba063c0c69173005630f459c91e7086213e47404b39831e06348b98b38987b01749574b3988d2461a516c6a123761c8c8f38e608e470ff4321818d06fe15b40c781d123ba009c20d85e10cd511ae33884be815715fc0c681890ada063c6f18dad1dc600ac621844500ba3eb4391825f1cde073c8b984af08d63b4459c8a2d146202ac013804d1c664acc89a87d50256103a391cde31b5a3b8c6218fad00ba1114015857f031a06242b6818f202e39bc0e79173095e11ac7688b39187a28c4013804d03de38cc65f812f00fe1c8c207501780ba11140158f5a9f5b0174222802b031a063c2468ed122e639bc7add2b11f793c5637486d49dbf175c46a4e6d895e1a8a60fc08123b249922f0c6e90f45107652385e11b5a107477c8639022a378c081802b089247b22f0c5e1083a307a70ccdcd1d222c0c7004951805600c46ed45e1831e0dfc1c885e1050a10740c48387031603d41618951230d307e2bf8575099128ce55c8acd14530b3c55748cf9e2a495470c45e186fe06241c3818b12a2178242acdd71d72399c02e86171f791b166f88edf053e39da2f0c5e1022a0dfc1c383fb0892446468244d58c3215b42bd84a108be405c21186a30d4a17bc26a921e8bc310746da8d87022a0e441c385e11b2e0b0c31d924723a2362a2f0c115083a02d430c8d870d8a1a9435085ef09b619bc6c38115044e1782362cdb50c320e441c385e10d8a0b0c30c86c51b2e0a5c6cf837f070e0fec1f98c848d8b0dfc1c68647044e19b47ad93b90df2013419145e19b2a097c6cf837f070e0fec362441d822a))))) (q (q (q (ReplayFast.packedGroup 6 0x116477388e11daa00c44a6488b8fae116477388e11daa00c41c8837f008e222c143894d844e3a3402d843f25bd222e0c4818f018d1f5e22c8ee711c23b540188189031608c47388ec30c2e2534419888b0fae0b8c9538e37008e47dc26e81c88faf116477388e11daa185c0c4818f0fae031a4a6c6170312063c8dc916704b238dc02380c6844302d46f3818f0316088474680690c8225348f3889910821fbc100829101ea384c8758db1105a02549cf80dd16c5266e2248db0929b11246d8882d133610ec76a42218afe15d4110928709912216442931e91cf00fc04a482d87220dfc0c4818f046608d40038287007e031a22cc57f0aea132c22c84c08faf011c9538e3688b7185c01e882d2371116622c8ead09961f5c0398e8d0996116475687d700d636c422d8e71005e01c40488e588faf15fc2ba818f031626b407a445988b611646f384cb07220dfc16682870afe06242b6818f019a031c02584ac88b711646f384cb0afe06342b6818f0092116c265857f0aea130422c8de7009206240c787d71d5a09dc06347d780d636c43eb8e8d0882042494747d7899615fc2ba87d700e613023ebc4591bce063c02484cb0ada15fc0c6845ba2e612b48fb4459899602a44a68e1308b611645188e8d00e602d41118a4688b7239c6d8802b020a25346c281811ce228d477a845b0c162a14746805b2682020478887d6950b253470980a9031e062c03980b5149f0abc07a4a4780e648b460a4a35929a384c0548a351d1a08840398006946b28c422cc8e708b236c2518c8e71b62016c015810513ab4bcc04048e7929a384c265857f015215d403588e7016a26b615a84be883706340c7841a929b034c2659050927f16dc0d848e7831e062c03580f491bf112c75448d5908e21f2443cab115191fd63fa888701ee03ec6d448879b0e03fc6ef47f59b1637040828e0c8fe3062427cc18b0391039e00380e71b1601c46c881150aea15ec296932886d70d441988bc286cf461409942179c7636b2073c0d30afe15d4260800706ce365c03a8d910a4615d42bd852d1b0e366c1c8837f01ce0a4414c8db50fe2001c03a8d871b3601541c8837f042e0dac6d68227050a365412f84f886d719ec03a8d910a46015400e84470c6a10bc448889722c623349a988db1b2a36e431291dd1b3e1b243ba8dbd06d6195a10bc64b0cf61b0c03a8d910a46015400e838d0af649141958217085e224444a916306524b446c6846b1b5a4d4c6ca862526b6477439c86d488d719ec1c3838d0c323ddc8ee872906a9085e21b8447110d039e00383671b2e01d46c885230aea15ec2968d870132045402a846b0412085c3fa80e7245e224c21a842f0c6a10dc443d2f91b591fd62918d871b360e441bf87f1851636c41318c5a89f32c046d1843b1b22148c2ba857b0a5a310427c867108d913e624084a11b4600dc21d88e70fe21fd48de888709f210ca235c00700ea364429185750af614b408a8ab686cf001c6cd86411b0e026408a80551469045608a836708d603e407e8d8688d70d9c003846b1b0e370403980711b9a37246eb88a1889222aa235c367022a040c6c5800700e601c42ba857b0a5a045408183671b22148c6cb8641020e36a4003805507220dfc0c48387071a367c1a883310a362c9441f80ad015e225c6158ce908660a2c21d84a11b450d9e08a800700da01bc03583670a4605f423580f91c0e38040ab8df488d7375c6e681571b850d9e6e480f91bf1045600383910aea0e1c2bd8dd3022a381407b8d9b00da01bc72582c10a5a148c73c8e4b070e0e340c58e9b06a20cc40dccb8301ba31ca08ac06b00e601c46cd8e791c9602ae01580918a4612a2003c091000e02ac05a844f01260d9a055c0ab01220dfc0c483870316137446a40ab812202d400380ab089e02341b340b98876111c76840ab831a063c05585eb0bda009a055c0b5000e02442278367072206341bf818f1142009c2fc80ab046602e2055c1b9031e06344508027016a001c048844f06ce04541bf83870156021c46f822507f624fc235825f1cde399c21e894387e6285a49fc189127e4ebc9db48df872206241c382c3248e385c4a189ad01662752055c1b9031e06344508027016a001c048844f06ce04542bf839106fe15d41c38285044a253446f8e810c6a01a4055844f1d0212e47f58e0a929b3a243208069129a12e47f58e0e929b15fc1c88575070e02aa46fc43d031a06240c7894d146202bc48f41b9831e063445080270bf202d40038091089e0d9c08a839106fe376c3518285044a08cc6e68de31bae18dc034843d0c1210a46f584b91b821dd40dc48a1816a0e441bf81cf0bf602e2227c623008a118446f4367812204541c8837f070e0d9c0e781d1050a2604227825f1142491c25c82c2914307446e68387272e370414a8984889f062449d81cf1b9602b4484436786fe0e44003844f00860a141b38115114201040148189148e370c716825f26a6114454a8af3106602bc445931e948f15ec2b680410a26010c523846b08a213f40478be6948f0dfc0c4838d177a2bcc097831f17692286020804300f206242b6857b0d66372c70f851309fa2ef457b80ad153d113e0c6818f1346009a20ec523149d0d9e0038367083a22821b3c44f1bc604541c8837f039e004c1428e6f04be0d9a450c44f1da2) (ReplayFast.packedGroup 6 0x18c48f6491f822a2a8a48dce85052a3832483c4db0981106e70c8e7883eb012420d40578c8619ec30c837f071a073c02b8279009a00540fa86a127260c8a235c647245a0ac400e807508d6086a22cc18904fa1164066804b094e11a2445c14902fd203602880568fb301cc3ea44598312063c22c47d5831e062c527445984fa031a20dc625050207da16dc8c30991069625391f6816b186435140ab831a063c2fc85fb004d015e13c936c8083015c22c8ee7034a36c42328ef501563b5405a8e710c2e10dc0209135118e486c3ba8ec28083015c22c8ee7034a36c42328ef501563b5405a8e710c2e00f421b818d0312104c92984f51c6e01040a483031d861dd448341a580ba02ac76a80b51ce200f402b84370106015c03c80ab08da3b5405a8e710c2e00f421b837f0ada1f9c3f29135237a4a8420992271e1213d4787861b0d921ddc3ea40b5834a010c0268e37001a012405a80ab1daa015c2b6857b09fa11b42898231034a01242b6857f015612cc6f3818915ee20345f841a581563b5402b843708b23b9c0d28ef508ca36c4018805d05b6106c9ad822701064bcc746441b80ae10dc0d28ef508b23b9c2328db100ba0b6c71b80ab1daa13f420d857b0ada144c30f837f1d86107478786c90fab44dc384441d8ec21f6220dc7510eee1f6405b42db834a3bd402b84591dce11946d8843701563b5478492a1111a1fbc49141a5839e02ac76a8057031a15d42b6857b031e06946d882db1e12144427d841b011605e40138e59273a107220dc2db1e121da40558ed50c6a106a16dc057034a36c431a80ab1daa3b0c3ba82db08373ce471b42db81264d6a0d2c0ab00f2194423680568157116477380ab0fae379a055c4591dce015c2308db10056017422f8ef50c6a10dc92f405780ae02ac0d28e1300d6266a110c615062633920d2c0ab00ae069472c806d1335069620d82db0156069476a84591dce01ec3eb8db11bce00cc11042db85b6052c7468575070e0e342bd852d1d860d442918331158d106e02b841b1b620b6c74681cd034a3b5402a84591dce1f5c6f3809902fa3b0c71b85230662458220dc2db0296015c069807900ed0b6e055805700de266a055c057015601d472c80731c260b6c6d881a51daa015422c8ee703161f5c6f3802b01ee43ac04c8a8f12362a6c3f3820d0faa053456240ab85b636c40d28ed500ae11647738e8d0836384c03887d71cb202ac6f3441b9d1a0b6c6d881a51daa116477386410fae379c01580f723d90b6e0c5805700aa15d42bd806b00de01b47098e8d1cb214b43208523124e2e3c56a889901ba48ca0d2c05705b601bc6d88031034a3ab40398e1301fa10ec02a800d07220dfc0c4818f01021f9c89a91630836176431a84111dea12048c38e71050e46e406792828837015c16d80731c2610ec0d28ead00de4ccc6d842db834a10ec02b82db1b6200c47568e8d1b62015432080911cb201c470980fd277622ea16dce8d034a3ab421d8057072215d41c3857b00d601b470982c11cb214b414a85231919069621d80570aea15ec0d28db100d601bc0368e131d1a396429686410a46249c56a8891203e08860be8e36834b015c0d28e8d006210ec02a80830fca46f402b80751cb215d42bd8523124e14b431a8be904563bd20d2c0310876015c02a8ec301061f9c3f28359226a22fc8de88cd254203a41a48f091e1e3bd432286c90eee4432095c3030291015e0d28ef502563b5421e82211bce069477a80b502563b5420d82db1c26026430480370ada15fc259839106fe06244458db101ee28b4543891b051a01340f78e37157a04bc094841300ae4bd2445c41b02563b542b6857f044212cc6f3839106fe06242bd80410086144c71b828d09fa2cec69780b3187d0b6e0c7818b05b5106e0958ed5044202d40d28ef5031e062c20d82db81ea0abc31a843d1d1a01a416d441b82563b540d28ef51c2610f40958ed5044202d46f3818d031e247c07b8db1012a08bc0be8ec31ce2057471b412b8442379c0d28ef5072206341bf8189031e0ff48b9828d0256009c223891f129602b44da412b831e06348b98e71008a013c6d88e37083610840d28ef50442379c01a81cb016a062431a844b00ba0b6c709809901ee43ac5438ad30fce04ac3ea42db831e062c16d441b831e06348b981a51dea01146d8839104420dfc14680b51bce06240c586350896017451680f71c260b6e07a8291055e10c49208e8c8443069477a84591dce1f5c76a86090312063c20d888b0442120416d80c704b209dc738894d807a239e98f888d0fbe46e216dc88b08b23b9c3eb8ed50c1200a401f841105b636c2110c63508b23b9c3eb8ed50c1206240c780c9019a00a401f804904b236c4738805d2372088441547d780961f5a445c4591dce112c21e8db11daa00fc3ebc4a323ed106e0d28ef508b23b9c41684a31daa10f422c8ee7105a128c76a8481034a3bd41c8837f031215d42bd818f0fae36c401f80c702f60a1c72c852d15fa106a3ebc6090c6a00c43eb8410905b0e441bf8189031e03240668049050d1f5e02e8883044346f497f41a5844206946d8882d11cd06960d284591dce08844708ed5087e2faa0d2c4591dce08844708ed500621f5c756888b1c6e253473886171d86459c4158833237a0d640d28e1309723c1402e9300929b)) (q (ReplayFast.packedGroup 6 0x40208087088a3a9432d87e910663ac444680070fee1f7a446c0410cb61fa400180870c7e3a8442bc0410312063c06480c7090209641408e630c2e239a419c0410fd2196c2228ea50006021c02e8189031e18e48e591ed0862374c07f88910c7e031c702913522c63a8414093391cc51fde322801b003a3a9430c837f0aea0e1c2b6867b0c0219ac8c985d70e4a17441fd91988fd300ac46f8dd28fbf3ad43ef80ff1c0a01cc0388e79116a392a3efd29d1d69196e2228ea50082000c043805d0002186403c837f0ada11a41fe865b000e04546e9801b0056472c040929d1d621fa475a867b0c86228c4a5467981e2130232dc041000622ea222c0410006021c000861901ca3a840d2803100ba15d42bd8007022a020494e87e511a219e475a88bf237a1914886866d1cf2083403a852d0e95039622f8aaa810f10dc21f84451559000e00680070096000c7508453001a001c02380031c4a0124731804b1d4200a402e8e9b01ca48ec41940038082000c224800d000e0124014857f031215d425f84a7019a096402e80830fce1f948b191bd0862176431c91b91ce5000e224804100021fdc32385750afe0034003865b057a186426084a7010e017412c8049008e012c0148a2d0fce458c0018e2d1cd2077475c4003808200043fb86470aea15fc00680070cb60af400a86190982129c043805d04b21aac0248047009600a400180fd111a1f7a001c041010247b43f385d90c7a44d48b191b91cd2000c70f47f7923e00340038049009600a4020800103123a04730805d087e1fdc42b8e850212020422d87e704b244d499380cc8fef0034003804b1d0210fc0148e910fee18e49ab8e00923f0034000804103fa016c224891f10ae1fdc70b8a2d0fca22fc8744a2d8052020a4eac575070e454a42bc00d000e19ec32188570d82196a48fc00d000e012c22481fd00920104000861900f2247c2348643167126de3209294923f07f4014800d0fee247c7d48e14923f016c07e89d48fef0e441c382c3248d196e00980150c320dfc2b6867b0d861fdc34f80c30d41039630b91668003000422e800101ca010421b863f087e3b42000c00101ca3aa448f8ed1006201040c4818f00ba196c73782810092033c4db848113d1196e02e891f1da200c402081890c2e196c0238e33145a042407e8ee31c1e129c25c80cd1df2096431c9335237128b630b805d006202043f3913524a5196e48f8ed10c2e00c40208189031e26dc040845b0fce096489a865b019d26de08481a51dc5247e020804b117712ac8fb488d898e37f23efce2501fa37d2001c51f1ce639dc73a867b0d9218848ee400181ca01e4020800311761f7c0008029006200bc0168635111a132c084891f095631447168281272a3b6c75c9269257d247e0c4818f019e0a044db8e68911b28b402047df80f201040c4818f123e28c406481a5018e28d412c8281111a1f7c2864a35890208444494a3182124eca4dbc46f0c7d247e020804b009228c448f8481136e44d410888931cd204246134a31809201e412c89b722c622cc9d980fd021237f425c850c936f017444892ca923f062406648df8312063c51848bb80ba01040c4818f146201040c4818f117603240d280c7090212ac752825905023a848db8e63111a1f7e3ef88b2917718d40c480491cc6237c0258ea1136e18d491c400381ca010400188bb1d62017448f89b705b1237e066825911bd22ee02081890212017431a88bb1dd6129c0d280cd0052012412c8e7311bf4cd445948bb8c6a01040c48d33112647dc06680290096012412c8e690c164eb2001c0e51176237c00193b2945b47dc449c4a709563b3a001c1d1008206340c780010052000c018802f005a28b48118a3500e6009c1fe8c511c5a0a049ca88931db528b60c4818f1db228b47394a358312063c7058a2d1bf9237e07280410312063c46f8a31805200c40178ea11cc628b625589b58502033a45dc8bb0c6e03944da802923d926d6020891f834a305245dc0e500f201046138e61047e07d2449c60705b10396003811500aa039403980711126112445d891f1b9a391c0158635010226b63f2899ba37a249a48fc00701ca01cc4498449117601c402a81150c6e247c0158dc923b6375a48fc637022a47b245dc00700aa04547548de31d123be40158c1e9127039425c800701ca01cc08a891f1126378c744802b2545224e072891f008219ec003807100e6015400d801d022a0dfc2b6863523da10c44a8802b1126188c6ef88bb114619244a5d1931fc2135a48fc44508963b8a45dcde31b9237346f8844b116920a633d801b003a0dfc2b687f7a32615d41c387b481cb001c02a811501ca18d422591ee853f1204108c609082103960038055022a3aa46f18e0f0056112404087e5117e039472a80751d12190445d40e580823aa47078de3000e11245818ef90cf6045402a802b01021f943fb91bd01320844312801b003a01e41bf856d0296490c03b8f010c96477414f8291232619ec2bf85750d861a7c26084db0e721cdc41480e4853f112402a802b01021f943fb906c8423247c08a8a3f08924ecc00380790476084403a811500aa28fc020844901021f948de87e722c6006c7548e6f1bc6383c72a829f1f7a2c0c9218ed10c2a3be478093031df9248e6fe92551ce5237e46f8ea91d62) (q (ReplayFast.packedGroup 6 0xe1c3da87570d860a4415882b51b2e362c0308201107220ec45f9163245e231401a80e701722c0471d40b9886e02e46c540e780ae19646d640379b4612042538211006e361a01ac0571b5a0004020825904fa00d2040c081086e039c6cb91e700ae36b421b8897119a111432c403584f2361c6ca80351165039e020867b010210dc0ac86c300ae36b41b280e7088b1dc46cf436583a219ec1bf85750ada0ff431191dd23261ce434f8dfb057b136c386415980020a4415887df1b2d020602b8dad088e020402b8dad02b2010433d86210d9228f451d86008173115431f80b882b31d8c6dc40818ea2010407386230101039e02b8dad0002368c71d8609243623149898d9725b62a9c6c8408187fa010433d80571b5a00041bf83870ada0e342238a3b17d6464c45c86010d42463416e86c280af01041bf856d0c32056433d8643057a015c21b866b0eee1e8c21d84410d3e368c2508da880af0d9400080410c320af46cf815900ae3654321867b01ce365c034818d031622ac97189b723ce3644195829111221b0c0408da3088a19ac32d872d043605d2222c3fd0afe06342ba856d031619a422f8da90982175c2e880710ee605d453487370c010d960008041057a367c0ac80571b2a190c0738d971eee4be43bb843708b236e49898d87061e18544159124857b36f40738d970c8201a46cf80e9107e225c290843482b3039c2bf8575099205646de8d970c8201a40c68387071a062c6cf835301d220fc44b84350a3a149c6c881a580e205d20acc57f0aea132425f80e71b2e01040c7818b02b203d4006807101ca36446d18d9f087622aa0acc6450afe15d425f80e71b2e01a402080010c320a444db84370cde0b7426a8e3e81cf0104000857f0aea08ac3ec846b099102e63fa906d1b0d015e1188056810300f489a9163263e021c24082590169000605c9051000202040738041057a00340d2800101020af40388d9100e6365c32080551b52056444c88410a36367a15ec0010102039c0c59207052202e46d482bd1b2e11043ef42bd888a02e6000808101ce01040c484a7034a1f5c0668029008e01246d182591b1a365421d84c6810320cc020818d0312063c04084370172001c0d291f7018e106c24084ab04b21c8c22d81d1004e0af4222822d06ca242a22dc833031e062405c8007018e096402091f70956120420d8081086e062c22d920705221fa430b87f688b702e400388330082106c040843723ee12ac391818f0312031c12c8481034a0e440c6838705820d9422d87f31222244c013445b810210dc02088330172001c8fb84ab10510d9622d861706c902e6045808180820e442ba83870af62154003811500de01ac03682c10a5a020433c850d1d52392c05c852315a9143642a8007022a0e1c037839100d60b0433c8081008220bc05c8089153502e605c844f0886143233cc089152d020642a8007008219e40404829831e0624063825923ee1204020841b0e46185c41442bda3ee01040c78189018e0964240841b01721c8c15e8e6f1da2185e30b894c90ab010441981a506fe06242ba83870ada062c76f44458afe15d422284be9067003401f800690533a0492b8e0a857b06240c780c90902031c12c857f031a15d40c58829004e0af4304894d00b218d493b88c512620d94903931318a612fa15ec57f0aea062c73486350c16195449888c508b64c4c9038e81057a12fa414c18b03a2414490382910fd2182c4a687f78fbe3a023f4ce610fbf01a44db47239cc63a8401e88568d8b01a4478450d92363a9222dcecf0202382a1b2c059020237f2043c03d0c2e46e2040c57f0aea01ac2644003831a063c4c28987004d00062248087000606340c48081005600b422d8115147e370c6eb80850fd6219c000814906060c746f6876d25350006000845b010200ac0168dc312a204546eb80850fd6456c020800306ca377c27a850f1bda1db4987445b8082000c040802f0062116c45d8e6888b70104001841b8312063c14080c686cb00bc0188189031e03944a88e69094e26d2040c003008202040d28c150102021c02080010c3215d433d83650d3e1a8424084a709560964140841b0e1a111422d81091d0a2214449445b80ba116c3914445831e062c15e807301e9106e02e80790a1a39a408489e886cb000c04080410312063c064869d018d086e00e91e88103001c020800100061b1410d836500e201cc02e811501021f948de805d254610bc2918e4686cb001c30c86430cf615fc1c88575070e0d9416086c30982136c414869e86cb001c00d86190c86007433d8601071a15ec1b28f7708361b5437686e924f6477c350441b80361864321801d0cf618041bf856d0e4a11148c984db0d3d0d962bf8575044e477c48386708437017408a80810fd6219c3f291bd117e021c0018041000218641c883870fbe0b1c20d864723da176431c8deb1f7a248c113927b04360c0c1b28ec68d8b001c00080410cf230540208001000e19e402e811501021f9445f80870006186407287df0836191c02e80810fca46f48c389230fce458c3358855263a233c3bb929d0d89106e20d8e1721d11f7e08a800700e64a8c8f686391d2119e600d801d0c320e441c3867b0c861804337866b0cb61b0c22284b904120b0232dc575070e467a222c57f0aea19e436140878006) (ReplayFast.packedGroup 6 0x218443b8181068230140fe86690126080411e81e518b92bf68938c0492273334489919895ef37ec47480750375244e57b85eb0bda179c37e891295ef2bdc3348c0495ef1e04376877f0c922bce35a8ab695ab44fc8cc4ad387160df41c88a6895a30e2c1be8320958b024c1204abd85f61b5255bca6514ce1802558c2fb0dda4632556c47b0d092aae17c8026955317245524aa7876e442c88e82fb0c012a960bb81ba866f0a8c19b81aa953f207c0d84a9d8b4e069a54dc14512a1247e39f891e951f0b545df4a878586291c1634a8587d61e3439f873914d344748798396949f0b4c16a8c18947f0f2451f4a4780e64ad251fc3c718e928ee1f59144946b0bec1cb4a3181ba06c2516c153035528a65a583651a850c9e45d832693d343f41fa49b7809610aa4dac5c50f61261e20b84ac93070b5462e4951882e145a446c3b7059a0b4c6028ca703ca22324a6c7c91ae51ee62e483ed0f71252e0a381a692471af4300491f8e72180248dd13f05cd228e34688a288ef093c23b49138f021dec331829e921716d40d84907879606c2478c4db2349239e35b847691bf0f241e38cad115a33ea46bc04920f923460a988cf8b6a06ba464c1450a2d23062ca938c91770e2c14648b585120a3412582e891671ca43998600914702c41364893899601e4089488f8552212c43b488d84960a1a221c3d51e6110e621c9290823b10f408e40e78072039a01bc443006d0b6622182d8910b110c7b648578c6a49da15dc4510575215621e9018817b013c05e46318c6249b2420c2d3145120ee1f39374907313c49c348338772471a417c3b7234d204622e8fb083bb00e40ee4187808e41ba030c061102104660c381188ec70b743b1482987521d5a20dc5bb0835135e1dd84d688d70eb4235445b8b8a116a22cc59908b11fde03490e88c2b114c950431b8b8e1852095c6250255038e18d80e28173189c05c47f380a247ea3f4c5a927151f662318fba8faf014490b47d587c2466c97387b48ec70fac35e820b22451d5e2c993a28e47164c43493a28d67459431f82848cf30eec0a28705064519de10392088cb716f49a14655873a0b541fa46178b224e321b2c59306c918561f480f30375182e37f8514898f0be426345d182e641e2088c1b11e2604421b3c4c50ad2175a04cc09900660d9a2bfc0d30361153e1f18fa28a3f17241f687b48a1b15942b784f78dfe4ba226cc16707ca0d4226bc6f90f4113561c5837b03ca0a1a263c2c3058e02748824487876e43b4190446b8b2a066222dc6bb0e561ec222cc47509ba12c222ac72d0ef5111603992008837166426e85d6872b1a748cb438d8d6a18021b2c0af03310cb61f08d04853f1cac9604217991e34141698ad884230fb4984418186ea0f1c0c083f484030f1c167824507ea0ddc0c0c32d054505660378229012904ae024828103f5047601886090c6a020c73587e70fca44d48de84130a762afa073c4ff062604ca071c11d26b902e602790268103193495a40638b3e11d40b840578c42498a01bc06905b100d602b8dad010218bc01a8055088e00dc935803700ae36b40208035088e015404085ef0bca0004304860b0c0e368c6ca8db904f2203435182231b3e12846cb81590c9241546de403780ae11146d64035810217bc2f285f30be215fc2ba80b9006a477426440358172362c0318d9f0afe15d46cb9051099202042f785e500ae36b402086491b7a03a441c913522c600d458086a3042e00da05cc08111ae00a42f785e50c5e015c6d6804101c6368c10b80b90256231c3519135053d038e6cf808111ae015c000818d06fe0e340c7840322e6013c3598d8d063e0c345e887d5047902e66d68da3042e4bba040c08100ae111c6d6408180ae36b40408db50c6201040c68189031e038c6d4812b02b236e43038655118e23248b188a30172368c1fe862303023654073845b004e02ac4ac89c10d4612042558d87015a135a0c0c0571b5a06340c7917301cf015416c40b980ae36b431886070caa231c89a804101ce153c6ca8d870172106a095c0571b5a0004095804082b301043108db500ae36b46d481890aea15b42eb876f0ba24d1c69c8d7316aa231c464847122c6228c01a8c5d02b21a946a486f7016610ac0258d8682b3120425584d9015a361a071c0571b5a02046da863100020104071812b84f200d44c18d94817300a402680b881c701040408db502b2015c6d68201226a00dc35186770d4a1e4c47191630c62360c1ca857f031a06040c48575070e15ec0c58365118a46f409591530ede11543048f391b1a27446ca81cb007a021c46082110826078c1d182f30b1a13d427b830301c6361c12e80b31fb6121c5b085b707b2223a22ac0571b5a01040408db5040244d401b916302b21a8c1b288c5237a18c46d184590d66013c6c691b31b3d04ae02b8dad1b721da402b8dad1b72181c02080370c6204ac6d1845508b2116e014804f03c60c4c6c644598156249c92a8d9100e2362a095cdb90c0e06340c4856d0af6100c27d8f3924c214443738d8d005204aa22acda31b2a1acc90b9351060613d43734037894200da1b2c057268e36b2100c0571b5a231c9a3415980ae36b431880410c4618943108da31b2a36e407388c725dd039e01e92cc8173147c6c6408180ae36b40408dbd0c66010433d80010aea)))) (q (q (ReplayFast.packedGroup 6 0x15a434380ad15ee2064423826d04d6090c0eb8325064204dc0a0838301e2029c01382b91809270e0398d850b4a23a2487c8e90b4220cc26b8c5d16aa329c34380ad176a2bda474c3bb268a20ca446c39f073a2c1a098c8e9059a36140398afd180a22345328a6704961a64349869d222220cc37c8bbb105e47e41c182fb121e04c2474cd8507761e2c03983cd11d21be488b87a316aa35242b2839f06ca204c40a881f11f621e41fa89c3174616dc518893f035e329c069824b187a33d419a8c050f5a20bc16e86ab07060b1a4e1ca6714ca2eec60281e5105e0c941c182f901de2a92487d1dd058123a6419807291ab2c9c1cf8b62917736345aa48338f8635ca341c6ff028a0c9233cc6ab0f5918461db88bb063d13e634387a08573082404482cb0ce208f2039c073227e35da15bc6710f010606397921d0f4501ce03981811b0a07de37c87e8830301cc6c286f9077606045ad8cad03ee318405684d70f461a1c5da88e883ef29cc53886f91812135c41786990d260bec300865f0f0106066c283bb00e61be40c08d3309ae1e8c2b2856d0b4a07dc15b8137028207243db83ed155219ec88e890f01dd0ade19283230c4a0e0c4e186a283ef361403984d70d321a4c0e487b70a3e19243928ab681d71bf40f6832480e7060469980eb03120ee409e807305ee20cc18f8629039e0adc1f188ad072e094415c85a90cf2069c02481f70cee05ac0b78161004e29ac529853b14b90ae617b8189077234cc1f18397115a04f418f88330c5235ec5378a8506a6081c15c8b3a856f01cc17b80eb027a0ee418f8189030234cc6ba85a9034e06f40548b25269a1a1c1408fe5072e0f9c6bc8cad18c24e0c42288790ee61952039cd77227e01ca12bc253155901ce6538d87147e03ac09e8d85037a0ee42d481a701524d343438683056e0b9c3f48afd01ba3f0c27c920704ae01cc03581cf03ea35dc53385c508ea1a44253823f0c224e4a341cd8501d64d3409e81bd077216a40d3827d0502361c6538afd1746037427ccfc3240e01cc035823718090ade5bb8b6b0caa23549c140eb830234cc27c80eb19d635dc17b83bb03920f8c0c5816709b20e5c15b821081d713e40c08d331b0a276c6bb82f7077607241f3818b02ce1edc1cb82110d0603aa4edc1811a6613e46c28d7707760bdc1f389db12ae25543f88397049e072417b816709b21edc28f82110c9a11e49c9882e93b72bf40e4839f07ce0eec17b818b02ce13643db851f0b9244741cb821103fa19343558683048611e446f81e5105e160c18f9393024e276c0cb83c916820a9246fd10f232521a69118a870c9a0b0a27ccce511be060467284f919d6155c4c1913f19f62d6c6308d5d078e0e7c1fa91130c2d1d8e0938145032e064c2c880ad18a913e667281811a6636144348c05111a35dc53387630d261a641f584f9154d21a667288df10d22d5246fd13f19f60d846bc4869876e06046998ce51b0a0e5427c913f073e353446f88689b1b0e7c67a8d49078e21a643483649b0b06046ba4ce59b0a060457e8a3f1aea2d541cf8ce5102a21e46c383f499cb155c57bcc5d0c2e356a474c5a50b4233923dcc8e915ee1ee26c2cd8516a9362e05790f69b0b0edc0c08d75072a36146c3ccf506c235ca6c2c39f15fa28fc1fa88791b0720546a1c3651a9134ce3c6878b1af534be89f8cfa99d744fc6bd4ce987ea19541cf8b0699cb0e7c51483650c2e313265fc39f06c932462c8819898a705d40bf4ad58cd21e020c0c1810f262b52263c16d0a6104d62678405092904c61c1838b098d001609a8005026131462b385770965310e13481d7064931060b4831a987f124485e4c3d8fe222b20c0c79303024662615c0d31fdd307e3c8824f072d2efe1db81f10dfa0c8219bc185103e212c19b80d0946316dc518416582ca408254ec06b0129060654e818095e71cbc962418183020b9c57e83a1147e2bcc4a68ca719ea2e8c62e8913030a091461e8c2b027a307c410884d16021cb45df4c1f87721e0c422880311460bb460f8d48987b0e843c18813102a1f8c425887904012bce0c082e707da17244a687b70a3e2ac457b8649180a2bcc0f68665047130ae62e88c116a92a761f385c526c62532489c913194d03160628a9c830317143c983030302253422d8c3d027a30ac35a91950d2a138c8784c2b876e309c6158ab6987b07243db86bb0d6a0fb41db818b0f1a44744a68c3d026e05045548a6701dd30f66138ab1156d30ae17d86ed0645309e0f886fd0649307e18f85a703ae4dbc0d347e18fc22092581c6870f2d03be0778b0298331f246544c1583ca08e25e1c3d503612efe1e780dd03560a8c19c8331214d03c6078925c977b063417c910a977707bc0a0832496770bdc0c483b9027a20cc18f8629150a07dc8c5804916752ee606e83d512152ed69c18b8f908e20625c1c0d304212d8e593836519d52d2e58983651921095e903800d240903ae0758256843b01d410e4b419096204a59dc565034d2ce60b3831a930f167c4c3418183022532592c3c907962dda489c0dd1745060656a8ccd2332244c0c04b0381d6009a474d1ff11d201cc1084b01994e2e8c67a8d6701ba28b257ec2d3194d06063898a3f0f6e0e843c18ca7174633d4169818501ba2bf438a872d1ace16d40a981b1104a208c40f8827109e) (q (ReplayFast.packedGroup 6 0x21e449186651dea3df46898eef0f013df61e3865482bf057c1734ed593060a441738c5d052202b47c48fe7072e0bb476a8cf49eef252c8cc4f6d9026205c068885b26d1096e12d80d09eb7204c40c80d1108e0c121bac04327110c161ba830504d13cc642e80d104860c6c079814b058207f419d4f278e2a0cf2734c2431cd10aae31282aa86870d0c1604f118496446c14380491e1f187c0fc4a3b8d8228ea155c04303f10a9e1558373054d3c2639a816f0a613c1602481f89e030a2c12188029dfb187c1444ef982de16fc92c487b90f6220277ac12f26f13bbe37d86eb12453bae30d8710948f191c523487b90f60fd2773c6fb0f0123ae1d28591025e065a468c3d111a1057e1f488eb0f6e147c15a86d10422057c1804ee38c8a1d3a76fc12106013b6e0289052862b205c42d83149db3054c2da833f257606ba76ac245075623041e787831c093b3e89483169d8f01cc6664ec38df6180275ac5790ae614b247cc595075a23e42354eb185160a1c0248aa09d5b02540bf46e78042004c06446e38dce176c37149238d6e248a675c67d099101ce0398cea9d531dbc7ca4ea59f0a0cc47b74e9ba23a03cc2e3910f1d3629a2750c023002a031a74dce6d1cdd3a462db83d9035d24fe1ec893e9d1b034c26448eb83161e3447587b69d1336ec3ca8db29d0b172407986c11879399e1e383f480e7399c03982e118091ee62df87b89307260c68f4a8f951e2f7a740c417228539e612893709cef11ec0b84e75a142416c1338f889ce703c41609371269539c631286a09cdf082c1624e6d8d721afc3004e6981e60c6c72a80750581399e67580731b7b0ebc6de4a358f1e28d272cc04700920c9272ac2c70582192c95a4e4b87764d12723c2b91a3d38de2cf9170983330646554e33a23a38b2672c4cb177532b66568ce501ee03fc7c54e2d8b5206249a68dc90cf61eda6e9c5a5232e1a446e44c8382962e0a60ccc191905310e2788580921f0f944874ba787ce4d8a253c31f0c520c8a039c4a700e6129c68f4a4f86ee28c22d5ca4f0b56320a253c1c3094d2e3e8d18c7486ef209c1bb4a2184720904037914c92af1aac9b344a7894e2d522d5c2d305a230d2253c4a7194e16ac1dd89570aae1e843d186870b4a31741d480ad05a2091472389c3971e09b23b1c1fd06a516ae5aa89c30306255c25385ab1a46320c61a87830756230405682d1048a204c40c884704d2075c1928141026e1d8c19083791442288c6e94aa78e5e0d523b1c2ed05ee03441e78cdc8b5706fc2538ca71c32310c1f083af12ae38b41228aa70ec60bdc70f8ba701ba16aa70fce331745310e65381bf1c3d1d8e05683a9094e204c421876318852a9e05683a9094e0c8419181d71c2e1d8a4bbcdeb1a3d255e4ab8cea91d30bdc47445c3847a19a469c41738b8605cc0dd4957837e38dc7168ca71c96255c4ba89771c7d255e1f0824505a21c141d780dd0b562a9c4aa89571c7d2a9e4218813075202b4723826d0d0e465a2d5c3d5103e212c0d882a90b562a9a725cca70e0a129c5d48ba316aa35dc5188821102a2bda723c3a90c2e28a271fcd9526c938de0df8e2d1746329c70f8d751c6e0bdc41d8b551c772304409881f1772359a71bc4a71c322d54719c3ab0f060f5406e82451182204c19b8cf49c5b129c62e4e25a31e020a70fc4a71aea365e62e8ba917462d544608813103e365a70cc2d118b9385e5c782689c2b1c543bf4e1382ee0c7a47cc81d11f1383e1f083fa97530f541eb8ba89c1b1dfc3844e058306206a700c5790ad6144a6fcc81307ae207c5184ded815a3d7a6f5c8331aed379e12582dd050d365635a8d949ba7374c0e44de395ba044a648c39f1921377e903800d23f1376e87e8a309ba705dc699421380d601bc160416b82d6084a6e4c78b0a3e1edc2e4864911bd129e67583b7180a0b8c2538dbd87ba0fea6dcc17d046d36d686e83fa9b6310ac9a8804b050936a61ee82df07f50a8684182a12145367e2e291530f6a1ad448f4d958d764e4a381c3b70e061a643d04d8d815e0652040c53100de0202592c3ad06c91bb61d69108894f2c941ed838507060edc6c68d95180a0794888882f050e0c7c31081e51b3e1a5425384ab02fa09042348647229a19ac376821a9b3f4b3c00b914d02fa191c1204d9b89de1c9c3768abc9b2b363459283831b2a30126cbca311aed36561db81e5046e36460be831e9b1b0fdc5924d878c9a1dfa6c2c6c1059535ee1db813d018935e617b835091f323e43cb4d4d82f608da699c0ef1fdd2c965928ceb9386347a592cb25076e0fea672cf271ebe04147e34cad9e4e3c7407d8f3e987b11d42644c098afa13225ddc5bf097d2dde1c5828496d71aac9b24b6388d62b740854b5b8e2a1dea592cb2518092d062e2845b071a454a59dc2fb06412c964e182e31a3d2ab6332878095530bdc3978352954f1aac8a94aa58cd208f2542c64924e21d1a539c03f050929be38a87ac94d70b1c160864b14bb01bc95a4a53a5760d024edc241047201bc90049c387e201ca4a6c2b912971cbc28f490f8e6a23a60b98354911b168c4a547b9a4ea14b215cc94d1ae904c62e483ed0f71029e3db8aa90d56034c1544073814e36142d488e900e5029e0988983026222346c283bb00e6243c4e180cd106623a42ab84d718ba29945338b550df2) (ReplayFast.packedGroup 6 0x235634386d70f2d0c1e47983a50b2a44241838311160521c65d48ba31462208c4308cf51ace0bbc84b484d9752204c40f884c86830d040e44173980a06fc4bb8ca710e205cc05388d5077e0e540398ccd04db0b4c13648ff902a23aa136c26d19e921c60df8d1e82e705cc6bb45b3877e0e52241d11311d505ce05388d5077e22ec1ca85b3037e0f943c5818b223a237468f816707ca120c5338173121e45fc47f838b05fa08b411380ef02fe011c14245b3814e0b340df88d5077e0e5445d8d1f02ce0834241c073199a0e6c5aa8d491ab6359c0c18593015e0d9409788131032205c40088a5090508368bf88ff041a45f2241c1670f0a0f942d984e710e23fbc069810f099e120c69c8af98a061b5c56a4a8f82ce3fba50fc1cf03a208e2183c183074e2054235910901520c1c780490189723fba47fc7350efd237657e8d1e91ab06fc8cc48bb8b42237242fc6d70f411fde0978ece86830ec41718b1282bf00fc06441238bca1b0a053c0a7227e048c053815f170607246308c3500e6308459c8c2d1eee260c1e6807318422c1c1d2878b07ea21dc43c885d102a0d944758c4d18aa062c18d80630296316438e8880867f0d741b08cce86130d8c67b4123970607240918af917062f7c5478073179e029c1f482eb19f22f541e3835d0caa21e473483088247048c5aa42c786ba3df2094c12d053d048e5c180a71a46048c4c18d1f00e63334094826d86ba22ea094c073196a235440a887904da34ba091cb8303922e0c053812902be348c039913f12ee0c6c0c5878b0b4a11d42e3858102460fa40799397221e04b419f8e6d06020b1c1be8e9a867f1ba4367877a82532e0c0e48129014e2e0c89f89768253348c094426d879a09b2094c0a7227e04a2096c5a5164d04a65c180a707d20b340af80730b8e0c6c0798c410296352c0948cfb19a634941ae83c70caa21dc43c885d102a220430b87151a863572094c073199a1e145c180a702520f3458e824305961aac096826d99d2091e1ae8cf4825b0f3443b887911f620549c685550f5a33d438e8d6682531e1405683a90522287c66e8d1b05de0f4c38e85b310be0cfc1a0826d0486091c16586ab0f5a23fc40a8193025204b43fb426d815a060c136485f90be218418489010486344e68987ac9a970ac461e437584720dd411f4d438dee1dea691cb8319f20722689c6ab059533e659c80a699a3059c1084c758e66173262fc6c90e8d2e0e053815f076a2cbc6024b578b421e8a08cc12902312cbe1ee9132842b085416540a7814e31722d5c3b50f45029e05385ab03912c76056818316392c9e34b86f50f3d17362d291970f461a4434b85cc963b317c43c865504db2bdc1364b1387b60fea2d5cb130b562d52589ce19194d16ae0398ccd194e029c58983e10b8a454c35589130b560f545d14b139aee09140538ba906122084426ca311745029e0538c5c90931bdc3c048058dee1e7a2d5c245061220120d1c5050f3d029e0df85ab00e60b9c0d180a7163a2c4c597884906c60d745ab894b164d212659783c9048a01cc58e83a31d323a7432a887710f2212c06882ef164e059c5c18f84814f01cc66680a7194d1f8e1fa855986c60d74654894b18e90c26056881518be15649c640a7834606fc17385ab014d09b605683a903064e340c98559113d029e05383c91a3d029e28f87150f6e1aac12280ad0752060c053938d0326156462f884d10be21e415480d30422052c0b3889f07ea441c66e40a7848a0fb440988191096211c053826919f20c341848e9d01a1068e0398ccd037e057c5aa8ca7015a060c17385ab048a212466885a50fc609b40d18dd515ee3e22136c849048a02b40c183a3271a064c2ac8c5f10f209b444fc30d060e227c134426d9092195468f41a3815a060c1d1807310322054423887904da09a4343879f12ee1bdc0d18cf9025e0c3432a8d1299f33fd47138af68347011c7f481a299a3212412280ad03060e8c0668dd51f12350c57bc3a31eb521261e483d71a491f8e12280ad074616ac2d291970f461a1c13688490fc62bdc37b89768eaf0bbc40d8756995716843874c5f8752060c40a88451006064c184826882bf057c6ba47f780d24bec3fb415f82be2d525acc669047d216e0a586799956153a0afcc5d02be30145ac8679227e329c1688e1e8cf3365c5d19199194e0b841ee83fb06fa33d442d83d11182204c47d881f1aee16dc49f81af01a60cd433c82c690b72304409881f11a2359c2df8ec705de205c42d83ad1dea35dc62f814b07a2217440f893f01a6356c1608f2724b1317e1e8885d103e0cec0d581fd01a60b025acc15f18be2d62655c38b0ced317e8d18c5f227e329a579c3e715e5317e71d8ba296b32304409815f180a365c5d18ca723320f8c40f82e107f60dec1be86770a9e052c06981ad127e16d40b78d6a82bf057c62f81bf1a462d648cc82b905aa0ea40c1807319a2252c67c82ef06ba0f1c7be872310ee21e46a58815271a156406882451d0a32aa7c2c24507920a8c40181fd05da13627bbcc2d06ba30d276ac2fd0ced057e0df8c0502be2d52750c2b505cd057e723815f1d8d0f0e27684eb0601057e7bb80730786062c8cc83ed0f6e147c392815f1d4233d41ae8d1e9d431e3488e89831daa329c67a8c5d05de0eb405688c11f12205c40a8ea110b6))) (q (ReplayFast.packedGroup 6 0x3eac03a894d22990dc60858b55184217143d880a7048e2e8c4898ad30d6a1aac22d8aad19ea329c1e78a6700e61dfc332837096ab3084123810b014e2e8c397872d19ea01cc38a8b5497470ecc7074247821644fc1234b5597462d52580cfd9186a3f32442c4531fa5091e1238c2112250e564ba80dd13b1091e4428c4d02161dfc32f8665048e170435a8c19156d091e610839515a633d465383cf189a1aac039824686e3180462a8531048f2c04412881f109e21dc1548371048d315660c81a4848f347c12383f4960333d465383cf16012e8e5d181531acd069657e81a4989b042c44289b4986b0ccc7e04885872a0b9c56980a702161c943958885077a2bb43f4934d0d26082c10d877704f205f4900823c910b042c3968ad3184233d46b3888502a62e8a442c39515a633d438a80731109082e1de85a904164d32616c3ed03121e341e08e32984306f40534b5599ea221668f8d7507422d521a3d03d1ee24104442903e82430d1c0904b559a3e33341a0c3c706812a8655081f90c4a1e8257ec01f003203d257bc21b004603d2576c6990dea1e82569caf30215299611c8237012619aa51fc30f061a3ff2518c18b0f1a44746e94a058ede4182090c121130507ae0f5808d046d260e3688300913f0bbc449c3d11db1210e0c1818515d91f8e2b392208bc3058476a45c38dfe4bda0cdc18315ee227c0cd40c5877a03122acc177034d0dd606e8110867b0f5c518410b8216301218bc3b5162509ae17787f6841b0ed445d410b821637ac51f420b84fa069a0ebc39b062d042e6bb8a3f00e6042c12380a70bc2042c1068a3f03ae1fa437486f5078222ec9a683f119ea356c13589830b66092c3498db11a922adc32f820b047e024c69c84e316a909ae0398ccd05de0e6c5338a650fd21ba437a83cd07ea21dc40f885d037a2e8c49f8e6d01a6428c16287ab0679075e3f486e90dea1b5c16e82cd078216a41e6807314ca33345338cf518ba0e6c177865510ee21e443e881f10b2200418b8127034e02a40de8ba30b6e24fc0d78e6d01a6052c0bf88930985042e10680a70bc21fa437486f507c606243c583c1223a4d340398a67140a042c61083e3040e1f8c1ba8ad30ce20b0a085cd490d0e0f8c10382cd05ba317435180b10cf6094c16580d3037a2e8c49f8821104a2114400826b021e042c0eb84cf00f2170a106ca3f00e6083412380a7147e2bf41e680730ab23332123c2471999083651f83f1014e178410687e90dd21bd49a68a6714ca329c4218c218d262adc459894c908729949a686870fd21bd41e083cd00e61f8c62e85cd1a9202c49c18843103e28c40de8ba28ab306f41cd8ca71746376c1fa420da69a1fa41e085a90f160624173827904ea09f40d3817d02ee156410685cf26fd15660bb85590efd306639384ef0a552f7e2d18170971f0a4c19d4b55899e101485e4b4b848a0e8c4014b07874e1e5a51fc3951a3d28161e085cd18ea253632f877e910316fc264487b8182069a3f1c65f041e08fc11c804303f517861ca91988ab308ac1ab43958386029a061c1e701850ae61df85e084870d744f44173877e0e5a053c173227e301458381c91d8e029c0b98b070486347c1df8afd129a28fc15c83790b921ed438a82c9073233d41a085231acd0d061ae887a8487090c5aa426d83d208e2121cb07039222045838173014e01cc1218ccd073e09b41a08b4b102a21e42ac839f163a0e542d08ca919321b743fb853b05de2e3c64f434185a60f24136839f00e62c742d08341102a21e41fa87e3140a0c223f1c39f07920b4c40a887907ea0d8c4a58d7284db0e7c1368b4b102a21e460c8395929628fc57e87e284db253413642439d8e329c0b98881072a01cc1698a3f073e33d45c1887710f2212c42e881511d6090c6ad4395910205cc053894b072a0ae25eac2850cf62f3e312869e8fef0e943fb4ba981a633423fbc7f711d52ab6010801b01e9281651f83a507da1e340c5911d0a3e22ec3928341102a21e41fa835d140a2d0437a8aac963b0fb43c6818b223a2c7489b4881960e347a1e1c72d24b1090e2cf83cf0b920fb40c5878d0f6e147c35587151102052c10880d30552090c1cb83c323852e0e1ae83f4964f1b044384b1d8d263722583cc0502e6029c581c3b105c6383a514c3cf2101288e3a092588187030c142417382e635da426c3a511d644a477a46d38da613c4180433f9d621e820b9cc05109a05cc0e44309861232e419f8cb48613288c19f8308944734841af8cdc90e30b7410383e3224505ce053884d02e60efc8cc40f387d203cc9cb417382e621344bb4173814e05cc4268b5516720fa40c582dd0f0a092c039818323321e2c45d8395072e4474438828503ce333467a83a506820f4c511881290e3466459c807310e1288e17683e906363cc4090835d144639ca438c18b07d2092c3c58397072a21c4180890f803e004406448718dd21b443bd484d82e6029c1d88b2e860f1b346554173980a35dc5aa8ca7060e05cc053884d175228c4410881500e616cc6a48365074a3332426c17317450d061d288eb14510c1e6bb8ec702e6029c653834103922d541d2830717522e8c5188d8310410c1e17183b107f60e1442688eb1ab6167c6ba88eb1ab62ea45d18a31104223cc1d287850b2a11ac88483070152049c438828b21fe) (q (ReplayFast.packedGroup 6 0x1b0a734ce69033e4bbc7704e699d063a5c3af89ba9cb31e443c781cf07fa18ac300864920524ab47664e339c6640a47644e3b8ee226ea719d1791f521dd473f4e2d9da610fc6d74e278c12181c76e4e1fa4f213849a840618c82018488180869c3301bc0218225012937ae3138cfa9bb718dc32b443580ce149c21a413b8eee04ea14dc3cb07360bbc1fa829b10ed0d0e1c583429ba719cc68f86450cdd37261dd859b268935ae1f087b490cb11d48b448638062183c209453386620da44318865117e14ca432c86510c6238c45f8d6a93cf0cc44f34db5a35a48a26cbc98b131a0d744c44d8d865622fc9144d8384ee1fca469c46511a535de32091e49aeb10ec85e4d6b8dca177c0324d21807a13ec1878d21263935a68de84349abb0c3c86c4d1f8cca198c5f587770c3e199468f86630c3235a46ae8d7517c235ac60085391aed35ae3968d6a9aef1a0c5fe4d758cca2f44331866517d6360c3bb861d0a2e198c30c86651a3e35a46ae8be11aee35d45eb835d0f2a4304229817d1e8935d63328d1f17c21ddc33186191ad235d46ae4d778cca347c5f087770cc618646b48d5d1aee0d746ba8bd69aef18743bb8d769b071ddc33186190c3a199468f8d691aba2f845fe86df1aea2f5c1ae8d778876430a6bac72f1ad71efc6074d698d9a1e7c2cd8beb17fa150c6024d5d8cca3032241c48307e9356e21d906a9a9715dc2b485109a73315c3468d449a6316e48974d2f8b2e14442b7c56f0bad13366978ad9099a2b6a697c4d309a234c2692c7bd1ac5329e1d78ca707f5348e1d88db49a3f347c3328663038e2fac602853d18021cb43de8c0e9a43478c3714d1f8cca1ddc30c8d031819345e2cc92730bad340e1da87a099f7165c87f4cf98dda47540d74cf785ee4bda3d9c3eb0f6533a632e846699bb172c4294cd3874a065a576c3c11c5928b62c98d8c90671f14419411d80ba04721d6c39f0759239e1df8aec90a30f44516425384a6239a35cc0ed1cf1095e35c825687230e44000868706fe0a2a017c02f00b1080642882008e470ea43914c6f87a631ba668c3cd07920f1c63e4ccf875206625b3c5af0b622d9a1d6c3a90759314e008800d18a530964148c2485f304dc17c4cb98c4e10aa549c5af0b622a4a5e1c0dd178532d665680fd01f204047914cab8b7e14b2083c109020e3c6a518c56f146126de25589b6995309543424327864e1092547c3e5151d329e1c18379064105560aa84c8993f007c00880ca98ab073c62a4c998b521e9a63ace5923f130e62b9857d097d0eb61d68c38911b0ee44464c618b1623f262cc39f033131560e982868b0b161c2c28d08989b39649024c3f8d0e000217cc4f105f12e86130825f1f3d2e6e30e928c864f01441934b97973614fc2a28b9697372e6c29b8ba0986b260416a898c952f159454b4c21839e074411e4bc58ed639aa5aac1cf16a92ede21380130c012da64688a1c865f2da44148aea85f30be419744158bca10525d9c045084d2e96007800d01e92e8e61f90c896ab074411b4aff8c46108a4dbc623136d2bde0218a9c95a71e3417b93249557050409b80ee864f0edc025804f064d135626a882e890f07c430d848695333a947c44a21815e2bfa48dc91b14412a5688e8aab072d28865e28a95176d246e510891a952f15a425f45498a92345c2a18d068c7718ec83b45498a9215146814a9585a22a62518c5770991246e48d8a9694430b541698bb292370b3c54a49138bfa17cc3a548dd8ace1b5242ec8eb100b4754468429b87aa061414d47f78dd63b0a3eac3ed14611cfe2d085c5232a1e7c89b87a506f21aec8a946cd8b422012094c45b0b8a04a434891948253173409483790f6912ee0c1812f1eda23aa1cac7e9267a4d321b8c6210d450d1e2d087a50f450c56097831511d50cee8e0864324210c2636e87f68537207c42e80d103560a6c19d420b814e2b8a085c2ef1695029e602807580ea0b34053810b227e2e8c46e40fb87660fea03ac073184201d407d83950416029c1b887e9269a18840c4810b0b8a16a489f8309068e1ec435a86bb097630844898fc2897712ec8da821a868f18842d483c10d921c3c09f81a70256276c322866b14ca024c8ff817e8417042c2e280a703121e341f387b522a61cfc35a8371078216a488e88de81f701cc1b8807502160e5448d913f014e1fa49a6862107820624085878d05ce16cc105827d04ea1f5405c817702fa1c3c9c886cd072e0f9c18480a70fd21b2c9a686210b5230840c4810b0b8a1ec48da852f097612d4234866b068e3aa412380fb21990d1e5d28d6919ee054c1a3491b872a029c1b887e9269a188403a810b0d921c3c48d87d5827e082a1cac37102160f84962810b014e06242d4934d0fd218843c683c107c2447436485c50f1a443c3ea438d8c521c2a1b8c075014e070c7234345a2ee0d12123c7730ede3f3a10dcaad15ee180203ac10b227e01d4039810b014e091c2d487e9269a1bd4374821b15a61dfc08580a7031230841c682470f1a197c51083950b8a0dc2510c0a70312042c3c68fc31f9617143d8910f0d6a23643008fbf0666280a1c6c78d155a171422d83718f62443c1c6421b8dd21bd42d483c10e5e1cac3bb8a210256069c0be89d1047e1a4c10d920080eb091c610891316aa2b4c67a83711f863f2c19983351f7e) (ReplayFast.packedGroup 6 0x19a451e44358f1e1e343a2816f0e8d105696a8d7685b31e3c3c68e830c820b6477084150e8a1d1c28e832b1cb248a49258abe882b3a8c1c083890cd20fec72c894285b30b6474140e9806e041411281cf1b5e08c430f80e91c121052074cd990c8201a46ce839307121e341c7865f0c8a190c1a98dbf058636dc0748333052e20fc509889720e510566cc87910f1e180420a8dbf1cb21904034878f0f1a10d43a2886d0e8d10d66ce8381071219a41fd8942882b366416cc389071e1c5419983531411080e3ad8a0c806f04141128037040636646d38e3b087a01a49484203806e0894328823f0406017442a844b0c6a0b641b6c44b00ba4a4216cd26d097a3b5a101c771020900de0828775020a0894328823f040600dc16c836d0c0a181c25e8f0a86db00ac7354037806e143c1b642d9844a194411f82d91c121e2c30286071bde3c2c13b84ab08290b6608282250ca208fc101803705b2112c98a8dda85b3112c02e8e09086a00ac6e782770fae274474a860711b623148de92271d2e1924749925505b2380c74384a3189910d62928e6b04f2181c4e88e94806f00dc7118775005a12f42924037889601747048651044a146c23792df089600b421a8e310c7e067c71c8e430c0a192401b8e3c8a37112c70480510a3600b421a82770946067c9028e431bee19243628e3c86db112c02e8e090c5e18ac0288651044a1e3c3c5842b24f21c24388846f0ea20c0c0f2831d0946128421a852501063ed43f5829110ce0db417345259d1e1814735451b88964b8221ac02b005a371a101c225020a36642238775262d04160828ebb1c1208946d082031d8208c432286431d3e3b34306883f112e489a101c2251b4239fc02d844b25222cf2082ce7f020a3b0430482251b4210fc320805b249104161128da1087e39fc1188e9f0406190c08242039d3e39fc04881059f523b22048c7910f1a1b0c14887de80fb10d403e8e7f1c9e08946d082311d82117402d9291044a36841188ec108ba18dc3c7878b11b63b2c04881e504f20e34762875124d902464e88e2b005a024203ec43504620894101851b0a4a3a2c02d91eb107e0d6403e8ed3006238b4041407d84623a2c8f5883f06b21c54704807d0fae0c0c3b088ee80fb08c4745805b04ee3794015807d01ee04147088ee50972193a292c203086a146c25e85250c0a176c7474525889618cc3af86530a4a016c47a4525919a0d6446285dd1c920cd4292924e897b1e443c584bc8bb7016c07488bf118a20fc1ac875f0c6623bc181844b11ea020c1a5926d0c0600a40fd827904ee37a228dc231044a36bc6cc8d93246a22fc462883d11620ccc3af86370ca6176c2928720897b09e47384203886a08c41c7838906a208944d68e091cb212f43c7878d1402146c6d78d991b7e369c19887470c121d44101451b9402146c4fc4a018f1e1e3472b8e5f1ca218d43a787470a3a1d4421992671375146e198851b0f1e1e3441e883f06520d6492780830a3a00c43a78ee093f31e3c3c68e8b1d2e3a0c3a3860900621d4473549ad844a12f421a82310c5e27e47458d991c92112c4d6844b0696020c6e7802d04ee388c4e88e95257e266e4cd88c493f318bc11284bd086a08c44fc86491e0636fc72f844b264620fc45f8359118a0d2c04192bf1be600b478c827713a2390a4fcc225097a10d4118838f07120d443c6864f13f20cc46c98e5708963ad43a49291140127e62b985790a5a1e343a4862f24de22fc4628231044a27e45004a37888e36ba500c7511b26395c72d844b22f127e62918cf2886b0e3c1c48351044a0e4c2b9878b0f1a15e40e7823f0c3e38cc4fc862f0cbe190c1618535086a3b3474b8eb71cbe3c5c198829718f231ec3dd8c7c886b12f41c4838f06a228041c98389058610d472483350a4e33ca21ac78d01d20ccc41f8897086a396c50982971c99284e63c8c730e2e31f2500c39307120b0c1c783511d3e39fc7278ec90672149c6ff49f9839e0e3c1c48351044a08fc30f8e330f221e3c7048601071e0e241a88e5913f219a45008da11cfe393c51b8eba940315cc2bc85351426392474b8521066a2802509ce590ae615e429a8a13033e397a509c78d0662284c5008a0d0e2e36fc7708a37806202424fcc5730af214d41c7838906a21e344fc8a3714821c747668e970662397a72cc43b0892369a719c7910f1e15cc3c686450e9e4e74300460d9cfe3b247199264844b0894223860c9bff0a5c63948578eba1dd4766422582f608cc1128e8b1d82395c320817d1bfe38d2306c233044a215c30688bf1d823a2c28d817b1cad215e30691bd117e08bc1128389071e215c0bd83511cb218dc493878f0ae61e342bc8e4f033e397c29680690e9e49943248e5a9cb308940bd860d237a392431a89269c6701a473f488380d23a1a42bd3131cf518361178233118a183475590291d3d1836462822f044a08cc42b8ec11d16067c1198225045e231442b8e8b11061f7c1198f03044a3a2c760822f0f221e3c1c08389039e0a5c14a8efb1c22192425c8ee507f6382476984671286180431286291dee183477f4e098f221e3c0e783fd0c561802306c60d09f6122c206485787260e247198e591c120a4416087df1d06182442b84b91d0d382631a8e691cfe3aec30488571d7a12e492b8e089cd31e443c68e690c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496a08ecedd0af215ac288803700520e041c78be708da05e471782771d7503a610c811d0c6a00dc07484fb09fa3b2c6dd8e410eea05e48d8899b1cb903a610c8e270af215ac288863500aa00dc01483810f160e3c5f3899517fe11b4021827b02f20c8c0fc8bcd0c4a03a476591511c8103a631a88db0ed21b6446388c51e721f4489a80e91c7109ee31a85730af214b45fd85231c9e1dd48af88548433015401b80290ae615ac2bc8ed30432144477f84fb17ce11b413d81790a5a395c2918bfa84f73b0477f8381071e38d413bc32306222f3210cc0551da600dc014935b0376380471a84fd17ce086423641bb8c5206ea10cc7511da638d427e817b1cae148c82b85d90431089e290912b083908968de87910f1e263c300864d23ce3a0a102cbef17ce1b7c5e540558236081402a82250ae615e438a852b005214849138891226a089c13b86151d7509de01482050ae6046c2bc87150a56089430f81bb0a423b2c113c7611805089630f80290f221e3c0e78224840b046c30f80290f221e3c0e78205044b1974111c9a30c01081601b82050f1e15cc3c685791dc2191487c80bd1d05081630f8029256e15e42b5861f037614440148f19040713ec5fe41bb80521e3c3c5935b1c021c220dccd3d0f7e341208dc03700522faa02ac02900aa119457b81b880ab187c08d8055097a136c6ce861f006e00a41c98389261a461c6db8d9905860a5c647411b8376046c6d941bb8c3e00a42be857308ca4c3457b84c8837315cc014861f261a302208dc61f005215cc2b585791b4e183c08d8dbb037219b432285110a5636fc27d87530a4235620dccdbb1b4e187c3c8878f0ad61e2c2bc81cf16b636fc32286010a223a2427d8a58832b1974300411b9b4e187c01b80290f1e1e2c9ad8d8f1c021c243a887771b7e148410c40558f221e2c34f403780aa10dc01b92791cb10416014857d0ad612bc0fa84ac806f041401b8029009a05147874105806e10dc014867300aa00a40428edb1cb102162b585790c1500de2238055006d01b6015916480ab111c042806b00da01bc02a810502363a2c72b819505223b043208331040a20f4194817d265e38d20cace571d1638441c4857303761e443c6838f0af20654361864906b63c0c29a8ec10a4e0ccc0dc8ac6832b15cc604411b810a01ac21b857d0ae6187c16d4105810a01ac2b9806d00de00a42be81050236190c264411b87120e4c1608e111d563a2c14a8e571d160e241c7836b1d810416042801d0f221e3c0e78e090c02187c21d8ed2810b00a40218437012900ae014857d0ad620346c184b0805300a41138225005636bc6d08635010a1dd432c88c5237a04146d38e090c9a36fc084c521085904160148225005602141138daf1b421dd42b58579080611b408286291b76144427d87811a690416112802b0052089c201846d010a088c0e78da11b5e1dd46ce87910f1e0e041c483fb07e6285c6838d870c0102160148227044a28dc015c4490052088c113811b1d563b0402e81051c121934781819511321fbc041802b1bca107404284f502124d442518ee4832b0414704862f2585041608280290446089c08d8eab1d820174769803101061f943f591bd10ce06549698efa832b01743c7878d0c9610c4217863d0a3a3c0c955874e820b00a4113811b00ba1d440ca862f0c7a38247818ed3020a00c428e87f9010506563a88029044e046c760805d032a18a43158eff1da61d540188276832b1d44014822702363b0402e81951da600c41018eff0eaa09de78181050a3a127a101c0310052089c3c8878f0f160e3438481e509ea020c3f3913510c6103c77b84810d4d065601482271d82382432687611e05046e225811b06da40a208dc02902363824326844b0c6a0174766875d1efd046e08e811b1dba112c31a805d0862226444b87ef119a020c1a59251005a377476b8e2f063a04aa08dc44b0c6a01749349296820b1e3c3c6864d0e8903a6344840c81231da476e407d903a065202dc7e506b246f44668d770cb214743a88748806f11246d74029844a01f4082803701d2024411f8e8b00521dfc22482771da638243248efb0406073c3c883fd0e6222cc02d827b0d8a3844038811b0d6109ee13d8e3484ef080c1128403006238b416c92c90fce44d42088ef70c1e09dc95389d11c6910463c8878b04f21a9c4e884811f4a38d216cc225080638b416c84bd1ded0b6677f861304060e041c7827705b205dc19142d98d0e3bfc201857d0ad615e40fd804d009238d428c8de509660c442808491198509de018805b04ee379424892370821080e02d82250f1e1e342f2862b1da600c47168641040649bc195874f0a3a12a2101c031245500a604880370052382474582251c5a080c05ec78f0f1a1d143a3851d06561052014c0e9006e02447458225047e01f43c682030c923bec01487490656112497140298a3a112425486c5005200c4015802d1c223b4c6f28e3500e209dc05e920e840700dc0488e8b020a0e241c783531e060ccc3ad8cfc812303a40828389071e08c4048865f0c8a19841a9844907020e241fd8d3b19ce0d846824091839e187c11880e9020a01f411287910f1e382430082d9087e10d404884ab0f1a080c53f871914ed080e1c7838906a6080a048ceb71d2e02447d48f16886b0b6421f84350957) (ReplayFast.packedGroup 6 0xae28992930a2900a633d81230d3d00262cd85aa800b15e42b98029006e0154704806b00a2016c75e800509ea4d440158ea7010a3b94004864d1de614ac0ca40099d0e220c0cf880f1de61924776400580a201ac75e80551c1200dc0028ee50c8a191c004400580a201ac75e80551c1200dc0028eed0c961924004c883083a3bca002c06b00a23af4014805b00aa3b6c1818037000a3a9c32c88cb10ce4a6a002c06b00a200a4036935b1c62016c02a8edb06061fcc12c80371b0620346f08ee90066181431888c7119a20dc40483590d1e001409980af0012045c03f8e5302f636aa036c05100d63af402a8e090c5e00dc77892bf00d6014401b80551c1200a476d830300b63bc430380b71dda0e041c783230ca218bc46388e30dca1b1c779864d1d0e415c2148e531d4e05e4237806c817b358c6b087bf1a2902de3258649110603a4779408580a2041402a405b80d6014402a8e091d7a1d843ba8ef30c8a3b92028c02900aa3b6c315878f0f1602dc9ad80510ea21c2402d80850179016e02a805108be02f2028c05b0052015476d80b70c560144084916e82371cc429541098f161e3437f8c0718261ef4608405b8052015476d80b71c3e1bfc6058029006e015405b935b09ba459422f84611c121dcc3c68e2b1d82368442b864d1cfe016c40840bd8ee61dbc76040b780aa02dc028862b22dd02de01480551db60e041c792f68123303c3de8c0c80d70154704806b0996192461c406b817a0244328805500523b6c2b9857921c601ac42b852b180501ae0488857017a00a402a8edb0ca2438c035803717da105c1028521016d02f62658c390ae601542bc8e090c9214ac048865100520474084811b26b602f43be8c0a823b00a45fe41098ae6015431585790a56024432880290f1e1e2c27f8e0d0211046e0ca8e428213065478c40e98d8e4a2c8f986e48123046c02a810908c600a40358ef7101a3aac2658e090c560ff401b87910f1e3b0404880e91d15042626580551c1200a476d803724f201b40a284f506060e041c783230dfe19cc7608eab1c6a0244745864d1e061d841134091833e3ea478186491df50216042867280b71f946c6805a80d7132c02a8e090c5e00dc2be8573023a080c0358daf0c0a12fc32584191b3101ae01480550fe61a1c1c9838101220a2c265810900aa38240148edb00a20ff42be8573071e15e40e784c10d7e01ac04e80f522e62aac0b28124840701542658105820a3822048c4cb00aa382408284cb0ae615ac2eb802900aa3b6c265802b26a2024437f878081230154265802b1c12042432480911ae62b940ddc4d11a9d024642b80911e05047603c811b89960154704811d023506562908c00823b190c084411b88de046a084c4cb187102f63b487751d9502463ad8ec080ab00dc0148beb023a024402a803700521e443c781cf0c3e042405e8ee10c8a088a084c7910f1e263c30081058c8630e205ec61f00521e443c781cf017a00a401b80910c3e1e343a88c0f258e1c6438b84151d0502f64d181951815024602a8105005202f40dd81090c3e02440938055006e00a41018e010f1e1e2c38487110ea21ddc1818ef31d7a13f41134203824e15ac2bc85191de214045fe41bb89162fca084c055006e00a42338bea817b015408287910f1602f45e78ee8817b02440938055006e00a43c8878f039e38040848629037613f45f389990179042604881271c02015401b80290212194423384fd17cd042604881271c020154082803700520424101850117ce119c10c82058f221e2c5e74109805212345f8850102123bfa074d1dd18710246014856b0af202449ad851101d1080e0148f0b03ea37ba074c0e901220154014935b04063bc2074c02901224d6c02a81050f221e2c074848b091a081430f869f0433187c01b80290f221e3c0e78f0b1bd2235c7578eb30c02191c3218e8f1f523c1a102c48d091600a49ad8037023a2f9c204840b02fa08146ec8def1bca36243b5805d087226ea102c02926b607d47628ef71e162f146d9411d80aa119a084cecb0052264c3c8878f07120e3c0e7861f0c02191c32283531d2a3c641998bd281d300a402a81050f162fdc3c68bf9132600dc5f287910f1e073c233861f0c0219743dd8bf4812338ac02a803700520e043c5838f039e380404886290c3e129c7208467040902463c8878f0ae615e4048852b1c8614843b0899d17d2300c05ecce90c01024605e852301223874320914f1c4502f670087910f1e15cc2bc80e90a5a453c71180bd1aee38d444b88cd069102f63c8878f0c8a180405e89990eee13ec72040e9933a2fa4300864508cd02463c7878d0a3a148c70e914f1c4601a421892e3112e0cac466874f0692191471a4055806e00a410c863501224d6c0dd875100aa46c479c88c5237a249c70e80e91c86453c8f38e2281d318d40844055812218a43c7802926b6086431a80370f2215cc2bc81cf1c5e3aec02a852d1ca2019c29189271156267444a8e830c020ca432692d1066a3b8202ac0910c5200a49ad81cf006e0154717817b08da369c02e92b90fca46f411292271dc1024610c863500aa00dc014878f0ad61e2c3c68579039e144471380e901223b7432b88c5119646f443389271ca2047427f8e2f02f211b46d38205244e2afc1818ee10a3a3aec11283690bca)) (q (ReplayFast.packedGroup 6 0x9aa32bc08d03ce08da329c7050e3d041e6568cb5020e3cac0818f6080eb112403a465184722602327c017001a032231fc5bf057918f609291650d0518ce3c1858f10dd18c666f87cb0f9233d467e85f983422ca466f863119e62e145648633177217e2319c821102a32fc20d8cec8c6316f43968d6b19be0684594851f170a0e7c16483eb18ee0f1456480dd03422ca420d853119da052c1b291d50355184e2918fde83fb281c28d84010c2633f20d0c1a10c622e120d0c1c319be071467a81a1140e18cc67f85a90782069c09f8cf10f8a1f343f4934d1a0233f431086e9227e18042e285dd18ee33cc0fe87b08c67070c66f81c50f9633d20d0c1c519ea070c66f81a10c5f1f2c67f41a1838a33d40548631170a070c66f8ac90b621f1468081a1185e44fc63b862f178506860e18cdf038a33d43e68cfd0f8a34040d08a0708b6146a318c1c519ea070c66f8a070f8a1f2c6808aed19fd18be0e18cdf038a33d4410884527061a1c3e5934d19fd184e1b18cb68c1f03740a581aa8c1b186c89c460b86da1ed2304c73d0e6e0daa303c5b11785181605689c3271d180639686e90bba17f62e087b08bf344fc63b43718b524d343f4851b06e117ae2cd84b389be1f4a153c3bb0f450a462de859b0f6a0db48a941fd8a6e33d42fc86c90b6a139c28e8291140e19243a781fd0dea17720fec5bb0d5631dc67f87770d921b5c0e38cdf15922f0c0fe88210bae20542ce85eb165223ac65b41fd89960e841ea81850b1e13d43c182d301ba2f0c0888821104a01e4479886f1002213c3cb8473021e0a9c34380a9091207f46768bd70b32138411e9279096517e629c8ce70b76137c54b85d68be71efc68045eb8b3233b42ce8b290dae281c2b485650dfa0a7c2f59153070a1a1434388f9015e2b222f5ca070bbb1aec35a836a8bb72f8460787bf1819176632286d106d5173619a833121150cce81d8333205516ae05389288afb17148d0408b811e022c01345738f4615942b687b5223a0a7a293d275244114966028be10f96303228dc3bf0572239c89b869306d50db632491370cf60db228cc72f0cb5140632192f889831cbc3bf40998dda026423544bd8b7241fa258c74b15a61d12256c04b136e10ac31387a6802b00545db44ab802a2a521a3c015068d04a600a81288953005439f44a7802a1fda24fc0150b99126600a8e6c889700544914439802a3bba21ac0151b2910c600a8b40885f00546994429802a38fa20ec0151b3d03c600a80f081df00540774419802a29a220ac015123d0a7e00a829e8823005446c440d802a22ca204c0152291100600a939287ff005491843fd802a47c21c9c01523b90e3600a87a486eb005424c436d802a464a1b5c0150c01009e00a802686b709f490243598b821cb43d84105808604121a5c04508490d2616e8094863b186434f42db80ba112480e42d9802a0a2c143809d22a9016e68f866e80ab034c54f401580b6005402a82d8852f16f43d840e787ce454a00ec3e1003901b68779099052e42ea00ac0e714ce0154036801526c906d60c2878507b2293a036ca770f8229fa035c26704be42ca02dc0e714cd008e37c8ca6803b0ed41fd401580da005402a83fd00b6119c23480e714ce17cc2f582d90cda08b411a8a7f07fe100400e85c507c2147c26083fb036a0dec6558351122500560738a6700aa0b640e1895b1262016c26d8023002a032418e8055149612e436085c50f1a02bc53b82db037e01aa16dc0e714ce370416d910e86531f840d8431d94fe01b60738a670f521f14513806d13450b6e3e3854514ae168453d406b80d624c216cca270f9a29da091c3af07f500762e2801d07fe008c0914295877e44da13dc3ed059109de6a68350844f0f541ba4225835e4754475422387c20b2210cc3c1034d08162d28e4a8407227424a41f985ee0f9c553419f85de0d7c38d8892832b1c3c3f4416587b60d420acc1e5064904ce06981ac80ab016c02a89a2824b1bfc4644123a27e471208ec3e7155104262cd87d2820b08cc0fc40e78b7600741ff802300b6137c26080e7227e070407a40e780b6137c2dd85d70b36039c53d40e98b364c12073ca7f0f7e071c51340b789be119a02dc05b147901fe388878080d725ec06e89de80d316e4296405b80d2071c02d406980d6100403f8caa80b7289c02d8437003a005404a80b700b60ff40748105046608b46ad85eb0be6041421b83fd087642340bd903d0a4605f47ff811711da4314034880701ce4c1c86140698c8201a46b4410587fa10ec22390be81d30fcc0748437002a0ff421d8447215605640bd9093208a05f4320852320ee4022074c5f30bd60ff4469822d08764214320817b2062148c0be90771fed02de21d805b086e007400a809501d20ff411a80b707e6110485440e987fa111c22090d4816f0ff42208d74810b16e42eb407f82f6016a036c5f90be601b436183b5165d016e224805a80eb10ec2238f4880db17e42f985eb0bfa2adc53f87bd14f501ae035853d14c501ae2fc85f30bd617f455b405b887610dc2f585f307fa111c7a4866f00b6368c0358e5909c601b429e854314c6018c52b406d80ea24aa035c3fd1cb2016c21d84491b460ffc20085d50ba6160202dc44907fa10ec2208f4680ab0ff4028c669012611b201bc5e50bde1a8a019cb551319) (q (ReplayFast.packedGroup 6 0x96a3abc3dd13c21f040e389d88217283c4e3810b13e5033e50587c11405002600383dd07b60f841ef83c5019e00244e38a8313e625f450789e3048a1e141d1818505de200c410833d12690026004800707ba0f6c1f083c50f061d5c0c287d313ea272450889e5074e091417788031042181c49b47d38f7a00223abc009000e0f841ef87bd12fd00260678009002a001c1ee83db07c20f7c1e289bf14e225d450189d913da29b412282ef074e06143c280d110261d5c0e189548eaf230449440cf8012005436b800707ba0f6c1f083df078a0de410687a30fd2169406789bf14e2280c4ec89ed12aa210c5288a450f0a0bbc12283a30617206c83d40cf8dae00243f480130042001c1bc87a30b4a033c012820d02920f741ed83e107be0f14362830b13ea28444bf89e5149a257c52d83a305de0614122907b016604bc4098dc501a10c2e0128013029216bc1858967139627ac221891486171e141d1830b12de25c44b48965127241ec17782451c090c2e1d18785030a0c2c4a989d713fa290c1228756861706141d18785039e1f4c4e689fb128e091483d80b3025e204c1858f648fa706141d18785039e0bbc3d2894113a623ac09780b304b7204c7b2825b1ecd1e96177818507461e141228b4b01a22084409833d11d6240a362c00707ba0f841ef89c9135e258c4d589bd127a23ac409881f067a2432328c9c50f8226fa004c7a5000e29d436b800907c20de432887a30b421f044fa86dd14b5194636b89ed0dba2d5c528425f8f7a267a003c00707020fea003c01303a6006c0ea802104be0ed438d83970002001c3439197019d097e12f89c084c707440e7865084bf097c0e9801b03aa0e5c0c487d3000d097e1d983af04be17b40e885ff03aa073c3e982631342287c3eb86c50e221ddc1a98a0714f20ecc1bf868d12b229240df892f12f2018c460880514c11f5e3ca8a7884c717b42ff81cf0e161b1413187df04c21f5c7bd47df8d0e073c3eb8e7484c7073c133826320b61f5e3ca876715011b16362826704c6419a3e9c0130042031a362cf8304c23e3a12fc25f125d09de8019015061e3fb212fc001223a097c5aa89a084bf268436283b30026008406383af03a207540e787d702f605f413b825f1f023e1c7cb8f730fa63daa12fc1d1039e270412f80ad20b241c48128331128d1f5e2fd85ed0d411b162fd85ed0d420ecc0098021018e0ebc7c686c5039e074411b90a1210e418c0ea817d02f609dc7fd90370fa70c344f347d183a607541d88c55187e0e5a3d2c9f114ea1b6c53c477d8d3a0efc62a477187be0ed488e476b931204bc49d47618ea629e22fcc2d5138100560e3801514f227c40e08979144a1d4c3c18519227e24bc2fc89dd038a0bbc1ae829b12b221340a5815314aa0f0c530475f925e03744ee475d8e3a224a0b2c1d103aa05923aac2ef10990a6e169829a8ea71efc53e4015838a00522b1c93d0162253a072c4e10bad00562cd81c101ca27c42fd85f50bda004c01285ff0ea6240c20d84b31242005448e85630292249409784051ffd1b9e0098021018e16cc373475393e207040728013004a008420d80c912b2158c0a48a49015e3da40978a548ac717ec2f688bb0d9a0efc3514349838e2892072c9f103a2073c072834906f222ec4b881c712d60d744b489610eb625cc29c896d093b024c5524349838e25ac1ae896912c207540e8835306a205ec0e881cf047a158c3bb92f081cb27c40728519038e1d4a072c1c7069227c43c58013004a073c010849d01ca4bc42d983bf0dee032488e8149144a0d743af83350eaa02bc4ac475583a207544fd8a4d06a21c860a58e90866b370c1868dca81cb12740e381d103a61c843aa85b707b21d744a489b313ee0e9405680e51026207c47d8e91127e0cf419a80d31a26273a3aec35d140d0396009875d0326049c072475594560d745084721802612740e381d103aa0d441a9817702f603942b180130042031c17587550e4226344c086c5132e0b540978f668eab166c2fa85ed096619ba2b1c59b0bf617b40e881cf047a1ddc3cf841b0d4512760e381d10026075448c893706ba0f2c2db891706a2052c0bb81af01ca1d7a1a4c9f1004a004c1bc88bb0292166c3e981c706f222ec2ff80250eaa13cc2cd91370d0e0e1c3c585fb0bda004c0e9801b039e008426585d30b0211cc24e80c909be1a8c142875f0ec2206440e889d0ac605d40bf83490ed60d744ff8917177227323b5cb6913ed158e28c895914aa16442b18937149a02bc24b4563830a1e142db856309ce29823b0c75d0a320f8c4ac88eb14b6249419e89d68ebf208440a8a5511d625623aac59b06f222ec0e885b90bae071c3ad875d1026207c3aa475d8eba0d744a388eb13f91d764a488eb14351d560e8875b038e0f142f680130eaa281c1ae89491456286c2db812f035e0cc420d84df22de3fcc50c840514291d6e0b7917e8eab071c8d187538bf20d74512473f8dee43fa072c59b0d9a1bdc28b87810a2a03942b7472183a2073c11e893a878717041e1471f83a2073c38f830d1c8a0cc4730471f9c420cc470d471b83121e2c1e0911c8e2f0c346da46e5861a2d1c8d946d992ce03744e546c78f8a1efc53646c5930202b449d46b192ba02b44e246a786ba227a347c5690d091a2620a91828cb31cf42fe426b86ba) (ReplayFast.packedGroup 6 0x1b409e817702fa1c6c05380cf02b60024019815d84be0f9c0d0403383a20cac199825f07d61ebc0198d97155a0a844c2415b83fa029c079c71b05ce0fac12f40358eae00d417089a0806b1d4c3ab83f70e361e2c1da911d016a0b341a485ed03a2004c172803502fa05ec11a809302b60594079815d0ea2083494691bb09960654163871f135e251436c8c60858f39f47148ebf23a63ae20cac947015a26c20aecaad0d62091c07bc75f12f103ce55681cf1bae370419a86d8806b1d5c1728753155a0ed48cb86870b4a1e8c01a87f51842128426d85f50bda004c01281cf0cd61d4410686f90eee052407980f71bfa382c6fa8e0708a60572079c1d1039e375c6e68df1066a23ba05ac78b0bf617b407980b5076a0fdc88e856d0d464dda05ac0b509a6042c1e0856307760fb4221834901e60b340e881d3058e1bb408780d31b0a0b9a05ac443032a07f40e480b51841134e1a4825f84be2892221c2eb01e502d62fd80b526990d260fe85aa832b05f40ca80f300f20b340fe815b00da158c1638113069229142698093145d0d2626884cf012628e2163c56303fa1ffc40a8349058e27b44d7938f12890d26522894f1372162c66742c7900221f43ff881503fa086449e82c706922552163c1d103aa07244a484d9058e251a1a4c3b50ea62cbc49c894104c716c42214219874a0d920cac0f300f20b340fe817d02b601b449d899f132226242c583a509a21942079c00901e605f40ad8007186a073c4c08991131202c47bc8f67061a3e220adc1d5039e056a079c009000e30d40fe8013004a073c0ca85a90b4207244c0899704c60eec3ce81490ed603ca0cac009000e30d40fe81d103a6073c0ca82190ac607247b38f79133e26344c089911276134463080d304c60de41dd82c113122614186832084c7042c1a44195832a098a1a4c99f131a1f144d442638012001c61a81d102ee262c4c0899101622a620cac00703fa07440ea819509b207220cac00903fa074438d83e307ca2ab4083813d027e05dc2658357032a098c3bb87e884c7001c48d8263133e25844c2899101621b1a0cac5ed0bfe0652150c2d305423f0a0fec1c503fa0d222b1c63b0ac507f63d2872f227e07041f881fd0b6617320fec3f10bf22ab43d28959073e1cbc37387710b361e2c2fd85f503a6075453a897914921d7c65f80af1b823d7c40a82e710f20efc1fa87a3072e0d841f381fc8fa7362c65f47a59b9200523b8c1d3039e0b343ab80cf077e0a123abc1d3039e0ed414280068ea7062c3c587708e5f29f43e18a748e3302a436346ed89a22922363c60701ba1f82362c1d5039e0edc18f433984b60ce400a876103aa073c39682c906f2384c29846518c76378c0cc463b815a02bc4dc43398672096a2fcc3cb079207044b243398ec216f44ac8a7903820fc400a8ba706720edc89f85cd85ce0f7e00489a08673073c0ea831f024e1bb4409881f140e25e44688a6084bb060c43b887901a2205412e8cce8217062c085432187921c8a12fc7c514f9096e53c87c914e9042e3c683ed223903ce7f18f6704ce3fea004c5f50bda07440e7800914c901b62d482188013287c3348b55000e07440be817b019e00240368a1501e60d5c19989f681e7073c3bb872d064a287400a853d0b5501b60e7806d0eee1cbc3968325140e29844f8835d214a184c189905a801300243bb800700da033e51285f9125d01b60e883570666281a004c0070bf617d40e885ff03aa073c192877b002a01b43f481c909b203cc3a780090d8614744f880cf214a416c1898ff4819f28fc0e881cf209e406c832863b1fc501b651286c70ea62a0a004c9dd13820b3c512400783aa073c003837900120c7c067806d000e0f7412d406d800e0024085837903aa073c190831f02ee1be403683e103a20ccc3bb8a1f1352269c0e3825e821701b4004800707ba0f6c1f083790bea17fc0ea81cf0e8e042c4e489e50672384c0e8833286730b4449b410b8bfe001c1f083db0bea1d1c036800906f207440ea81cf063e042c1ef8b5502f20cce3288339066640ba19cc3390b9a420a328d0a70b9a40ea1efc1d1134a1c6485385cd02ee40ea085c00707ba042c12dc98513020b44484410b96aa00240e7800706f207546c8406d80da001a067c17d16a901b61ed8a068013001c1ed8a07019e1e4c004800707ba0f6c1f085fb0bea17b42ff86c302161d1c3858a7d13ba0744036871914e9042e067800707c229f400a85fb0bea17b42ff87bd156d033e00383df019e0f744b2896312ce09141d183db12d20f1417783e112fe1e1448281c7038625d449c818310364e3a067c00707ba0f6c1f083df03a2006c0e78021019e27d44e48a1113ca26a45aa80f5126e03741688faf1f7e3f0c1988fab061a05e47d340cf800e0f7400d802107be03d40c283db078a096c08581c703861d5c0678651067a24cc3e089288ca30bbc3c2882116961942085c18504b6001c1ee801b00420f7c07a83db0026070c0638757021626c448b86c5128d1d5e0098021018e26bc48a89450d8b0b4406e8dec82171e140c28007078a0bbc0858821067a24d4486820d0f4a2492085c00707b60f140858b4b041a1b1212dc00707ba00843c283db078a004c01281cf1356278c4e589cd12220e8c1778757041a070c4eb81491282031c30b80ad025e)))) (q (q (ReplayFast.packedGroup 6 0x11ac56e810c86370b44122831a903b16642709304902343dc235480f927e3c4c08647e18fc224fa406c0dd021e1ff43ff881f1136434c5e14809878e31ca403c2d30792091444786548ff31f2c68e47f785be36f2258ca3509611fd62688d468fe71ef46b847f18c0e03741ea8245104a213c5b582a88fdf1ef46b747e78d0e031a3efc8211046200c4308b8e8faf0efc14847d191ce0dae2e287b50e4a0daa1f4c3e9228d1f3e22d84148f4f187421747a586da14aa340c5c109d216843c5879f226e1c041bc837f03fa1a048a9479d8c4e108a3cdc5a1004e1e7a3bec40d11ba10ba2bec3e10b8a15f41b585cd0f691dc6398877a8ed71cc439380148ec31be43bd475f8b421e8c3cf837b0d2e1a4414f843123ea0eca3abc47511e11d4e2778abc8e9b19f489b430985de0d7c18446e78d321e9a20fc41f084210bc3738c3c8d63167c35844db88ea136c5dd4741811a178404480128e7f136c4c3411f8dfe2a6a065c17700d9007e2e285a90f16062409487e9269a116c20a86e90dea045c206858109e6007c008811f019601b2397c13f00d91ca62d486d88e3f0fb43a088e88e370fb48d446ed85aa0092373c86509da03ba0d1c5a103451b662e281a2895b0f042d484ad00da013c05c842b0c46171a362c3bb0bb91ac623a817109d2063c0c686b102da44ba358c1d10026108428946a188462bfc313879e8d130e1c1bf82908ca30fac14846098b36175a300c2f7107517fe43984928bf716dc3d645f58e5a4882072c59901c917b63a085308bbb0f9c14845af875e47820c0c3bb0df206022d5c1e513b5153e26e91aa80d72e84035451b85ba153a250c59b094244dc3cf83790776189c3a68fb68943128457f44a98b5e16c45ce44a78b2623f20b2c3e1076a16940b2449f9db61bfc93c44998706447a225c67b19d510e601f81c523f110d61198af6822f188433e80148007000c08b4165800605920d1c003034506de00181b683fb000c0fe443180061a22045c003011510be00185dc8853000c304436d80060db220ac0030a350dc60018370881b000c300429180060a4216cc00305b10d1e00183468253000c0944409800612a2200c003094d0ffe001849e87f3000c24c43b38006112a1c6c00308710dd6001843486d7000c2184339800610ba19ac0030851097e001825e81e3000c07840ef800603ba14fc0030829088600183348437000c14f41d3800610320e8c0030811073e001840081e7000c1ff4033800622e2013c003071900860018374802b000c1b540138006009a004d2bd0f45001e27f80390441000e0018007002a086a003c0150066268400480130042001c1d881c301921df470780f2802b000c00a410b82fa28fa00ac10b0066268400481d1039e00546dc86c4800f00cc0e981cf115e001a12dc3bb0e1d00961cd802481e703cc2d540c781662ed441440338066000c06380f2806700cc063d13f018d00ce2d580030065031e063825b00060ce4512425b818e000c10dc5ab14f21f2c51240c7818e0b8c4d04033838e00ca085c1c704b62892079c10b14f1031e0018a79018e24bc07980a702171ef453e40f3838e0b9a063c9dd05ce0fe407985ff0bda17ec2fa810b0436004c01083b3018e24bc00189c10bf617b40e78651127203746fe8dc104ce1a840204651815a370406e89788673071419c463b903e181a1d9c189076603ca001c003125d182e27485f98b7e046a08bc3b5093d017e08b805f0f9d088608b822085ff1ca417f83548bb313ac43245cd9a3e3b9a2e3c3c11931158e30d86190f3d13662298f0c8977170425d44d38e6a3be2035c06b1f150d0e1c18342897705bc51140858b2e0212243c597096507560ea85d888ef168439f4443876236a220ec59721cd04ee30d813a87bf068459441058c3e04121d5c69508ed0d260028e6486830ea425d419b8752066a19bc3cf066d0cd63c588de840321fc100432795fe0c9a199c39b06810c161b7830486370eac45142c78c32121a07dc3db01f50a861df8b1c84bf0f9c20e41fd8b8218243da41d78f82303a0dbc5c103470ed41f08164832b13a46554173829632aa0b2c60b2335031609f80c482bb0b44363415b8d061fcc09240f785fa058490440f383a607543c683e1072d033e3c5817280671d8451240258796090c468401b86ba0bbc0eb400383fa1e2c009801b004a0efc019871b223a062c3f887d1059a0d2417182df0b66000c376899112c224ec01ac0af0d8d00ce01983f70eae070c373403389a600941df81fd021616cc01983e107d616ac3768035015228944bc89dd016b0b4c3634035804a16cc1df810b03fa00cc1f081c90b561bb43f483eb006a17b40e985ff039e0a1403682e902fa04fc09e8c210e1e19a43bb84e303a2057407b8b00806700942d983bf021607f43c5801300361c6c88e81c90dce04548a585ab0ee226444b0893b05be1bb405786c7000500960098021004a031c38d803307ee001a01ac01b004206dc07a4033804a0f7c0fe80a70026008407980c6804b07f43c580b50b4a00d43f880330b8e11d42c080a7019e31440ad879b0b9a00942ff831b188205dc28b84f282b7042c12f40cf816a169401985c703fa00d43f8878b08ea16042f68013019e12840d1916e819f02d401a80330b8e1c3491e8ea107bd00ce0fe80350392) (q (ReplayFast.packedGroup 6 0x2ee0b485d10b0a02ec0b685491a5632ec5988b8b118e204c40f88e91d2105b61ac86b505921cb42df816d065a306444b877e8177174405d83710a9334ac3de8d2882db150c68a41698ba220e442f816902da152241cc5d111ba1ef469481691071237613d8d2a90bf34ac3e08d268ba31f343e287cb0ba223742e388ef0b7e366c47188ec8b8f1f2c3e287cd10be35f46bf85c70fd24d3432c8693039d217e3e587c50bfa217a46ec8f11afa35fc38188dc91e316fc6cd827b11db360408dce4b11ae159c08d485f83ee36022e8c7cb0f8a1f342e8885f11da23be6a781bb17562d746bf80af227e02d465748ed91c633646b18baf16c236044758813103e43d4474c14b1073224c41c48e3a27e1cb416483590706238c3bec8e70efa1f3a471cb5f196235445d682d30069217e2e887c50f9a217c66a8bab1afe0e6c1e591a3227e06844588caf06ba237e4f4860690bf17443e587c5048636041b8c8a3019614c2121d1a3227e116c164835903420f1435a83711962335c5d682d30c0e0e6c12145d18f961f143e681bd188217448d1827b11ba33f46af8cd51afa2d7434c826b077e217a2e8ccd91ac6354c5b08cb3073623ac26880af05a60f2440c8815100221e408783f501a60d742e88d0091bb1edc28f8737085d236e64286071715236669385451a29194e2d086528bfb16fc6cd872d0bfa1ed41c18bbf085d235e42a84d68847347c3c043278846189c19348d38c9e0a2a466c1e51bcd1d365468545151108863a6822084db199413648cb877e159c27787a3110644da464cd0d015e2cca463c21919a604bc684489991d62b0a41cccab0ace10523d3c18d18851d561bc828482db32ac27785770f6e1c6c1f689011132023c0b646e7877e1bd4373475386ba1d522acc46f08d2187421544c7849e0a2a0b6cbbb08d21e9c23740bb8e5a20e41de84c70a6217d405d85670ab1032e0b681630176032a2e3c5a9077a0dd435d85c710aa0db43a948c58a8a326a45cc23d26a211b2459c2d316f122c61698cae915f1f2c6a848ab89a2342a451c5a90e621052405c56710151a6e34280148d2b1a6c34a8014913f326c2a28cae91370f341eb8c6e913303bc278c4f11955225e32e86630029224e3988530912313bc297488f8e4e215243eca31195521ae0b7886a818305b443e40bb81760302441c6990e1d21fe6aa8d41080a359243ec163002521ce57387c715c921be5d687c7175521b65d788578f7a2eb241bcae90f7a2b9a205c2850512186482f40238046102c42b801a8047054400d83b51b522b8400d886502a216cc4368b51173e083441b8d5719420b346008607104220544758ccb03ca008a436c1bf003521960e1801a90b31b6420547f987c20daa3d9c643047d102e6b687c11ae10d9e3668d430d22074a00dc3670836006a1b3cd1d00360544570840b227e35c46a383670f8635b21b3d13f1ae20f342cd8dc9199607145a88cbf1026205440f887903822e7c49f8e9101a6052c3d982cd18020d9c20a86bf1cdd1ece1cd83f506ba3004679838b87c64e0433b820706f60e2c1b682ca8d8b0efc45d44c18806226c24a440b9a3a006c0a88ae10816351c65083c9038a2d441cf8cbf1026205440f887907ea13046b687c306c60d846b88ccb0d8a33ca260cdc919960d7467981c10a322e7c19e8d70803f0f0445d801e8833239c10d401b95c2006c05340c18182004a00dc01b1075076e0ec81db0bc5006e0a88ae1003644fc2058d1d0f9a2d446508d6d073e106462d938f048a20543028af310f21a1c6798f7d09ae0d7466544198b66239c41b80e387da0daa00dc15115c2006c3fa8d1d02521fe200dc1510b522b8468e87cd1ada006c43280e280371fa437c8ccb0dee355c0de8b9f0dae102c65086c70c0e02a4410806d10b2049c00d854319e6300469b86690981038e1f583c103121e2c0fb87b30fd24d3437486f5006e0ecc20c871301c60c0464f806c8f670f043f4812d07fe1ba43d9486591ce105415c87b387661cac3d948638e4a0eca42ac6990d26005241dcd1d0f8a35c241bcca116a2351c01a8b9e902334743fcc7cd1ad905460a88d6e8b930f8c9af455b8c9a1d3a1b3c55b18b505462e481c702a22b8420583668b93359c57083670b92218c2ec47f38b9a086a2eccca105a2316a2e4cd6706ce17241d882cd1c1e1fca2e4c7f91acd156e16a8d1c881732841698d1c86cf05346b74337874a066201ac4d1006905362e481c702990c6e3bd8dd30f0105360a68151a27e0542124c0d306cd05360a68151907634720a6c8550b922b8468e883716a2106c28c8cf30bb232841d08d47164a206440a884710f20c6c1fa8c5b06ba332c60081e50d06355c0a681c1173d05366008b25102e2294409881f015e165452f878301ba2f0c0d5833710222d8c2ad814b029a054412484cf00f205fc7128d37024e102c57c4855838a1722404c741274117262e480a715c117661e488088b931f2c42a441f8a2e1e342e485d9083d215642a8ae110c6029a2f1c7db0bc5218e89f87f290ab21546b381bf0fe62b840e180a716a2215c5cf85b11942316c5e18861a3aa4e3a42bcb03180121563fc8d1a909b37e45924843908602c40578b049087312c0568b42907b1e3c8ba483b8f7e35c241bc7c91ad9208e057880c8b1f163c36f8b06821b) (ReplayFast.packedGroup 6 0xec413c827101fa4ddc3d0839703e607bc183424da6ca093207ec78b04f209c407e8aa087570eac336433b804e014c9b282e304990c6633d86430d8503f618c87a080a7009c1d8805307f60f841c281c301fa190c58981bf0032484c93886c306760a34890867b14ca48840f2856709d24ddc476854511e210463de8d7c81fb009c1d88053162603f2146c64b0822234c8a6424d8032075a07ec019051a075c01381c300a60a342df81bf0032484c9389121049a305411f8079012605ec26692590a5e232c07e424d8c9610448a6864f04990a3601380530762383a139c7c1196509361d8828b070a452a0fec7c7196107c606c80d50fb5014e00c802705c6075c2df8027037e014c166801907c21ed435a8429038607c448785ab23460f843c683b1036e1c0c2b6920283e3009c17183b1049a07cc0f88aa103f9093601383b1051a1a640fec019059a009c0df85aa80a7009c16680190762093c13a85bf037e014c3618649038616ac89b85670a55014e0138385049e06fc138827504e60934166801903fa1aec0e180530e0616aa029c5bf00a61ed22d5c86f0b561f1c5af8cb1006a35422d5cd4f195e00d45ae41a39abe1f1c6b04053804e16fc1718019076216140d187a1119600cc655817702f6014c06041d783ae302a2c2cc0b0f8e3032263c001022a1296343882c88a71e2c2d0817087ef186477e43ab8c8a14c219fc46f08d218748e041bb89a206ec3e08d5283d305fc2988149088a4cc20c6c4ef0e8d058e2df86b0820b07a431640c987fa0b6200cc027076236a400c40c381262d62014c8e7082a15a41fb86e90f321a6a00cc027076200641fd8385005216cc2e585bf01860324082865d1832235c42a833e820b138c0b140c98186009c1d8801907f60e142e5877d037e00a447385b30cd2197c27184150192377c14586930f321dac3bd40c9a22a1052061c027005208342d988e700320ec41fd83851b62172c3be81bf0d1e1dfc3c0929f0e620db437c88551d620a2c0288ddf09c64452014c027076200641fd8389070a0e0c3be81bf0b7e00a406184e90c161ac42e1912f244247fc0bd85cd122a2d642c288c708963c1469140c3804e0ec400c8b130052018c47a40bf831a1e02031c669019100a601380190b961df401484e311ea0ec41fd8389070e018c2df83851626030c06486650cbe041405f8c1903ca1a5487d41058b7e12e41d58c19002902fe1d883fb07120e1c03184750b7e088c61e8c19098e1a5405f84a51a4603043d38105111503263bf85ab0ba100a62df8027076200641fd8389070a0e0c3be81bf11de182c35885c30052058c2c2878108023ac433d84c28053009c1d8801907f60e243be85bf11de1ac43058385037e088c0648ddf0c4a0a2c48a802921e103f6478880f0f7a35440578b5e8193009c1d8801907f60e243be85bf11de1ac426683830b86182c1c281bf1626088c41c80a90c9e453432b80c908fa13149098029084e348c42b8105111e114c40780fd1109114e85484531e7d215e266823f00f2203e47888570f7a203c06e8cb091e3354c66c8baf19662d8430391d5043123be013822311da150c447cd3d0f7a34fa2e8c77f0f0201fc31489da8b0b377c5d291c887ef1e84447877a803323c42d980270762172c2df801909c63064477802711e2172c2d9801909c616fc1d8868f0efe0db42b683f70ba10636233890308dd006647880270b7e0b8c1d883f71e1200640b185d10cba15b420a4163921a242200cc5bf11ce1e2c347877f0f020db43b586f90ada093c2c285d1002200640b1818d1d5924563b5891388021dea46ec77f11ba1e02488c7bd1aa12436398805a92131dec910861b0aee19bc3218bba920b05ec6554903808a32e247ac223012123c6013822305c6024218cc319072d174660c85d111df197420a88550ace1e843bb92208ba3239c3bf87810e6a1cc43b586f9183e17440908caa91db34946b0468f91ce1dfc94f87310ed6215420a824f0d1d20d62f28ff08bd317a42f8866e8427092c1098095008629ca0c6c18d106923a6900853080ff4a7c03f48e399621ef465948dfa24e2b5433489db11bb18a43b548d988de11a468f842a918f1894145844b0d3d20e6145802909851e969cc86c28efb070c01346d38ed61dfa312c28b0c4a0a1232cd1b51dd5131e93886c30d2a131a2e8c4ef0da6307c00a45c789a2324a2c2c76b1306307a2a4c3a7074a2cd2121c3cb05a6237a013c02704860dc6566832d8f9a2b92121c02701762b343e28ae905920e0c1ac872d0ef902ee56687cb15cd009e01385b3017605a60b482218f9a1f2c6be416d8a92032e3e287cb1b0102ee01385b3017615243c682c9070e018c0b640bb804e16cc3e287cb1b02468c13d9385059233fc5d68cb1078a0b4c30385fd103e335c43b839b1705009e05d84e90196088442f81690b820efc2d086810f461a4c01387a50cb1088606580bb09d21b142fa8548819702ec3e687c50f96032c6bf8d7d077e168434087a30d26009c08dc6bb0cb1032e3e587c501761b146c0827b0196171c47140cb84f6090c47140bb8ba2236405d85d10b7e366c065811b0a91032e2fe80bb8ba202ec42f91a302d2032c65d8d271a2a2cc41848cde8197232c3c685bf03120ef42d487e90b024e4411080cb0a6905a669387c71a51))) (q (ReplayFast.packedGroup 6 0xbcc0658ac1037a2a2c1dd8aaf0d1a1f5426b87e715b50bce06582f318d20fc4356801b0aae14dc64d46ad84f61a5e3e28cb285e7032c34b82f301961a5c3e282d307e21ab400d8c2319b21a2c3db86870d761ad43cd853719911ab613d8cd88d2f06f437c87c51c96135c2d28697056e2d8234bce4b0b4a135c34387c50df20b4c3458c67056f0adc3db468b848a10322e1c7cb19610bee37f85c319ee1e043bd82fb1dc5032e06585e38f96335a179c1bd163d032e06582f18a3e0fb41b582998dfa108a0bac3ed0ae5051e37f814702b1037e0698c6081a316dc3c283d5048a0e8c4148813103e23ec0688e91127e0bb417982f102960d5438a87ad0d5e1ab414c80de8023004400681748aeb111c7a94535809e109a17ec56d0aea1c844ea41d98b7e030429a413985fa04e48e740df848a0e8c2d788d3127e1a2c0ec80e101be178a218c15314a62342129c2530ebe1a4434b86ef076610c2129c2530ebe1e6c38086bd08610d9e09683668f9f4d8490c429f8d221a5c14f425f8f4644dc310825e8e430db43da404d878216a49aa804c8cef207c39086768f671f9c26b400b90ce002a09bc1370282004a20cc4d70df21a4c20c877a8f4313a43d9479987664dea3bccaf302d11dc66cd86f90ee2235a36ac2c90e5a0d6414683790ef219c43d0451b91ce0efc22d87d10f9e0e0c36a91950a361e8236ac5670d2621543cc84190da923a6402882891bf04bc80741ef83de004a148c3bb052114562cb8514863316dc18c475d85de1d7238ec71d0d4d234e0598e171051066e2c980b303361c8a465c2cf0049208e2c988228aab155419448c78e5a14c2457c72d029614c214bc72d052d1f064578d0a8b8f171c559471398ee031c617460d99aa1f0466c421d8c1a2d820fcd13f18d10476389811d043a07e2453cb5d0f8e2d7a451d13f03f922665b087bd16bd1fbe3f78d7080fb01f4453488b85a62b9a036c06d14651ac669c8d608ae70edc3c686f909ae239c349857284a309443584305860a2d2a442ccc9041a335242bcca5192e083465143918722342a420cadb271a313a41cc7c11a9d20ce3468acc905b44fc32b480f96621f345ae47db986e1f3463147b38b424e6c34047a58c1610023bec4ef1e29192e3258bae8e9b319c3a3c7c5186d1b968ab8c668d87319c3e08c628d6747549c6468d8f8a2ba21a9cb6d0d1a2eb21a1c207047904ce103938106a6052c09983428d630f8c8f043cd879a2ec234dcb8b0f8a2eba34acbab0f9a2e2a347ccdf0f9a33f232bc5cb10be20cc3e68d7e860f0c1c59b464b8f822eaa306c7c116b918162688ab884e709cc65745e798ae0c2461745d18f8e353a2d7c8290166270a2d5cc650f8e318a2a4c18310364e32293c5a9036d0876325821c8a371ba400a44e3951620a455744a789d2232a0fdc2d5094d01b603681fa899b243433944a587b616ba23fc7750dc905a60b48e4688a705b48cc443587361522011c019004510ae23284348823092c28d439d8eee18320aac5bf02a909761d4825c85370d7414d4201873a0802206c3a90c090e4e3b68d2087231f346a74071898601c4324852687130f241e58b7a86770f241e58b7886330f642df881f11f606c40d780d30296130c93a86ab14de14d20e7c3bb039e1e8a185c0c716c10c1e4148c3a851b1bd4206428b8f9a32ba13ccc25164509c60e787a0849b0ea40c182ef061507ee64282d1186d030e23f8ca880db210416a8c1a809b07ec026804900d902962df84532201009e1d681988033009c1d88da9003100a60bb8194800300042528390803300a400c8aa280c70114215402980c6009c0df8ba522960e1c1f08029014a030a014c0290032009c0df81c322960f8454983c5070a018c06982e310e62a442d981b11bbe2084888881515be151444c874c8053009c0e181bf22960f841c2801900c60b8c1d888370b66377c14582850d26237432f8319005107ce57487c115c9018e03181f3004e0ec41718b13003218fc04981c3229609c41c283e1242649c4542828d24424cc427488cb106d030e00c883680c707cc01383b105c62c4c334912711be0fec94f87910bce093c1c3863f08f62204031828d0185018e4518bdf00c508fe3c88e7683e700640f985b310e607cc01380190b66088c41b41f38b96138c0f9817b0f7107ce01383b105c6172c1fd838707c2138c2df8279222a49d490992710f4a4e641c987b280e3414403841e980de05ec47440c9a2ca1acc14340718b7e130c88a92750f49006601384430031014e06481f28033006403880530b661612064c7c10f8e3602038c02707620b8c58980530b7e11d418381bf03862e9457e83fb070e0e241f08e37049a136c0498dfb047e07a418c80710191093602980270b6611d41d882e307f60e1c2df83891c6e0f8400c824c860f014c2d980271606006431f84750b7e0ec417183fb070e0e2471b824d911e150c0d14053860e009c029824c860f0c1c01381c3037e452c1e283850676131c02993730032377c5d2911101a610442668bab0b6206c441088150b5602960ca8453014a03022d5cb5d19aa23ac10c8d44899b1f04478441191e21f04208430780a60cec138c8810aee11f4655914104e2030213cc4e3098509c68ff865683fb07f465741f39afa1ef46bf418d831a14c207ec78b05c6) (q (ReplayFast.packedGroup 6 0x194a39ec3df15de1a9c58f448396f231dc08e885d19350cee4758cf11196315a0a6c39f06762e145cc814d16fe0d74241435595aa3412107c35506ae0dec10783fe8e4330dc3e58c6488a7172c229863119fd1c7e59887cb16bd1c6e3c18b4a8de723440a98185073600941ae82ef0de51c4e44d8c8b079e338a32bc3d107963382193c63d064d0c561d2831487530ea446944218cae25da1bfc3cb0841015628e805485fb0dfc17e470b8e4e1df20b2c30302c91bce1e787de80131e3c0044417882e334c19b812701521c2c4a886210de51c2e4a88e8109d61c2a035c06b00b11c1e07884988cbb0ed4001812d232e1a4432e86d28e030bbc1ef42258b620892276c5370a7e357a052c475014912463348ac488430f641ea8c8a82c3437c86a84911f3904e60b08138883f0bbc1bb88d08673081c5ac414d829a2de20cccb0b110d062e1f6818b0df60daa0c5c18b0b3e066427683ed083e108419c46f398a2450a359c52320651abe291904a8d5b4324130909c8843050c21085168cff0bbc1e785488bef07dc0e444a59c9615b42b2820509ae1be43c5877b0f02347c338919b006e1a8c2fb867f094a1d3a34bc861177119863a386608d1b033435c4661841a0722329cb990a6e2e7a110c70104422d4a2d7c73510d50af62df808f011603c435c82bd019904de17b816b026e09460c782508413082411e4307860e34422c3cd3b0f8e34f22a2c4750e7d136e31f82b509b514b61dd88ba86170b545e042fb8cc2199c00a42718e0e1bcc1fc418d831a14b20e7c3af165d06ee67f87bd1a0106663c685c523850596011811d019601545cf816518b6098c5704165833201540a88d47040a169442c40558332059408e81cf00320154185883704c61b9202ac2710902194c0e1858705f606ec3b084d71c961be43988569242a015462b8543188a2b545e0405587aa16c4414881300aa2202138c1c307c2170400e87b5059a006439e82fb006a2abc12283a904e21a1c2d742fb9516098c58441cf8332047406582fb039e21ba17dc1c305f6192c26b877115221a1c577868b16d90bee0e183e10b8200743da8a91059a006439e8b6d048a2bbc206868704e1059617d819902ca04721cbc9111aa50dd641c8d52837707cc36180dd03760b4447e416582ca00640e183751026207c3038ada86eb2d142c5884082cb00642d881c302ca0dd441b8bc30dca208440a938f11310dd61d786ad0d5e08148cb824505a2151410e432d85a248620b2c5c102ca0c2e111801907aa16c443985ab26e62f0c06e824505a2255a17dc19901960c2c17d8b9286172e4c32585c102ca21ba17dc205039f088c4364199823a032c0e78199107634743e58d6f040a135c0fb8d470d0e2d44063841918b506666cd82fb065a0dd41ea8d9b0f160eec37c8e4b09ae1dc478484550fd21e042b685830d0e00dc1f7874d0c320054122867f072e0bb40cc87c50616354a0ccc1851a1634ac59880b30f0a0ea440d819886eb1a6c1ba85c68c0b0d646cd82ce8b8f2e2c3e58bac85f70bec0b643758df21152196cd9b06ea0bee1ac82cf8e4211520e7c11d0196073c40842718776465413841cf8b96072400c87db0d2a195c2e581690b524d3416781cf06590b3e2e58169269a16a400c87db0cae2b340e7c26307221a4408d81ce829b2e2c1678b6c823b31a434680cb0d2e04740a683af003216b417d8c9a8b5b14dc011428b8c0a171a0a6cb79029a238c26b8e4b040a00dc2b28569242a2ae4746858b1966306c359893e829b070c58a411d8d2e1a3406583e103860534581871316f22c54011811d18ee16b41e8815319f2049c14547138d1a053420c8cb08517309c1b5414d8d2e1a340e180cb05162de411183e102460b340a68b1518362ae44608813103e23445798c7685171a5c34681c304461d44065871f0e26162c3af88570f361f449c68813103e234438d828a8fa32aec1068ab48f3730741068c168ebf1a3434b83e102460b9429b8223194a1be456a854319191c4e1118b110a6e1c4a38fc22316fa2dd4106853716e51c6e106818118e11c4e58c820d161d1a5e34b87cb19091a5e34687130e36106434b8c848e271a34065871f16f21c6c26b868707761be43d185a5190a1a5c60d8b151926060422a88290e2620146504747877222ea38fc68d03ee1c6e2e18c888d1b07f42ab889e85172bcc63d40ef85163212065c0ef019606fc64240ef81de032c0df8cba85eb134466242f199b21ef466b41eb85a2308a077c1bf01961a34077801b0a7e0bc469341318d7a006a04cc2f5013103be00c81bf05ce1c7c098871b05f203bc0f58be08e431bf4217437582da16941ba468d81961a340df885e8d1b06fc0658d2b0d1a006400d816d0aae1af629b8d148d1b1af4036816d0e8e135c3468acc8d7b06fc35e47018a6e14fc5a746bd837a2cc2357c5a51c9607ca356c5a50b66392c361468b85a21a2a346c2450a8b1a1c20644f9876e0bea1bace4b02d9088629f85451691032e11080cb05150886065822105e71f3466a422181960cb411080cb05e6008c2ab87cd0a6e357a179c22101961f340de82d307760fc432b87db16ba1edc345837509f10886065822082eb0b9c4ed40cb85e605d4065433982ee0ce20bac1750f8a146c66c4175804605d43e285570a6e358a179c2f31572) (ReplayFast.packedGroup 6 0x2943458c9b0a6e150c647865d1941036e052808b076a00d413980db06ea0864409881f0c0e04ae0df864a81b700d48cb85b30d0e1a2c36140a58386022c1da80a5165e2a8a052c035011607cc545820d15be02942d68aae814b029401a808b03e606fc548820d15be23ac40983a5030a2ba43c28ab901b62b22052c259006a022c0f981bf15220f6c18b82cd05ca04ac56d8ae9014a2ae2095c003025a17bc048c65f0189022e0e18035113220dc02981bf10da16c40e684430dca4e3c409881f02561a94066808b037623441e88151035e16fc0a58257112604e44768543111e02442988ad500a2189c3b54139922a173492c408b806a014c0ed803500a606fc0e686b90272134c3f7853d111e022c04882e1067104ae01a8837039a110c372938f1026207c43685b1025606ec46883d102a206c4069863f111e150c476809102c60e04597412b806a014c0e6812b03b723b478485370fdd04ae01a80530606134c3f7853d111e1d5c2a2812b01220b8424841cd806a21b42d8858b106e238c5e18821102a08649c7833711d60e5c37280a911da008c29e8757111d06de5108c30835b310400d418b86ba1d7a09fc219271e1df206dc245145103160e9877e814b061412280d103960ea201ac0c5014a00d428f83ed06d6347c37a8780806b031401a80a501af172c00f81c8818b44fc06281bd014a031401a83ed0a3e035c01180db0f9614dc68a85cd06d5036e01a871f086a0294062894b0c5e02ec6948cb105a60f1c1ae83f510f2205447582190676062c3e040c5a27e00d42e380d70046006405281ad0f061f2c1d38c8507aa1dc422980db0b8a116c0db80c50e2a1ec435a89130261031606b83bd004600d405d84310a6e0a4c68a80c50b4604fc4558719034d06de01a9180835b00d42e380d7004602ec2e58d2919620b4c01287790c5d035e89f80a5035a252c01a862f0f6e1aac28f87150e4202ec03681b70f96321406b81bd0e3d06de6948cb106ba0ccc6418806835b00d42e381ad08a644fc01a87210176029403681cd02a20d643558173036d07361e882ef030a00d44688025104234a438d8c84836f170c64241ad8ee200d60df81c3006905ce30380dd07aa1f3a077c10f1e2606b201ac0350762383c581817315f6029401180ef0a6e15f45cc40ef814a0b7c0118b0301de15f42418607104220544758bfc82e72bcc0524035a27e029457980a502e60ed470782cd041a03bc11180350e7e2d4201ac20d044606dc5cf8ca1006a18aa0dbc4830ca61a5c0db4173a27e05ca0d1c6b7071a1fcc3bd4173814a088c0a880ef02e61e0c2c483a715e6068c5c28aef16da19fc5bc41a38f0615f40db81a309062c520dbcc2f18ae217458441a38c0e20841ea81850d2e1c045a5417398ca2eb45af8697196103be0778b03154503be89f80a504462b84077820d023314dc56f40ef95722a44052822315c22abc12283d507462b9c3c180db15e62b2206dc185083d029605285cb02e605a461680db0036468c1b8880f00461edc35587db0d1e035c41680ee81b744fc0b985cb02d2029406d82a10b4213b206dc1730b9605a40528c2d101e1edc355837100da1f6c9c78813109614fc6578d2701ae09141e4868f17520aa2052d13f0b9605cc0b480db0fd24d3431085a90312064434a83710232006c01191a3014a349c65783df0736090a052c69506e2172c0b483030f9a1f6c6428263014a0e4208cc0db02e61a541b885cb02d204642d9839109a214fc6938caf016a02a439784ec823304640b9806d0b9605a406d83c10b521a54693802504be1a3a08cc5cb02e605a406d934d0d2a0dc43e6819f0fb6236c6428cdf04c6209406e83d50722213c14f832d0d56460a06dc1732301035e1e782ef074a060c9c780ad048a0b4440988191452212c42385610f0e1e2419682a504d2034c06b80db039a07fc10881db029604620b9c1bf07c205cc8a58c0b02e614fc0114173a27e05cc0d181b70e522bba0dbc22102e607f40d181b70e522d720dbc3df033e06dc2938864836f2c545a88b09036e098c2d28b448443468c0b981a30e521b642d0822082e744fc0fe81a30ba21b642b385a10b4a05cc5c28bab06122e620b9c58b0322105c1458199066e204c40f860718f232741e8817304490a2e2f3938f0b0e204c31d828a8b0f02b40ae88c4882f105c2ec85868ba3468c0fe81a3076a2c4c16686d90b4216945cb85878322105c42187f50d8e328220bc5b10f3214dc29f8c9c83fb068c0fe8729151507f60d186d90b4207f457091a315ca0b8e56f8309159107f6572853b15bd03ee17180fa834721cc43787b3004644fc0fe86070f36208440a88730606162c10c88eb0a7a14fc0d18587082e17446aa47b390de16ae2d588a310e6181c06e83d5104a213c5b5832c8f37070c4534799978647541d283650d2e1df64758c4888630bbc1e884308cff091433f424386ba090a3b8c5cb0ef11d7e1cd8e668dab20b40b246838252146c36a462b8252351a286cb610f8a2cc2179c2f3197504961f581250d062ac4286862b0f31178e2f18cba8e8f34543e68d5e8c5f18bc66f433b9a2a1f2c6b0414d8e7e120c0a6833b0e8e135c343853718ae031c6a24747998a32dc4748c2286770cec409881f11a214dc678414d829a2e4c3d98b6c8e7f14dc5a646538a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc355804c804701540d480190b9602ec2fb8034803b01540d480190b96035c2fb801d0162035c00c80230e3e44fc00c8003023a059405a85370152223419d4023804600643e0801d0162000c045401d81ae01540d480190b9617dc05880d70046015400c87c1003a037c9c281250261037e00c80030b9604740b282630e4214dc68a81470a49022e057808a81af006400185e300aa06a406b40b180aa006405d80350a5a1be422a81190035008e02a8019000602c410280bb004600741dc85a7027a069c054808b816a022a011c0b10032015410280bb0006008c1dc8d7b0b4e04f439081a70152037a011c0b100320154102871f01de1c8401180190a6e14f468a811f1a0903be058801900aa081405d8003015a037e0ae808a8163015400c80030252178a02ac0190b9605a400182f30aae1d1c29b86d4809b0b440b9401d99ba006600c804d003a01540df86f90aae2e642a18b9115aa2d9200ec055003a04aa02ac019009a037c72584d70df208142b480550fee12943c0867119ca006402680df09ae081407e80550fee1be400e84a50f0219c41d783dd07f60b340fb8e4b0ad215942b385b101de2d845848b4507b202c4746832881df16c465584c90296034c63080ef22ba313a02ac019009a037c26b800300aa1294349870302ca1be42ab85370ec21e040ea882f17f903f602680df01fa00640fb801d0fee081426b8adb1c9615a42b286f90f0219c42d88ae909c60f64409881f0afe132207ec019009a05942ab811881bf007402680190aae037c36184ed0045037e00e804d03e6070c10e8003271e204c40f8607023a073c0eb40538b7e21f435f818c803b006402683af07c20bf400e805307c215cc11184a480a7014c38180fd26ca0cd459d842e80a744fc0268019003a000c02a82e507c20bf41d786d90b8a4d9419a85a50f6a1ad435d8d0309621a8c0f68ad08033037c00c81bf10d9006602680df00a6045c00c802309f204b208bc04d01be20dc2d88053075e1b9408b81cf07ba056c09181c311da226430b8813103e150c447813902a20be42d781bb07a206c40d780d30296136c15e8cab02fe033443e85790af6050435c82b1055a01dc2554139809a037c02986e5022e073c0ad812d8a6e23b208bc04d01be20dc0018165023a1a5c0e1889881bf037c0df811710dd037e02680df025a0f848a58584825b16ac08bc04d01bf0f842e2836b053235aa026c04d000606fc5bf40db96fe02963db86c10195013606d80230a6e029402687510006221206dc0db014a000c1da8b2f17a1036e0e18035000604743038821102a000c58f938f18450136001860d227e0294001804d004614dc29f8884809b00d4001811d0c0e208440a860d014a01349c78729163d029600182f1014a2c0c5e840a580060bc4045800305e2013401a81eb0fe1022e89f811c809b000c61140359582000e0018035009a1d3400c883b02da172c21086c50a6e036a026c0350006013434d80a5025a022c01a8003009a1a6c1d185cb084205b42c581390f0a1f1406f8cdf05de0f4c2a48245190a310441d81310a7a1bdc1aa40df82721f14045812d006a000c026869b04b2059c1f2811711562ce4547806d01bd04e6045938f102a21e409680350006013434d8d2b05aa062c680816707ca045c6a984d1185607ea08bc0350b96000c210816d06ce083c06d8735012102960de850c812314dc41d40518c8e0d5a026c0350b96000c210816d014a0f043f4934d1176188406d812d009a1f1404884ad0a8601446824091806a172c001842102da22ec34883ff0cbe1af409c404d806a172c0018421025a05b405283c11176036c9a687e90dd20c0c12c804d011616c469582d5079602441ca80371aa6045c26880b10a86098c1948d3f1966034c0498669093a22043bf83430ab502469a687e90c420f0434883ff0cbe02440d086ed02731b4c00d412d806a000c60787c517c1036e00180351a2a1f146b140a58352172c00181c88117000c01a88328007070c001808b076a036c5978afa8007022c1da80db07ba0fec16680a5025a110c045820d076a2cbc001813f1026207c0df813916ca14dc60081631d2207f449f4163806a303a09cc12d011608341da8b2f17f9000e04581bf041a00d4001813918ae23ac29b881318b6207c32e87310a62052c5b68e910a86311a09cc08b076a465c3438003037e08340528035271e10344098373103e2d945b381af02962ff429b8893180104b604583b5165e00d40eb40db814a022c01a80db043a08340df8b4d025a2c545778b4504c614dc0118b08825b022c01a80db043a06fc05283b50b66465c096869102722c545778607104a213c58480dd07ae0e8c1688245036a0bb417783df05460f6c0e98762827300d45b040db814a022c1da80db041a06fc09c81cd02c6076c2d68b6c83b723ac409881f0c0e16b460d4163806a12a464d8d450432204c40f8162839b00d40e681db0a6e2ebc3c28b7917262e7c12283d7049a3c245c241dba71e204c40f86070a6e076c49f8e91194207f6069814b0a6232ac43e856706d9076e01a8cb2839b4e3c409881f006a12a464d816397862e6209cc08b01b606fc10683b50b66000c8cb812d0d2204e462b853718b61dac4a682e507f614c41e2814b044a2d9209cc08b076a465c34380db041a) (ReplayFast.packedGroup 6 0x209c1e58783125a03ac0958ab902b22b545578ad9048a080429c880301c202620dec8f30162372457386d70dfe1e5c56f84e70c6612240ddc41b15b506860588dc915ce063456687bf03422ba20dac2cf052d06c605887bf0f862b9c6e48ae4834f063456688d115c202c43e48ae50343366c14b872d0efe1dec30d842e831b071c058416b838e342a0b4c3f10ea61f243df8d0119fa09ec318416382d2058c0e08b6c82c705ac61b83cb009a2c241cf8c5b0b6a05a455781a1185e14640c68c6705d60b9c0b183e3040e1efc0058c650b36069c409881f121606bc0d6c0d302964e041a8837b06da12620d3c36511d6069a0d0c39f02d22344410881506ca106c627418d955e30dc1e581690a32319c0c68c651b92002c5e081a1104220544758219034f315c1b38c4e834316d4485833d035e034c42d8c1a831b1efc61b416382d23724632818d02c630ba0c6c1691b9231941e585b502a633e409387bf01d604ac633416b838e05a20b1c5190fd905760898add0325056e1a98b92828f2c2485c8b44800b0e3c002831e82831bf4211877a826b20d497c40d986f62dda045c463008a4a3203dc7750319007e2288875225a0622005c00b028e2dfa005c15d197605ac0058ccb00f633540458cd7003e33240ad80d589d2166c3c585b90d121a043d085810cfa10a483f401f82d6022c66b859b00f633540058ccb0b722b040a08b1f02ba32ec1cf83cb0b22035466c91a3196e0d842eb84cb01b231a416980dd07ea23f443c8c23102a16cc00f40d982ba01ec06a913f19b1035666a87c31975022e03d8cd502ba1f2465d407b82d62b040a08b1f02ba32ec03d8821102a32fc0d3407b82d6002c665815d197601ec611808b19b23a440a5889302620682045c15d19762b040058ccb07964e14463860f18d101ee560815d1976050458f816b0016332c20d8cc5197e204c42583cb00f633649c2829718d21aac0b1407b9582057465d8141163e05ac0058ccb0836331465f82d5102e229440c889d100202bc2c985b91d221efc0a58cd70b3634c430484b31992132c6608405026a044c249868700f2157c3cf817f0dae022a005cac102ba32ec1e58141163e05ac4f785b5035a33640d8833d121623440d78c6901a6035406c8cb70296053c2dd83e30836331465f80af1032205440088790f86335417f81b518460b5432a87bf19ae166c30484b309963304089807b00160da20dacc6907c605ac12587bf19ae239c09883f9042906c60ae8cbb1582050458f8821102a32fc662841b02d506b62da8ac102ba32ec0a08b1f02d616f40d68821102a32fc662932b02822c7c4108815197e331426e816a835b2b045e181f8834f106c66241a18f7e335a001c00305b5063600182ba8313000c2a54181800615320b9c0030aa105b6001855282d7000c6664169800631720b3c0031a9105960018ad682c70374196415d8006071c666415b8f8633620a6c11d21fd051e00181c11999050600181c5199903ee59a80af1a1d036e06d80fa827f1efc6b040fb8822178407840db90e2036c16e820703ce0a2445e8619011a08ea06dc0db164e0f8c1de824b031220f416e8871040e03ec13683f881f7036c07d80d6827b2d7c3e48b5c81b7104409e827f05ba081c04e823681af036c05dc0d70175027604e815e827b0b744388411040e092c04e864f121e47e40af82d903ce22f430c823a8273092c5ea911a826f186445e411f8f1e1e4400a40e381c619a455140e38bd6198c07181370cc604ac08f81390ff22dc209cc11f027204dc331812b103a12cc1b585670b3a0f842fa8b0d190231fc64488051649047e09c81370cc620741e7813d01ba12cc1b585670b3a0f842fa8d0b1a523474598811f164904f63fc8b8a8273198c09b85190ff2337a09bc4df0cd2198c0958bc7103a2fcc1f8930501d2159c2ce8c0d15f62c94409881f0bea070400d8bb916c904ae095812c8263166c20a412d87d63eda095c86326f904a61bc87dc824b187c119866e82471bdc82686cc823f4754485411d847e1e92053c003038a029a08cc2cd0cf201b205ac0b51a4d045e251935881fb09bc8da40ef8ed21db484f40df91162aea06dcd7d1a4e1efc6bf40d78f921eec69540cb981a1f245f040bb9b021f0c69440b585aa318a039c00300e62b8a058c00315c5020e21b8082814b1efc5d74091830a0e9c3c182ef06ee2142045c1270a05015616983c913d22ee2026c1c5006b000c10540238006029a00fccbf1989007636083eb10d100661db8251026e0bdc89d816b03dd000e001801d0032007c34d80cb02da008c3e288b70aae358c62080908047006400f800302da32ec2ab8d15003a1a6c06585370359007e00e8003003e008c01a8c2d03ee2dfa00fc055006a013410284d70df2106415b8019006a015402686f9003e115400d84190302155c102913f0299013600e800301b500d600e8019000602942e34023803a00642e58169185a1a5200fc01d0032000c0528b8a803b006400185cb035200740b68421003e17dc45b401f8006007400c8cbb0b9610840b681f710a5007689f8055003a008c01a804d0352006400185cb003e04a4579851b0d060bd4330814d0035013600c80031156081465d4035803a008c26884cb0352006400185cb0bc61f040e48d7b0e42171489f8475023a)) (q (ReplayFast.packedGroup 6 0x5a616987c3196500263d191370012220a0b3c3bd10f5007e27e801e82b30114942412da3221094022817e8237070401a407f8c5201fa065c0cb1815038622080e081d71e3406b40e1889215d2068d0c1219212347cb40a5814a2eb2059cbab01631f245d64099830a02c40058d0b0132351c06880b3031a33b2059c16700b602646a380d11a1602cc0b380b1001607145a28bf3078e37246a88595073e23442da8153104233e440a88f3024e4e342358c4f015207940ac88d50c2103466858d4f0f86354c0cd81670162002c1f3829101a1026602d8d0b01d6353c0cf8d4f02ce02c400581c5168a342c30080e11a8a16443e48d510b360eec07480990382194489b84cb0de22e4c64980dd05a623f408d8c4e81d7059c058800b1b3603ac0da8d5281d7059c0588169001502c618180b102d6059a058c00b02ce016c0e28b4501d6351c0d081c117260f2c0d18d4f01622fcc0d38d4511d6204c40f8bb91216324c069812d0822064a0d3c1670a32354c0d68c9305a6069a0d6c12d0d8a064a0d3c7850796060c3df833d1aa220843628845189e02b418241a381d6351c0b381c11726016c1cd83630f8601546a9913f192506860758d4707e233b41ae80b11a9e066e070853b1a8903ae0b380b3033603ac6a7836302ce0fc40e28b4507360f2c1fa8879102a23ac6a280e10976067e3e18d52833703ac6a7816700b60b541698c4f1926066c6a983eb0fae03420cdc7c31a9d03ae058835d01d633b20c9cc4f073e059c0c880ad05aa03340e08b9317e6059c2cd85191aa602c40cb8821102a23ac0c98d4506220c3442486f71f1e08c47c14197840e0f8c74881ad127d04b60b38519025a354a0c6c1670a32354c0b4cdc9025b1efc6a840eb82ce06340b385191aa603ac0058dc9030a35443df8d0a81d705bc0b385b90e6a49646a2875b03822e4c28c8d5311d6204c40f893f02ce07045c98bf3040e324c062c0dd00b502c60b380b1001604b46a8859b03822e4c0c28d0b079603ac08c81c51a8a2d1402d88eb02d22054676887902de195406240eb81d6065c67640eb82ce07145a28d47030a07045c980b1001603ac42e8d44832f061468580b100160e6c0b3812d1aa207045c98d4700b6015464981c5168a0f2c2cd85191aa6065c6a288eb1026205440f88791d2219540a580c5818a313a0cbc1670a32354c1e588bb0d8a0dec627865510ee19dc5f9412d82ce071c058800b02ce342c0968519038a33b45a280eb02d235120c6c1c5168904b60968d0a8163059c0e28b45030a02c46854185838e059a096c7bf1aa502c60b38dc91aa20e7c0e0805b17260f2c09683f510ee21e440f88151182313c0b381c1172637246a887bf1aa614642fe80b119d905a60b3875311d609ac6a888150dae21e49788c4f1efa016a096c2cd02ce37246a8805b05aa0b4c6278c9317e607941db824b050a43ec05486870f7e23e46a986d70256108c09640eb9a162d140cb818502ce063400580eb172605a402d8d4705a61c746498d5303464df20cbc35d001606365f9863d0dfe2b520c2c3c7073e0fd443b81851a8e03ac0b48b92830b207c0b388d1016505a60b3805b0b2e13a427b800b023235443c187bf1aa64e141e18c9302960a6a08ccd3102ee11da075c1c102cd03866858ced1a9e038400587c91aa2059c0e08b930f86067c6a980d51a8d03866858d4f0aae03463e48d50816707045c940b191a2351a02dc05b15220704058405b8162071c56680b315d2016c3e18ae480b70384573804d151602cc5748785159a0f2c02d80b101a22b241ae875d15c203ac6988adf04d61b5c08c92f1155d04661ae82ef062a16441a0825d031503ae0708ae700b602cc57480d115922b341ae875d15c2013454585b70796052c0bb81af08ee208447f8ade81a30384573804d151602cc574805b030a24b40758adf11761b141b3837b06f22abc56d84e301a2204c5518677157103ae05880e115ce166c0268a8b01662ba402d88eb1026207c748893f0296034c0628aaf15460464075838b157103ae0268a8b01662ba43c28acd0796016c0588245033606ea062c4150dce17bc3998051018903860598ae90f7e2b32059cacd00b602c42de80b315c203845728519270a1cb40e28ac915160d74075818d15ce05a483f8ade831b02c416483790706166c385811b226d03860598ae1159a016c058804d15161f2457391a301aa0b8a059c0b10b7a2b3402d804d1516038457287c906c6067c29d8ae715922b7c2cd80f30cb6039c39c8aaf01d6094c1d98adb019a158c0598ea881d72abc56683cb032e02c2070c04d151602c42de805b0a322b24353885d0e2a2b7c3da812d06f22ae445d86f30f062b9a02dc0eb00b62ba40d8800a80b7016c57280b1038e2b340c680b10016071c56683cb038a2a2c070805b15ca166c1dd8651226e1c1437885dd15be2b2429d836115c2046c557819780da1c8c0dd411b823621520c6c7c915cd038607080eb831a2b32070c0b100160264573805b0f922b9204cc59b054d016e005818501623724573818d159a0e840e28a8b0b2a1efc57485191592069c410881508d6068457085b5037a1dec3c0872b0132038c02d40998162002c0c681c51b922b9c5458185159a0e842ca87bf15d2146456481a71042205423581a115c216d40de8197024e) (q (ReplayFast.packedGroup 6 0x8541028f5122f63d32081cf4902063e6a051c2cd09ba028c04d80ff0c46092c0648379077e20d445e8a8681470b3422c91650512026a024c2051e4100760118189038a046c1668187046203343278ddf01460074137804905060a2c2ea81a71176176a0d3c11b030e008c0c481c5046209bc5fe8ddf059a033432780a3003a0a2c0248283097212dc8fc8047009616ec48784c704fe1e2c97586990d26160436b91b509e60a340fd800b034e2f5c1358afa834f2f8c5ec81c302ca069a146c76b05172f8460787c3181509fe0118189038a08c4066811b030e377c166864f014609ee00e85da8093046c0c48187004607141188ddf059a033432780a3003a47e40248287077e176a137c187004606240e2811b0462377c16680cd0c9e028c00e826d8b76175c2cd85da846f059424a42318836008a0c3c023038a061c01f80950a9e193a112c211041e3f5a0edc20504223f520c3c2cd0312008c0e280ff044a026c12584dd0c9e39541bc84c703b628ec2dd85d5046208dc975869904c60b142648a31256a061c32685130a562ff4134c2170035098e25a91b507f108de0c485da84630b340c4809b01fe092c01181c50c9e39541bc8a3b226e176a112c1890046071404d82cd01fe106c26186bf049616ec32782251caa01d41bc8609026a19bc1638f10844b012c05041ef840a3ca20edc24b0946032432783791ca907067cc820b1f3906260e38022814316ec38680a123ad05ce4588d2681ff4b745f0409b86162f82041c2051ea100c622c8034800700b40018f34805b00c404d846320c218d4016905b0eea020a04dd31b005a00c404d808381fe020c44a40ff805a0894018409b806201742338641209e08b40bd82630f72026a041d15b02e5019e0b6912d046d0176018846508c2418482e905b00f63f8c02e803108ca418482d877508c2417431a807b1fc605e480d817300ce062202ec52302f2406a018c03504224184102905d0fb2022c2cf820f00b2126c22783491cc600c401681ee806316e471b402d8a4609a2001c21520b6000c833802d0106406c291876d02e622a48de826e800700c482e802d0106406c01a800300f20d2473186270d92076c287845f0c8a1ddc82d839d0e1e070402c88a104f603a41dd904f05ae317c1a280ff1f5d00b6041901b0a4600c482e805d005a117c118408384e605dc016c05d1fc600b404187eb22b609fc83384ff04d909fe001807900624174070861d006a416c13dc7eb22b61dcc364877702e605b428e84f50b9e03a4384427389be00d2137c05d02ee4a2480d4069835a01a2118d061140a18d40b98189a2da08c2018c0310007000c834403180f2100c23680310ea21ddc83384fb0c2a44b40b6403180f2100c2368645006a00c402e826f0cce136404190670fca1fac36491bd22b600541398231031218e427a9065073a19ec2cd81f284e71474291874b20360d3c532426f80f2100c236932d20ce13ec30a888922b609b60b6876d20b5000e3ac800284d305ec80d42638c7219048328479209d00661f1801884bf47f4982425d8b36035a12dcaeb015e2e22129c045033d00ae02284250b2e00aa128c1f921b509362918f6e848b08148554243840a430a0c4c437031105ce21b8172847710dc2094237886e103a0b6c43702d908c621b8432844b10dc21640a7899e029a111c547014d088620380a6843b150405342178a72029a10ac449014d084622380a6841f1104053420d887e029a105c43d014d081621d80a68403117405341ff88ae029a0e4c1c9026d02461e8809081f703ec56741fd99a21c4a002c3810009022e30e808a80e70a4403941fb9b9201ca099c3e3026506d630e85348043006c010815082d700d416483870c0a1704396878d228211540b5828d0fc606d20fcc44d014d07de00584d5186d07ce89b825b0f3d07be00d937702a107b6393889083d7148c290903a83cf137c88a84b283b711b407084e10171075e2eb803483ab166401a41cf8b0207362dd80348393190c33883bf10aa1b2c3d141c397b62bd40978bc8837f142c3ce41bd85f6090203ac07508e2029a0ddc48f174506e6245809881c311bc07080a6834703447c8848b1f25068603a80a682cb10140534019977a0062053c0a71a0a071c0b240a7806a106c01a81a300b606e46738099014e068469d87c91a79029e0538035037603cc69f41bb814e34fc0d08d3b037600d41f883e70522002c10b8c8f188a0d8c19041b9873e0f1c0d08d3b06c206e416983f510f2205465f8098837306ec64741a1836e013459f81bb006a06e428c8ce707e2085c6478ad9013232fc40a8879031633046e481a0837744fc0dccd3f014f029c1f881b8814f00d405381b7883600d2053c0a70f8634ea0dac77b0cb21dfa0d8c0af0131029e3d481c11722029c02d41ad8ace15ba0d3d00d0f564042053c0991a7e029c6e4800b167e32fc4098815103e21e419e8c8f17d63a440a5859b07e2065c67388d10316006c88c88930261068e0e28b3e834307040e2841b167e0f2404c8b9100b632fc06e8813103e2ee40d588af02a1067e2138deb0849059601181648337092c00e419391d623dc2c74185801606146be86df1abd06361209337046d061636d86dd1ac103ae3c580ea815b45740db80ad165905c65988b610f7e2d7a0b5c59702e1) (ReplayFast.packedGroup 6 0x39401a41e783ce00d2010c021006906b60d68034833f067c01a428da55200d208cc1190069035606a803481c7038c01a428b8c1200d2098c13100690a1621c80348507177401a427b8ca200d213bc4a1006909be2a7803484db4c4401a4085810a00d2133c4870069099625e80348493107401a40e981d200d20fcccfb006907de68b803483e34bc401a40f381e600d20f1d1fd006907862dc803483bf165c01a41c789ba00d20e2c5d50069070e2e980348343167401a419d8b3600d20b7c2cd09aa007205bc0b7006905760528b8a820f11b40d040fd896600d2075c673005e19aa031c62300c501469a882890c4622f200fc2dd1cdd002686190cf003e4012000c16f006a071c0ae819d020e17b478480510002002406b81c70baa13742df86a100320efc975913710aa1b24448401985ce03e2004c16f006a041c7848051038e175426e815d009a070c3508009019a1ae400c82eb0e82068200cc107006a13742ea815d03861a84000816f1e12014407c4009838600d40e381071e1203ac2ea816f033a16fc00c83bf094e44dc297873b10a900060b78035020e3c2402881c701d6175426e85ed02ba0b3407e80090002035a004c2cd009a033404d86b9101100061f18001115a092c1df800881fb0b3401a81070baa13740b7819d038e16fc036800103860efc975913710aa1b2407e41c382de00d478481c70bda035a06fc0df05a632c20d3c1a705a632cc3df8cb0834f2cc447c8d28833b1d0c298402d805a42dc7fe847f2149061e870820b21b1041e01a81c70b7e041c2eb415d82de065204dc09b00b50146339802f029e0144335414f8ce600bc33a410b821607e410590b0821742a40ff90aa81cf142499d404f8936013c2838b9a80cb08d411682c280c31b5c188827680bb029c04c402f805e00f60e38034805f186430d86670cca018401a931100ca00bc11a803d0f2a092201ec61b0c3a08c2017c6650c32186c01a931101ae44fc030861d0cce00bc0ae80fe805f199430c861b006a4c44017805b01ae44fc2dd80610c3e1874116810b06560f9c8d180e7033a054425c815d00ba072c3b98cd5061e09c484490af1f9205e401e9229120240e441f8bab029e07c20aec77302e5042e03286650c32186c01a931101ae44fc0178061030e042c1f9806d02e6337c12c835f03ed042e3b9861f00ba01e430c861b006a4c4426e805b02160c94163812718c60994133815d038a051a085c10b19a90196332861b0c3218740308667006a4c4406b8065046a44fc3b9817304b9067619281791af1019630e8619021101863328667005e187c30e86190c3600d498884dd01ae44fc03290c120e209ec11a822d2142423c036825907ee10e40308fd080cb00d433286190c364c44333861d0386090a017c1870c32186c3328035262200bc86481c3219500be332802f006a071c1f987731a4d00be0c3861d0c32199c032802f0069019686b90b3046a08347aa402f8c3a061c333802f213a08d4137402f8c32187468b861b2622187c0c380590cce199430181df046a08ac017806503c24c748dc81e31f42096418680cd033a404a032c83111ca20ac45f86190c3a186c988861f030e01643328603034e43648488795061e1d9c3708cdb0bbe0c9403281772085069e30c861d1a2e186c98881870cce1994141826d0f2a069a141c1870c36199c3b381a684db34bc43f41dfa15242d40ef87670f2a0c3c418887f11ca13d437141df84da077c13090a884ff0c940c2427ba18208347a240d986fa0de406c82c284e328fc02e40d989720362137d0bd041a3d0a0efc26d03be357485e426d807a021c356931d216a0984872426b86f2437212ec205215909263b38d7c848b08148574231842a08147a74225840a426a109c2051f89070e3ca87651af906ee10282151e8d05ce0b9805a834f08347ab41a3800608d479b419b827a2cc20c3c6670c32187401a84cb1a2e04e604c80a700b504ae89f8c86825308547a64115842208547ac4109842a08147a540378be2179401b81f2805f0164017803d1e8d034606881bb0345041e8d1810304ba00d2081c73502de202a080d03503fe40ca07fc215040a3cf207cc211048903661bc87fa819316e440f8249127d008e29086ae803b03fc166801d0336026a00ec01d04da008a00ec02309be0072051c78121fe06d420e406f820203e40e0401d81460074166806f020e032452380e081930b3400e80a30312026c03780d901fe092c161838306f20fac0948285021201d406481030d3a035a084c18901fe026c12582cd003a028c03780d9058604a401192f9022a042441a4115831203fc166809b04960074051806f01b20b0c1c18379050a19cc08191590045040e76d9279093e4bda06cc0e107ee4c32037c18901fe026c12580a3003a008c166806f025603641c18379057e04a4142850100860aac0be82250646040407c82710382153c21240d9859a026c07f824b04260efc13d406f8496386452e806f05120a1404a83bf008a456441a40a3859a007408a80230312028c0819159013603fc12585d5027204ac70c8a5d05120364142883506f2033a09cc24b0b7612e453583790c4a04e413192ea8257092c16282c315ee1d52081c02303120074051812b04220814081412b81fe026c01182cd0ce6374c1fb812b261a)))) (q (q (ReplayFast.packedGroup 6 0xb34036823903ca01fa004c005012600040f480070ea202340be819f02f600241178205042242fc804904520ea424c19887168013001c049808d02fa067c07c400782f6078400281ed00b20714049808d02fa067c0008089009a046c01e802f0cbe047c00a847b01561e9c00981e103da00bc32f801504aa047c23d87a7046608d40b581ff0a3a14c43bb83250602002422580d301da0fbc0038245048601b4067806100b5001e1198777046a01e4003879303e201b4112800307260062003c233046a1d4403c86a504b2001c0018019010e20c48ad84fb0301001e003805b09f601aa003c05b000e0186265807907e62cc469481b10219002611985310eee0c940f081ed005e197c00a823502d61d440ff825701861e7c25c800904660c9411a815d00b60184039822504ba09c4109879501ba31b2039c29b00d7326c169829e80c308b4119823500f200640308007a0d640f40038ffe80c30fcc69487952016411c84a806109fe14ca00cc1a32062001c7fb4009848a090c1f98b31053e345446f800a800b024c0bd82a500120014049808d02fa067c044817b009a00f465584f1094e00640094009800a05f4049808d033e07fc000804d007a147435480730d0e01ac0c2800919fa357c66a825106ba064c599407382fa024c046819f03fe001402c8001011205ec026811b007a01ac2788013195613bc29886a909962b9400c8bab07fa195c03a864922421ad40394075995615dc298807910fa1a1406980ed02e603e404b822f0c5a10a2039c105002901ae0be8093011a067c102876f0ee642fa002c05902fa024c046808902f6013408d803d05f2026400282a500d6067c0ff80130032016c0f283b70c22379c142824704462e6406e8c9a80d7067c0ff82a50026132c03c801903ca0edc1fe8611050e379c142822903b62eac02d8d5f01ba1634643806b162d0016044808d05f2004c0be80590126067c000817b009a046c01e807900ea063c00281c5099607fc0f082a508fa00642c081e5076e13bc192831f0c421c241c1885500e614c41b6864d099208e406980ed059a07f45d5805b012f04442db8d7e80eb0264044808d05f2004c0c7817d000a01640e284cb0126067c0ff800102f6013408d803d00f20784152847d0b0213bc00c81e5076e0c9418f86210e120e0c42a80730a620db432684c90472034c1ad80ed059a01bc0fe807504462e6203ac05b022202bc2db8b608033033435c806d003101be3b98ea880d708e4166806b02262b7462c406b815218440cc405f85ba1a3202cc05b02fa024c046819f03fe0264049848106960234014804d014e01bc11a823300b2072c03a822102ca01ac12c8289010e243c0af809d013e20ac41880970292456c0648fcd200205ec02f903e819314743b9818080d7024c0268029011a12041a580a700de08d4119807502ca0164000851d019a01ac0688087185206244188c3322b60d840c04075890242f403a8f990512457203ad0d700b242a413081cb121e057c04e809f012e3f4c0a49007007207740bd882b00be410a037c093014e12041a58029009a01d4064814504163f4c0b0806f0452042a0a2c09309020d2c05380c9009a00a4046890f02be05140b082291c3242f404f80590292002c186900682c3024c053851d212218dc85e817d02f6401c83b9042828b024c10540c9812612041a580a7012601f610290d480eb120404e821102c1018e2c8807d0a0501760f081ff049205dc0a2813b24b1015e0be807480530784154805b03c20a2c02b802901920134352823700c62bfc02e807502fa0264863818716ba02bc0e0828104fd018e031821e846f186409b869f0cfa2eea10fccab02f603820a0c1e1029e14aa031c4ef0aee015c01480c903c22eec10f810302f6018c04982a7016d040e23782fb067d00a601481f880af03240f081b7010a0a2c02b40c9823600f40f0828b02d605740b581e10516092c6c0824b03c20a2c01e8d2903c20a2c02d824b053206b40eb81d50556040c1ec8237073e0fd467f809906ba32fc0058813028222f406442ab87b216dc0f08877103e23ec748814b0a5e1c5415587ac8533092c0f0828b009a2d7a125c24b05320ab4042868700b61efc01e81b71a2a02640c9884d164a002c64288131b3605041fc80c8855b013414c87bf007a2cc2155c6ab01910a660b581e105161a1c026808503ae15a40ea8b611ac6064c0058141117a2eea125c16b03c20a2c08d803d02b908de14c82370f7e016c11b82d502d6319c1698cb304960a640268b61181e0b3434381e1010a075c6b181d5032606c400588f91b3644440a086d707f231d426142378532016c0b581e10516046c01e8687009a0574598808503ae075408181b1003a23e423586d71026206456a8781113a04e409b80c91a3208dc688429983c20a2c14c803d1a510a6602d816b03c20a2c08d804d1b022eb45af839f03ae075404c83650632204a128c35f06ba34b20ffc4e90531061e0c381ff04a10aa60ea81d6854f18641d542a5829e14c204fc0cd013e43ea151c20f040a42a2150c61b1a3e1dea14fcd150537059404c425397b6085c5ee403584a600d2034c0690069097e12f8034805700ac01a40a3814600d214cd3190069028605080348193032401a42978bd600d2149c51500690a46975803481cb) (q (ReplayFast.packedGroup 6 0x49e09c803d03f6029404c80ed017a0f2c2c980af030e05944098819103e200444e8495092615742af8189035e052c34383b700c623342ed40638186044c03c817f024e018c3ca8cb080e306dc01e827301ee029404c80ed030e204c40f816d03a201c41e5890b01a6079a0e8c0fd0ada15ac13981ad01ee00f445681cd01be234400d416d836e09cc07b8099030e204c40f80a5079600f40d6816d039a006c48588d101a6037c20885da839b09cc00380292442042412b86630ed505b60db827301ee029401e816d00e3006c0038071174a15620b6c27301ee06dc04c81871026207c1e5803d1216034c261921324e2176c3888ad481bf17cc67f40c381861efc06f40e982da058a06ac19d01d203f406a4023804614c400d41cb85d60d0c1734167855e0ac40b341bf802232e2072c1cd037d016e072805a819f033c02d4059839a01620e4c25b00b5070e3e9805a834f069c02d416f82de016a0a6c14d00b507060e68262837b0c2c02d41bb839a07b20dcd15d00b505a60b4805a80ab015402d40b5816a016a0d8c84d00b5068e464805a833f131c02d41978652016a0c9c8b300b5063e3f0805a831b086402d41899786016a0c3ccbf00b50616592805a830328b402d41799772016a0bac36500b505c60e691b482db0b5402d40af815e016a0b3c1cd0989044e089805a821f043c02d4161839a13220abc2d300b5037602d8c8702ae03741ea855482af016c0b9880d190d01f6016807c8187030c02d4097812e01ea03bc17703a205f403b414f8eee053a0a6c1b101d9028e0ef80a2806f067401b407184e601c20a2c19d03e504fe2b381c8823b077c08e401788ce005a09ec3d90bf504be0ef823e825b067415c412b833a0a52073c6cb01cd04a60d0816680d71884035412383be144208ac19d032d04460ce8122815b02b402d410d8e6201ea085c74102fd035606a816b00fe001c13b8106821309cc2374105807a44fc173806d009a03340168f1d04e60852080c4cb165631e40b98b8710462b2a07cd1890f3a1e0200ec01d00b503be077805a803308b4323801881ef067403940ef98ce0b5469540e581ba04aa065c13d1665030601e8d2a81671a4c16e81e5037a063204fc1b70131023e133807a811b00f406b408b842208546d6408582a6337a03dc211007a006c1028523208a05ec083406797562e2c3e18bae808b02cc5c5403b83be053201cc1cd051900d62348034805b00b40498038805b083c0164039807600b4265803d007205ec022819d03be075406580bf025900ee01d8039005a132c2334045899601ca016c03902fa011403d827300590116016803d08c205ec00386b3003500b600181c700720844858400380ce00ec0be8045005610942758505084e4594003817b02fa0c942f28003007a006c01c86130b9a1d2c195802d01de0c4c66a4067807a001c084403b81f200e601e8105007200ec0428100807700e40bd86b30a46081481881c70fb100e6232803902f61aca01cc46302f6022c23180f709fa00ec232808f0126013401c8603047622248ad816d0c3207dc3b98765018100e6045803b09fa1acc0f586450cda1d4401c8067013e1234126403989fa12040ea81f701ca15c425781f5000600e4033408b8a4640c2042c4cb007a118c045861d011a021433a8109803605ec0f54105800e006a080c4cb054503de01e817d000e006c0bd861280f742a4858909d00f63fe2068c03d000e006c08d807901ee132c02d803d17c22f5c5b280250b6a002c11381fb178e44fc06840f7807a1e04003801b023605f45f08bd716ca00940a9800b020240bc7ef903503f61bf4047807b01a2097c81840f1833a1a82076c03d02e1034601e85da819f00f417580ce812b1d241f1920901ee0254383407f829e01fc4da40cfa2ba0932064c2111ec5030e1698cb28183187430d90c30c3206e486840ab8a42148c7ba40a787960f32050c03d003502061078080813f47e4050409783fe06540bc8106812b1d2432487450da20d42046c1b7008a0d2c044cf5d1dce109a043c1f10ce209b2027c04f04020834768404f9b5a082c6d14041842a01041078f548083085408a810911c23c946d980411e8a070c0278f2f009a071c8b28f3b061a016c04c800b0c224572027c04f036902061028f9880ff190c075407d842a08447a04075840a04a2039c1cd03ad01ae351869f04ea033a034c8350d4a04d4092823508150186290852320910166083844b063900d610781ba801307840608529031e0a3a003c009000e01140be803502f601640044035806a2a74137405988c201a200cc673054219ba004c009016e05ec0048cab0ace078423281d6801305ec2988007099a002200bc211041e01f2004c17d001205ec0038001010214741028211212642fc0ab90448027003c00b8094801308141089008800f00140e3800503aa07840eb400581120234049801900260014003877f0e621e04000804d007a002409881fb019a4e2435c81748013024c02c8089011a0064009818f000a001c3c086d702d607140be819f03fe05ec026803d03c2002407886b900be02a465580f91462139413186fd00160264030829f02ca04fc6b1406180c20fcc10890be80c32cc468a812f00c500660bd84f080130014003878102fa024c046819f03fe000401e81e90012) (ReplayFast.packedGroup 6 0x134366825701da02940c383cb1026207c46788d10296037c9c080198b9a074a002c011036e00f400e804d000a09cc07e85690b06046c04c801901d2008c01682e705d6059c33488b8805b00f400d81b901ee1a940668f8b1f1a37446ea81630d6212140ad8147199e139c2da93208047024c175802c800b00440db804d019a007409c80f9013e06e401a8215000a044c0118165000e3c82002c04d019a0fcc0de80051e3d00d60db8139009a027c0dc801d007a006c074821700e2008e3ff8815030e2d3200ec03d036e00d407e81a1015a09cc07b86a50b06008c00d811b003a03b40ae80271026207c47d8179190a095c0608e91127e052c00a80d307c6130c17f86ab112e385409e401d806a046c00e4035807a008c00d82171a29008e01e811b003206dc07c804d019a02b40038040803306dc13981e7035a241491088d9039a2e92009c1b7023a028a008c11b007a004413980f70026038c33485da802b021400d4013816e09cc13381b7017e09cc07b80fd0cc6078c0f3800f001a012c07a826701fa09cc0db81e7152e0ad40284011802a06dc01e80110efe1dec150801301f22ecc0da8f5d0d8a1bfc0948099009e0574076817f1a56052c7488821102a06340c28cbc80270054008877b0efe0a840db803d0026006432f81310132013401a802302ba03b469581c50086321416e819f038201d43d582150105008e3bf82a10ef64b144da8387011e10ba00cc0110efe0a8401e866f08b6176c3bf82a10cde17a43bd803d03f61b14095806304a5004e00881b7007a004c3628d15013205ec003816500c2006a009c01100461dfc0db803d003208d40268013029a057c0bd8007008d00660088023007a176c0088023007a057400c803b036e02643bf8233045a0a2401f804d01da193c487809d07fa0b046428d2b008706c4694403b8022008c01e877b0dae1dfc15081b70d0e1a7c45e8135049e08d4032803b077a05340d38002807706dc09a822d046a0a8445e8687007a010c034401980461dec36b877f054206dc01e8379003200ec3438069026a09f41168043809a02a404e802d058a069a01dc1b70efe0a8400c8379004600f401d865f002601340af814d010222d42158043146207640bd80478156006a01dc66f024a08d413540198c860062011c77f054206dc28d845b258a26d400cc12506f20e1409b88c3050d00460db804d0022006401d802302d644fc392807b0542086c1b5842f08f646541bc81611bbe01a201dc1f10262053c0864023836e001c01e8019003601ec0be87770a2e085c05e401981f217345d94011809a06dc01e802301f21b142e680990a6a0064193817f01da05740908011014600ec09d808a8023052c0db80f90b9a109c29a803d0036004439981d3069a047c23d80470b9e022c07240478d8a00f418d829301b615ec1bf8c1f119e0e64410881502e9008e02681b7007a041c1508dd30eee07c404c802302d62bcc89f872504360dac217801b08f60e0c03a8161105e034c0d28ddf088a01040e480af01f62c345918b1b0122054c14e82052059008e0db81070eee07c404c82310c8a374c026803d029a05740208215008e059405e80a30246145c275924d0e9e016401181ee808f06dc020890f006a00f4083877703e203b40e280990b26060c11886450542047c09c8da31b4a015c05e804909fe1cd47968181249a011c40c8059029220040b7811280af00f40518517003605dc2918f328047036c011404980364dac2da84e7039e11cc2ff4041842a0122011c041018a1e546444015823601340db80150a3601ac02b92c5136a0e1c044813901f21dfc3bd82a1085e008c047c4b5038a05c2011c03d004605ec01a408981c61dfa02bc0150a3601ac00e80150a3601ac392845b227e2bcc0b581b701f201ec150866f0eee0dac10d842f07060de423d919502c220bc0d28afd1bbe2e940a4806902fd0076579816b036e09cc071801d08e21e0402b81bf02fd0076071913f15e600f40bd8093003a0ba406840578172015a035c16b036e099c00c807b036e099c00c863d0272026489f82a106d6013c3bd8d4b0e2a1ebc035808901a60582035c267036e00f431e809902d6006c89f8af300d502260c981c315dd01ae02e8821102a061c39e405d82f2234463b404f8dd604ec21789b480332bcc0b58019036a1f646298f5c80332bcc0b5877f0f0217342878bb318a6109a00ac1b7002a1b1413380a5013203b409c83cb0b2602bc0c388131032207c400889d0032100c249855d035e052c0ac808880330f2c13386c5007a01ac027801b11a2037c047805d02fa006428b85cf06ad017613386c5009e023c15081b7027205fc0a1805d0636036c0618071842a044a02ec03d0036077c2e780e706ae191c200811f015611ec8fb81ce809f099c0db800701460174027811c80d7052c0bb88cf03fe006a00ac1b700e203e400a813100d603fc098865f17f903fe03881b7024e005401e80f903e204c4096812b00c609a2035c10d0efd018e2f781b7007a3c2400388930e623b7c2fc81070af604fc32f8155003a03fc17482b300d5005603881b7027200f4052809901da02f41e58593015e061c0b288131032207c400889d092a124c343855d0abe06240d7814b00c6095c10b801b000e224c0dd80150542176c46e82dd0481))) (q (ReplayFast.packedGroup 5 0x85c005401181ee0042005c00b0006357a008c00d0006054401e804d0196035c0db913f0132046c02280111026207c0bc8cae802302bc00580031abe32440c28d2c801b00340088007021100460db800d01fa06741398a97000604dc007c03d04e606b491080fd152e067406b80070e6e4654081400d809a000c0068141023603ac2f886470ce600bc03f81b70272002c0078037028a129c343803d00ce001c99880b3059a004400a400f80fe0232006c1b700160034070834b002d0036026811b007a06dc09c800b0006001c08380f1022e109406b8099008a032c007800d227e02bc0b980f50192006402d400b8006302c133800b000613a40a081b704ca32ac04b817b011604bc0bb916503f200cc326823c801313a40ef82651956025c0258008801706dc01e80030036004c89f80d70aae007416680b5077e04ac14886990dde0fe41f480671a4e35fc005871d181621c467e401d800600740268b5c803b000c0098267003644fc69380990236029c0338139030e00744098079103e23444678cfd029605fc0a18c0b040e02549c0401d815e061c56e81128027006c1338139000605cc026811b0026026406580451a4e00660e180c5195d004e00182670272046c009804d03be01cc0b9855708121a1c00a801916f62e545c08af1018e061c5b7881501e621e40c581008033000c00a8389002601340b985b50032325466380c5004a065c67780f3033100660018015002601340b98019033202bc0798b21004a2caa00cc5b5000600541c48013009a05cc082819701e60314080802518d500560268173171a02640d180dc802701340b980671a4e00465ae8caf000b03140e1809880070044002800304ce06dc01e80130232028c305819f0d4a100412b82e68007046c0268039036e00f400d8003013202b4082801d059a01b404d80230d4a03b40ae82570b26009c2da8813103e005400c8132802b006c0ae88d1002a3a44671402384ce00e40db884911761bdc6a1811106fa036404386cf0b92156a00ec0030039005600a815c803b06dc01c804d007a02b4082801b0236099c00e878100f601f437d850f0a0a4594015842705ce0bac0bf81cb041245aa00ec03d0272013404c801d01a602b410a81130ffe2054183832f07b201340568099019a1ff43ff881f102a234446782790296093406782e700be08ac03b810a803b02b408787ff102a0cbc0c78306800706dc04c80e9007a006c0db804d019a099c0dc801d0006085478e401d836e00e402681b9020a03341338139007a0b9c175801d0d0e1a9442488bb0ce208d4115837906fa0b2c069810f008213043ff401d8236) (q (ReplayFast.packedGroup 4 0x24fc069811519be054c029801a8013000c0058191015a04e4695818f018a033406b8099186e32144148813103e3a440a58be1022a337c0a9801b054a01ba003c00b0796001c004877301321c8c63340098f86002a003c00b0f8603ba002c001052e064400281b70199001613980050052000c00780058006054401e83ad000a00c404c81751026207c0bc80d7001a00546424005836e1a92000c03d000206dc00480050352004404c8d29190a06140d888131a56207c0bc800702a100460db80090019000600581b70012001401e821d04460544000800d013234a468a8cdf190a06141e880c51026207c0d5814b03290036001913f01ad002601e8297000a0264057800b00061e2c10e8223014234542748141001201ba002c005001a0efc13d80f30022017406a8020800b003489f80170272004c0ab8004802f00340088015835244fc003815102f2004e00587c9196100464108815030e0262003c267227e09cc0f38ba5000e1562006c00b07e202ec005839f07960efc006801101321f0c095829104ce164c05781870d0e1a4c34c86ef0272204c40c8815068e207c44e8879092e0fd42ae8169181e241c1fc80d3003d00463b9800a801b002c0ce80990f8604ac03980fd015e061c6b18687099620640b2820280170034050801104e6) (ReplayFast.packedGroup 3 0x11b000200f45c580010006013457740038006071c0024003800202640578187102a21e40038b850002002c00180b1000a03cc0824007801600041cf8003078e0d841fa913f0325000e000803d0006019a002c03d0002000c07b80448003002c0268773000200f40038b310f862d8406a913f01422c54062805506de0e640d98004800f000c0cd400585060f7a000c001000a06dc01e8139000e002400583cb0ee644fc04c806d0e46070c0628c1a801304e40c880cd015a002489f82e7020a3e2a004d13f00d9001e001800701ae0024036809b01de342c61b88291026207c0018e910296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39262 : (runProg 6 (evenMask 217) (s39262,get4 s39262 0) p39262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s39262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R Z7240 u92 92),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z4492,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6118,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3620,Z7559,(R Z164 u20 20)⟩,⟨Z1140,Z4722,Z1140,Z1140⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6410,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z3883,Z363,Z363⟩,⟨Z1304,Z5092,Z1304,Z1304⟩,⟨Z2156,(R (R Z5704 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2989,Z6666,Z2989,Z2989⟩⟩,⟨⟨Z618,(R Z4254 u20 20),Z618,Z618⟩,⟨(R u93 Z1488 93),Z5244,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z6954,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,Z7312,(R u65 Z29 65)⟩,⟨Z988,Z4534,Z988,Z988⟩,⟨Z1756,Z5438,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6182,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R Z7638 u92 92),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z4793 u20 20) u72 72),Z1167,Z1167⟩,⟨Z1962,(R (R Z5573 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2782 u120 120),Z6454,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4014 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u92 92),Z5124,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 (R u35 Z2197 35) 44),Z5744,(R u44 (R u35 Z2197 35) 44),(R u44 (R u35 Z2197 35) 44)⟩,⟨Z3023,Z6721,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1504 29),Z5300,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R Z5988 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),Z7013,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R Z7347 u92 92),(R u65 Z63 65)⟩,⟨(R Z1041 u92 92),Z4588,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u44 (R u35 Z1823 35) 44),Z5467,(R u44 (R u35 Z1823 35) 44),(R u44 (R u35 Z1823 35) 44)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6224,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z290,Z3767,(R Z7692 u92 92),Z290⟩,⟨Z1195,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1195,Z1195⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5613 u56 56) u120 120),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u103 Z2833 103),(R Z6512 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z499 76),Z4134,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1386,Z5156,Z1386,Z1386⟩,⟨(R u44 Z2250 44),Z5786,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3044,Z6823,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4354 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z6030,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3270 64),Z7099,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7506,(R u1 Z100 1)⟩,⟨Z1108,(R (R Z4678 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1857,Z5502,Z1857,Z1857⟩,⟨Z2664,Z6350,Z2664,Z2664⟩⟩,⟨⟨Z317,Z3830,Z7805,Z317⟩,⟨Z1232,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1232,Z1232⟩,⟨Z2067,Z5660,Z2067,Z2067⟩,⟨Z2968,Z6564,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z541 76),(R Z4190 u20 20),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1420,(R (R Z5189 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u45 Z2307 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u44 Z3062 44),Z6893,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z906 u20 20),Z4410,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2498 49),Z6072,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3335,Z7202,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7251,(R u1 Z9 1)⟩,⟨Z968,(R (R Z4500 u56 56) u120 120),Z968,Z968⟩,⟨Z1729,(R Z5411 u20 20),Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R Z6128 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3637,Z7575,(R u76 Z175 76)⟩,⟨Z1144,(R Z4761 u72 72),Z1144,Z1144⟩,⟨Z1934,Z5540,Z1934,Z1934⟩,⟨Z2742,Z6426,Z2742,Z2742⟩⟩,⟨⟨Z372,(R (R Z3986 u20 20) u72 72),Z372,Z372⟩,⟨Z1315,(R (R Z5098 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2172,Z5718,Z2172,Z2172⟩,⟨Z2993,Z6678,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4262 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),Z5259,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z5956,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6971 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7318,Z35⟩,⟨Z1021,Z4544,Z1021,Z1021⟩,⟨Z1762,Z5447,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R Z6190 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3725,Z7644,Z247⟩,⟨Z1172,(R Z4803 u72 72),Z1172,Z1172⟩,⟨Z1968,Z5578,Z1968,Z1968⟩,⟨(R Z2786 u120 120),Z6470,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z465,(R Z4030 u72 72),Z465,Z465⟩,⟨(R Z1359 u92 92),(R (R Z5134 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2231,(R (R Z5748 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3029,Z6738,Z3029,Z3029⟩⟩,⟨⟨Z724,(R Z4310 u20 20),Z724,Z724⟩,⟨(R u29 Z1508 29),Z5306,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z5998,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3211,Z7054,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,Z7360,(R u65 Z67 65)⟩,⟨(R u29 Z1056 29),(R (R Z4606 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 (R u35 Z1827 35) 44),Z5474,(R u44 (R u35 Z1827 35) 44),(R u44 (R u35 Z1827 35) 44)⟩,⟨(R u113 Z2612 113),Z6244,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3795,(R Z7707 u92 92),(R Z295 u72 72)⟩,⟨Z1199,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1199,Z1199⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5634 u56 56) u120 120),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u113 Z2921 113),(R Z6520 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z4146,Z510,Z510⟩,⟨Z1403,Z5172,Z1403,Z1403⟩,⟨(R u44 Z2259 44),(R (R Z5807 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3048,Z6842,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4366,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5341 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z6038,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3277 64),Z7115,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3586,Z7510,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1116,Z4698,Z1116,Z1116⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5517 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2674,Z6362,Z2674,Z2674⟩⟩,⟨⟨(R Z326 u39 39),Z3855,Z7835,(R Z326 u39 39)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4900 u56 56) u72 72) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),Z5674,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2973,Z6612,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z545 76),Z4206,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5211,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2315 109),Z5854,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3066 44),(R Z6906 u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z922,Z4432,Z922,Z922⟩,⟨(R u93 Z1593 93),(R Z5376 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6084,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,Z7207,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,Z7255,(R u65 Z21 65)⟩,⟨Z972,Z4510,Z972,Z972⟩,⟨(R Z1735 u33 33),(R Z5415 u20 20),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2529 49),Z6148,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z183,Z3644,Z7589,Z183⟩,⟨Z1148,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1148,Z1148⟩,⟨Z1943,Z5554,Z1943,Z1943⟩,⟨Z2768,Z6434,Z2768,Z2768⟩⟩,⟨⟨(R Z378 u16 16),(R Z3994 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1323,Z5109,Z1323,Z1323⟩,⟨(R Z2183 u108 108),Z5724,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,Z6683,Z2997,Z2997⟩⟩,⟨⟨Z671,(R Z4278 u20 20),Z671,Z671⟩,⟨(R u93 Z1496 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z5966,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6982 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,Z7333,(R u1 Z39 1)⟩,⟨Z1028,Z4556,Z1028,Z1028⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5455,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u49 Z2576 49),Z6204,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,Z3733,Z7661,Z263⟩,⟨Z1181,(R Z4810 u72 72),Z1181,Z1181⟩,⟨Z1974,(R (R Z5582 u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2809 u56 56),Z6478,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z482 u12 12),(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1368,(R (R Z5144 u56 56) u120 120),Z1368,Z1368⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5757 u56 56) u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3033,Z6766,Z3033,Z3033⟩⟩,⟨⟨(R Z748 u16 16),Z4322,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),Z5311,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z6010,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3258 u128 128),(R Z7084 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,(R Z7490 u92 92),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z4654,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1832 44),Z5478,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2628,Z6256,Z2628,Z2628⟩⟩,⟨⟨(R Z299 u72 72),Z3810,(R Z7724 u92 92),(R Z299 u72 72)⟩,⟨Z1204,(R Z4859 u72 72),Z1204,Z1204⟩,⟨Z2045,Z5645,Z2045,Z2045⟩,⟨(R u113 Z2934 113),Z6546,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,⟨(R Z1407 u92 92),(R (R Z5179 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5812 u56 56) u120 120),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3052,Z6846,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4384,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6053,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3318,(R Z7123 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R Z7517 u92 92),(R u65 Z125 65)⟩,⟨Z1122,Z4706,Z1122,Z1122⟩,⟨(R Z1870 u108 108),Z5525,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2678,Z6382,Z2678,Z2678⟩⟩,⟨⟨(R u103 Z345 103),Z3868,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1260 29),Z5070,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,Z6620,Z2979,Z2979⟩⟩,⟨⟨Z550,Z4226,Z550,Z550⟩,⟨(R u29 Z1470 29),Z5224,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3070 64),(R Z6921 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z927,(R (R Z4454 u56 56) u120 120),Z927,Z927⟩,⟨Z1606,(R Z5383 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6094,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,Z7213,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7307,(R u65 Z25 65)⟩,⟨Z983,Z4518,Z983,Z983⟩,⟨Z1750,Z5426,Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6158,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,Z7630,(R u1 Z195 1)⟩,⟨Z1158,(R (R Z4788 u20 20) u72 72),Z1158,Z1158⟩,⟨Z1950,Z5567,Z1950,Z1950⟩,⟨Z2778,(R Z6449 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z429,(R Z4006 u72 72),Z429,Z429⟩,⟨Z1342,Z5113,Z1342,Z1342⟩,⟨Z2187,Z5737,Z2187,Z2187⟩,⟨Z3006,Z6704,Z3006,Z3006⟩⟩,⟨⟨(R Z695 u16 16),(R Z4288 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,(R (R Z5294 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z5980,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3201,Z6993,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,Z7340,(R u1 Z43 1)⟩,⟨(R Z1037 u92 92),Z4570,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u35 Z1819 35),Z5462,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6216,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z270,Z3741,Z7680,Z270⟩,⟨Z1187,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1187,Z1187⟩,⟨(R u103 Z2013 103),Z5603,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2829 103),(R Z6494 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z489 76),Z4122,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1380,Z5148,Z1380,Z1380⟩,⟨(R u44 Z2244 44),(R (R Z5779 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3038,Z6798,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z759 80),Z4334,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R Z5317 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z6018,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z7091,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,Z7496,(R u1 Z90 1)⟩,⟨Z1095,Z4668,Z1095,Z1095⟩,⟨(R u44 Z1836 44),Z5494,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6274,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z305,Z3818,Z7745,Z305⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R (R Z4864 u56 56) u72 72) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z2056 u56 56),(R (R Z5649 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2953,Z6554,Z2953,Z2953⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4174 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1411 u92 92),Z5185,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2300 45),Z5840,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6869,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨Z900,Z4402,Z900,Z900⟩,⟨(R u29 Z1569 29),(R Z5364 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R Z6060 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,Z7150,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7541,Z141⟩,⟨Z1134,(R (R Z4714 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u109 Z1906 109),Z5529,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6402,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,Z3879,Z356,Z356⟩,⟨(R u93 Z1286 93),(R Z5083 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2140 44),Z5700,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2985,Z6658,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4238 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z5867,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6947,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z933,Z4476,Z933,Z933⟩,⟨(R u80 Z1646 80),(R Z5389 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2516 113),Z6106,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,Z7230,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3401,(R Z7243 u92 92),(R u1 Z4 1)⟩,⟨(R Z960 u20 20),Z4494,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,(R Z5405 u20 20),Z1712,Z1712⟩,⟨Z2522,Z6120,Z2522,Z2522⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3632,(R Z7567 u92 92),(R (R Z165 u12 12) u20 20)⟩,⟨Z1141,Z4730,Z1141,Z1141⟩,⟨Z1925,Z5537,Z1925,Z1925⟩,⟨(R u113 Z2720 113),Z6412,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,(R Z3978 u72 72),Z365,Z365⟩,⟨Z1307,Z5093,Z1307,Z1307⟩,⟨Z2161,Z5710,Z2161,Z2161⟩,⟨Z2990,Z6668,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4256 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5875,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6956,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z7314,(R u65 Z30 65)⟩,⟨Z1016,Z4536,Z1016,Z1016⟩,⟨Z1759,(R (R Z5439 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6184,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R Z7639 u92 92),(R u65 Z232 65)⟩,⟨Z1169,(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),Z1169,Z1169⟩,⟨Z1963,Z5574,Z1963,Z1963⟩,⟨(R Z2783 u120 120),Z6456,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4016 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1356 u92 92),Z5127,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 (R u35 Z2198 35) 44),Z5745,(R u44 (R u35 Z2198 35) 44),(R u44 (R u35 Z2198 35) 44)⟩,⟨Z3024,Z6723,Z3024,Z3024⟩⟩,⟨⟨Z714,(R (R (R Z4300 u20 20) u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1505 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z5990,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3207 u128 128),Z7029,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,Z7354,(R u65 Z64 65)⟩,⟨Z1042,Z4594,Z1042,Z1042⟩,⟨(R u35 Z1824 35),Z5468,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2602 113),Z6228,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3773,(R Z7694 u92 92),Z292⟩,⟨Z1196,(R Z4835 u72 72),Z1196,Z1196⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5618,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R Z2835 u120 120),(R Z6514 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4136,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1400,Z5159,Z1400,Z1400⟩,⟨(R u44 Z2253 44),Z5797,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3045,(R Z6831 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4356 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1552,(R Z5328 u20 20),Z1552,Z1552⟩,⟨(R u109 Z2421 109),Z6034,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3271 64),(R Z7107 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3581,Z7507,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1111,(R (R Z4680 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1860,(R (R Z5503 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2668,Z6354,Z2668,Z2668⟩⟩,⟨⟨Z321,Z3843,Z7806,Z321⟩,⟨Z1238,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1238,Z1238⟩,⟨(R (R Z2082 u72 72) u120 120),Z5662,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2969,Z6606,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z542 76),Z4194,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1426,(R Z5198 u20 20),Z1426,Z1426⟩,⟨(R u45 Z2312 45),(R (R Z5849 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3063 64),Z6895,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4414,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5372 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6078,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3417,Z7252,(R (R u1 Z18 1) u33 33)⟩,⟨Z969,Z4502,Z969,Z969⟩,⟨Z1730,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2526 49),Z6130,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3639,Z7576,(R u76 Z176 76)⟩,⟨Z1145,(R (R (R Z4764 u56 56) u72 72) u120 120),Z1145,Z1145⟩,⟨Z1936,Z5541,Z1936,Z1936⟩,⟨Z2753,Z6428,Z2753,Z2753⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z3988 u20 20) u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1316,Z5099,Z1316,Z1316⟩,⟨Z2179,(R (R Z5721 u56 56) u120 120),Z2179,Z2179⟩,⟨Z2994,Z6680,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4266 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z5958,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6974,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7320,(R u1 Z36 1)⟩,⟨Z1022,Z4550,Z1022,Z1022⟩,⟨Z1763,Z5448,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z6192 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z255,Z3726,Z7646,Z255⟩,⟨Z1173,(R Z4804 u72 72),Z1173,Z1173⟩,⟨Z1969,Z5579,Z1969,Z1969⟩,⟨Z2787,Z6472,Z2787,Z2787⟩⟩,⟨⟨Z466,(R Z4032 u72 72),Z466,Z466⟩,⟨Z1360,Z5135,Z1360,Z1360⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5749 u56 56) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3030,Z6740,Z3030,Z3030⟩⟩,⟨⟨(R Z745 u16 16),Z4314,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6000,Z2382,Z2382⟩,⟨(R u64 Z3216 64),Z7056,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7375,(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z4608 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 Z1828 35),Z5475,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2614 113),Z6246,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3797,(R Z7709 u92 92),(R Z296 u72 72)⟩,⟨Z1200,(R Z4846 u72 72),Z1200,Z1200⟩,⟨Z2030,(R (R Z5639 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z6524 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,⟨Z1404,Z5173,Z1404,Z1404⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5809,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3049,Z6843,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4370,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5342 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6046,Z2435,Z2435⟩,⟨(R u64 Z3280 64),Z7116,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R Z7512 u92 92),(R u65 Z115 65)⟩,⟨Z1118,Z4700,Z1118,Z1118⟩,⟨(R Z1867 u99 99),Z5518,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2675 u120 120),Z6370,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z3856,Z7844,(R u103 Z341 103)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5062,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2115 109),Z5675,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2975,Z6614,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z546 76),Z4210,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5217,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2316 109),Z5856,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z6912,Z3067,Z3067⟩⟩,⟨⟨Z923,Z4434,Z923,Z923⟩,⟨(R u93 Z1594 93),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z6086,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3355,Z7209,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7269,(R u65 Z22 65)⟩,⟨Z979,Z4512,Z979,Z979⟩,⟨(R Z1736 u33 33),(R Z5416 u20 20),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2530 49),Z6150,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3645,Z7591,(R u76 Z187 76)⟩,⟨Z1149,(R Z4783 u72 72),Z1149,Z1149⟩,⟨Z1946,(R (R Z5555 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2769,Z6436,Z2769,Z2769⟩⟩,⟨⟨(R Z379 u16 16),(R Z3996 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1327,Z5110,Z1327,Z1327⟩,⟨(R Z2184 u108 108),Z5733,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2998,Z6684,Z2998,Z2998⟩⟩,⟨⟨(R Z692 u16 16),(R Z4280 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z5968,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R Z6984 u92 92),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7335,(R u1 Z40 1)⟩,⟨Z1031,Z4564,Z1031,Z1031⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5457,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 Z2577 49),Z6210,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3735,Z7662,Z267⟩,⟨Z1182,(R Z4817 u72 72),Z1182,Z1182⟩,⟨Z1975,(R (R Z5583 u56 56) u120 120),Z1975,Z1975⟩,⟨(R (R Z2810 u39 39) u56 56),Z6482,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4038 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5770 u56 56) u120 120),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3034,Z6769,Z3034,Z3034⟩⟩,⟨⟨Z750,Z4326,Z750,Z750⟩,⟨(R u93 Z1529 93),(R Z5313 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z6012,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3259 u128 128),Z7085,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3545,Z7491,Z87⟩,⟨(R u93 Z1083 93),Z4656,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1833 44),Z5479,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6264,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z300,Z3811,(R Z7725 u92 92),Z300⟩,⟨Z1209,(R Z4861 u72 72),Z1209,Z1209⟩,⟨Z2048,Z5646,Z2048,Z2048⟩,⟨(R u113 Z2939 113),Z6548,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,⟨(R Z1408 u92 92),Z5180,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5813 u56 56) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3055 44),Z6857,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4386,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5354 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),Z6054,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,Z7129,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7523,(R u65 Z126 65)⟩,⟨Z1124,Z4708,Z1124,Z1124⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨(R Z2679 u120 120),Z6386,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z3874,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1261 29),(R Z5073 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2133,(R (R Z5694 u56 56) u120 120),Z2133,Z2133⟩,⟨Z2982,Z6624,Z2982,Z2982⟩⟩,⟨⟨Z557,Z4230,Z557,Z557⟩,⟨(R u29 Z1474 29),Z5228,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R (R Z5863 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6927,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨Z928,Z4462,Z928,Z928⟩,⟨(R u64 Z1624 64),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2513 113),Z6096,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,Z7217,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z7308,(R u65 Z26 65)⟩,⟨Z984,Z4526,Z984,Z984⟩,⟨Z1751,(R (R Z5427 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6170,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3672,(R Z7633 u92 92),(R u1 Z201 1)⟩,⟨Z1160,(R (R Z4789 u20 20) u72 72),Z1160,Z1160⟩,⟨Z1951,(R (R Z5568 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2779,(R Z6450 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R Z4009 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z5738,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3009,Z6713,Z3009,Z3009⟩⟩,⟨⟨Z696,(R Z4289 u20 20),Z696,Z696⟩,⟨(R u29 Z1501 29),Z5295,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z5982,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3202,Z6995,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z7341,(R u1 Z44 1)⟩,⟨Z1038,(R (R Z4574 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u44 (R u35 Z1820 35) 44),Z5463,(R u44 (R u35 Z1820 35) 44),(R u44 (R u35 Z1820 35) 44)⟩,⟨(R u49 Z2588 49),Z6218,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z3756,Z7685,Z281⟩,⟨Z1191,(R Z4824 u72 72),Z1191,Z1191⟩,⟨(R u103 Z2019 103),(R (R Z5604 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2830 103),(R Z6496 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z491,(R Z4126 u20 20),Z491,Z491⟩,⟨Z1381,Z5150,Z1381,Z1381⟩,⟨(R u44 Z2245 44),(R (R Z5783 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3041,Z6801,Z3041,Z3041⟩⟩,⟨⟨Z776,Z4336,Z776,Z776⟩,⟨(R u93 Z1533 93),(R Z5318 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6020,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3265 64),Z7092,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R Z7501 u92 92),(R u1 Z91 1)⟩,⟨Z1096,Z4670,Z1096,Z1096⟩,⟨Z1837,(R (R Z5495 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R Z2654 u20 20) u56 56),Z6280,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z306,Z3823,Z7756,Z306⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R (R Z4872 u56 56) u72 72) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u103 Z2057 103),Z5650,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2959,Z6558,Z2959,Z2959⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4176 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1412,Z5186,Z1412,Z1412⟩,⟨(R u45 Z2302 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3059 64),Z6876,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z901,Z4404,Z901,Z901⟩,⟨(R u93 Z1580 93),(R Z5366 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6062,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z7165,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z154,Z3616,Z7542,Z154⟩,⟨Z1135,(R (R Z4716 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5530,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z6404,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z3880,Z357,Z357⟩,⟨(R u93 Z1287 93),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2150 44),Z5701,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2986,Z6660,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4240 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1485 93),Z5232,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z5868,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z6948 u92 92),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z934,Z4478,Z934,Z934⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5397 u20 20),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2517 113),Z6113,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,Z7233,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3405,(R Z7245 u92 92),(R u1 Z5 1)⟩,⟨Z962,Z4496,Z962,Z962⟩,⟨Z1723,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6122,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3633,Z7568,(R (R Z166 u12 12) u20 20)⟩,⟨Z1142,(R (R Z4752 u20 20) u72 72),Z1142,Z1142⟩,⟨Z1927,(R (R Z5538 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2731,Z6418,Z2731,Z2731⟩⟩,⟨⟨Z366,(R Z3982 u72 72),Z366,Z366⟩,⟨Z1309,Z5096,Z1309,Z1309⟩,⟨Z2170,(R (R Z5713 u56 56) u120 120),Z2170,Z2170⟩,⟨Z2991,Z6674,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4258 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z5935,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6959,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,Z7315,(R u65 Z31 65)⟩,⟨Z1018,(R (R Z4538 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1760,Z5443,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6186,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R Z7640 u92 92),(R u65 Z233 65)⟩,⟨Z1170,(R Z4799 u72 72),Z1170,Z1170⟩,⟨Z1965,Z5575,Z1965,Z1965⟩,⟨(R Z2784 u120 120),Z6462,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,(R Z4022 u72 72),Z455,Z455⟩,⟨(R Z1357 u92 92),Z5132,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2199 44),Z5746,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3026,Z6726,Z3026,Z3026⟩⟩,⟨⟨Z715,(R Z4302 u20 20),Z715,Z715⟩,⟨(R u29 Z1506 29),Z5304,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z5991,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u128 128),Z7039,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,Z7356,(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z4602,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1825 35),(R (R Z5469 u56 56) u120 120),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2603 113),Z6238,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3793,(R Z7695 u92 92),Z293⟩,⟨Z1197,(R Z4839 u72 72),Z1197,Z1197⟩,⟨(R u103 Z2027 103),(R (R Z5621 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2893,(R Z6516 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z501 76),Z4138,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1401,(R (R Z5161 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u44 Z2254 44),(R (R Z5798 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3046,(R Z6834 u92 92),Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4358,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1553,(R Z5329 u20 20),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6035,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 Z3274 64),Z7108,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3582,Z7508,(R u1 Z102 1)⟩,⟨Z1113,(R (R Z4694 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1863,(R (R Z5504 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2669,Z6356,Z2669,Z2669⟩⟩,⟨⟨(R Z322 u39 39),Z3847,Z7809,(R Z322 u39 39)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z4898 u56 56) u72 72) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2083,Z5666,Z2083,Z2083⟩,⟨Z2970,Z6608,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z543 76),Z4198,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R (R Z5204 u20 20) u56 56) u120 120),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2313 109),Z5850,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6903,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z920,Z4418,Z920,Z920⟩,⟨(R u93 Z1591 93),(R Z5373 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6080,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R Z7204 u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,Z7253,(R u65 Z19 65)⟩,⟨Z970,Z4504,Z970,Z970⟩,⟨(R Z1733 u33 33),(R (R (R Z5413 u20 20) u56 56) u120 120),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2527 49),Z6138,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3641,(R Z7578 u92 92),(R u76 Z181 76)⟩,⟨Z1146,(R Z4765 u72 72),Z1146,Z1146⟩,⟨Z1937,Z5545,Z1937,Z1937⟩,⟨Z2754,Z6430,Z2754,Z2754⟩⟩,⟨⟨(R Z375 u16 16),(R Z3990 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨Z2180,Z5722,Z2180,Z2180⟩,⟨Z2995,Z6681,Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4270 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5265,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z5962,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6977,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7322,(R u1 Z37 1)⟩,⟨Z1025,Z4553,Z1025,Z1025⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5449,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨Z2574,Z6194,Z2574,Z2574⟩⟩,⟨⟨Z261,Z3729,Z7647,Z261⟩,⟨Z1178,(R Z4806 u72 72),Z1178,Z1178⟩,⟨Z1971,Z5580,Z1971,Z1971⟩,⟨Z2802,Z6474,Z2802,Z2802⟩⟩,⟨⟨Z476,(R (R (R Z4033 u56 56) u72 72) u120 120),Z476,Z476⟩,⟨Z1362,Z5139,Z1362,Z1362⟩,⟨(R (R Z2237 u99 99) u108 108),Z5750,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3031,Z6754,Z3031,Z3031⟩⟩,⟨⟨(R Z746 u16 16),Z4316,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z6006,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,Z7082,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z7390,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z4618,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1829 44),Z5476,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),Z6248,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3799,(R Z7710 u92 92),(R Z297 u72 72)⟩,⟨Z1201,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1201,Z1201⟩,⟨Z2041,(R (R Z5643 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R Z6528 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,Z4152,Z524,Z524⟩,⟨Z1405,(R (R Z5174 u56 56) u120 120),Z1405,Z1405⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5810,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3050,Z6844,Z3050,Z3050⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4374,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5345 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 Z2440 44),Z6050,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u64 Z3283 64),(R Z7120 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R Z7514 u92 92),(R u65 Z116 65)⟩,⟨Z1119,Z4702,Z1119,Z1119⟩,⟨(R (R Z1868 u99 99) u108 108),Z5519,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2676 u120 120),Z6372,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z3861,Z7846,(R u103 Z342 103)⟩,⟨Z1254,Z5068,Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2976,Z6616,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z547 76),Z4214,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5218 u56 56) u120 120),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),(R (R Z5857 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3068 44),Z6918,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z924,Z4450,Z924,Z924⟩,⟨(R u93 Z1595 93),(R Z5379 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),Z6090,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,Z7210,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7284,(R u65 Z23 65)⟩,⟨Z980,Z4514,Z980,Z980⟩,⟨(R Z1737 u33 33),Z5422,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2531 49),Z6154,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3647,Z7592,(R Z190 u72 72)⟩,⟨Z1154,(R (R Z4784 u20 20) u72 72),Z1154,Z1154⟩,⟨Z1947,Z5556,Z1947,Z1947⟩,⟨Z2770,Z6440,Z2770,Z2770⟩⟩,⟨⟨Z406,(R Z3998 u72 72),Z406,Z406⟩,⟨Z1328,(R (R Z5111 u56 56) u120 120),Z1328,Z1328⟩,⟨(R Z2185 u108 108),(R (R Z5734 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z6690,Z2999,Z2999⟩⟩,⟨⟨(R Z693 u16 16),(R Z4285 u20 20),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),Z5282,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z5974,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3169 64),(R Z6986 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,Z7337,(R u1 Z41 1)⟩,⟨Z1034,Z4565,Z1034,Z1034⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5459,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6212,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z268,Z3738,Z7664,Z268⟩,⟨Z1184,(R Z4819 u72 72),Z1184,Z1184⟩,⟨(R u103 Z2006 103),Z5593,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2827 103),Z6486,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4042 u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1370,Z5146,Z1370,Z1370⟩,⟨(R Z2241 u99 99),Z5771,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3035,Z6794,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z755 80),Z4330,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1530 93),(R Z5314 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z6014,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3260 u128 128),Z7087,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z7493,Z88⟩,⟨(R u93 Z1088 93),(R (R Z4658 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,Z5489,Z1834,Z1834⟩,⟨(R (R Z2651 u20 20) u56 56),Z6270,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z302,Z3813,Z7742,Z302⟩,⟨Z1215,(R Z4862 u72 72),Z1215,Z1215⟩,⟨(R Z2052 u39 39),(R (R Z5647 u56 56) u120 120),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2942,Z6550,Z2942,Z2942⟩⟩,⟨⟨(R Z533 u12 12),Z4170,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1409 u92 92),(R (R Z5183 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2297 45),Z5814,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3056,Z6858,Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4388,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5358 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2476 80),Z6055,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3320,Z7131,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,Z7525,(R u65 Z128 65)⟩,⟨Z1125,(R (R Z4710 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5527,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2680 u120 120),Z6390,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3875,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1266 29),(R Z5077 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,(R (R Z5698 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2983,Z6654,Z2983,Z2983⟩⟩,⟨⟨Z564,Z4234,Z564,Z564⟩,⟨(R u29 Z1477 29),Z5229,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3072 44),Z6930,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z931,Z4466,Z931,Z931⟩,⟨(R Z1627 u16 16),(R Z5387 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2514 113),Z6102,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,(R Z7227 u92 92),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R Z7309 u92 92),(R u65 Z27 65)⟩,⟨Z985,Z4530,Z985,Z985⟩,⟨Z1753,Z5429,Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z6172,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R Z7635 u92 92),(R u65 Z221 65)⟩,⟨Z1161,(R (R Z4790 u20 20) u72 72),Z1161,Z1161⟩,⟨Z1953,Z5569,Z1953,Z1953⟩,⟨Z2780,(R Z6451 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),(R Z4010 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z5122,Z1353,Z1353⟩,⟨Z2189,(R (R Z5739 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z708 80),(R Z4292 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),Z5297,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z5984,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3204,Z7010,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R Z7343 u92 92),(R u1 Z45 1)⟩,⟨(R Z1039 u92 92),(R (R Z4576 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u35 Z1821 35),Z5464,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6220,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z282,Z3763,(R Z7689 u92 92),Z282⟩,⟨Z1193,(R Z4828 u72 72),Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z5606,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2831,(R Z6504 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z497 76),Z4130,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1382,Z5152,Z1382,Z1382⟩,⟨(R u44 Z2247 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3042,Z6819,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4342,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1534 93),(R Z5320 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z6022,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3267 64),Z7093,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3572,Z7502,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1101,Z4676,Z1101,Z1101⟩,⟨(R u44 Z1838 44),(R (R Z5499 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2662,Z6284,Z2662,Z2662⟩⟩,⟨⟨Z308,Z3824,Z7761,Z308⟩,⟨Z1228,(R Z4873 u72 72),Z1228,Z1228⟩,⟨(R u103 Z2058 103),Z5658,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2962,Z6560,Z2962,Z2962⟩⟩,⟨⟨Z538,Z4178,Z538,Z538⟩,⟨Z1414,(R (R Z5187 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z5846,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3060 44),Z6887,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4406 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5367 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6064,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3327,Z7174,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3617,Z7543,(R (R Z162 u12 12) u20 20)⟩,⟨Z1137,(R (R Z4718 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5531,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),(R Z6406 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨(R u93 Z1292 93),(R Z5087 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2151 44),(R (R Z5702 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2987,Z6662,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4246,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1486 93),Z5233,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6951,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z936,Z4486,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6114,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,Z7235,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z7249,(R u1 Z8 1)⟩,⟨Z967,(R (R Z4498 u56 56) u120 120),Z967,Z967⟩,⟨Z1725,(R Z5409 u20 20),Z1725,Z1725⟩,⟨(R u49 Z2524 49),(R Z6126 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3635,Z7573,(R (R Z167 u12 12) u20 20)⟩,⟨Z1143,(R Z4758 u72 72),Z1143,Z1143⟩,⟨Z1931,Z5539,Z1931,Z1931⟩,⟨Z2734,Z6420,Z2734,Z2734⟩⟩,⟨⟨Z369,(R (R Z3985 u20 20) u72 72),Z369,Z369⟩,⟨Z1310,Z5097,Z1310,Z1310⟩,⟨Z2171,Z5714,Z2171,Z2171⟩,⟨Z2992,Z6676,Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4260 u20 20),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1491 93),Z5255,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z5954,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6966,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7317,(R u65 Z34 65)⟩,⟨Z1019,(R (R Z4540 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1761,Z5445,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6187,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3715,(R Z7641 u92 92),Z244⟩,⟨Z1171,(R Z4800 u72 72),Z1171,Z1171⟩,⟨Z1966,(R (R Z5577 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2785,Z6464,Z2785,Z2785⟩⟩,⟨⟨Z459,(R Z4028 u72 72),Z459,Z459⟩,⟨Z1358,Z5133,Z1358,Z1358⟩,⟨(R u35 Z2209 35),(R (R Z5747 u56 56) u120 120),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3028,Z6736,Z3028,Z3028⟩⟩,⟨⟨Z722,(R Z4306 u20 20),Z722,Z722⟩,⟨(R u29 Z1507 29),Z5305,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z5992,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3209,Z7041,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z7357,(R u65 Z66 65)⟩,⟨(R u29 Z1050 29),Z4604,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 (R u35 Z1826 35) 44),Z5472,(R u44 (R u35 Z1826 35) 44),(R u44 (R u35 Z1826 35) 44)⟩,⟨(R u113 Z2605 113),Z6242,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3794,(R Z7706 u92 92),(R Z294 u72 72)⟩,⟨Z1198,(R Z4843 u72 72),Z1198,Z1198⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5622,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u49 Z2895 49),(R Z6518 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z4142,Z504,Z504⟩,⟨Z1402,Z5162,Z1402,Z1402⟩,⟨(R u44 Z2256 44),(R (R Z5803 u56 56) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3047,Z6840,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4362,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6036,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u64 Z3276 64),Z7110,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3585,Z7509,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1114,(R (R Z4696 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5505 u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2670,(R Z6358 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R Z323 u39 39),Z3854,Z7810,(R Z323 u39 39)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4899 u56 56) u72 72) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 Z2084 45),(R (R Z5668 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2972,Z6610,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z544 76),Z4202,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1436 u12 12),(R Z5207 u20 20),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2314 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3065 64),Z6905,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z921,Z4422,Z921,Z921⟩,⟨(R u93 Z1592 93),(R Z5375 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6082,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,Z7205,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z7254,(R u65 Z20 65)⟩,⟨Z971,Z4506,Z971,Z971⟩,⟨(R Z1734 u33 33),(R (R (R Z5414 u20 20) u56 56) u120 120),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2528 49),Z6146,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3642,(R Z7583 u92 92),(R u76 Z182 76)⟩,⟨Z1147,(R Z4774 u72 72),Z1147,Z1147⟩,⟨Z1940,(R (R Z5547 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2757 u56 56),Z6432,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z3992 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1322,Z5108,Z1322,Z1322⟩,⟨Z2182,Z5723,Z2182,Z2182⟩,⟨Z2996,Z6682,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4276 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z5271,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z5964,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6979,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R Z7332 u92 92),(R u1 Z38 1)⟩,⟨Z1027,Z4554,Z1027,Z1027⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R Z5450 u56 56) u120 120),(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨Z2575,Z6196,Z2575,Z2575⟩⟩,⟨⟨Z262,Z3732,Z7649,Z262⟩,⟨Z1180,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1180,Z1180⟩,⟨Z1972,(R (R Z5581 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2805,Z6476,Z2805,Z2805⟩⟩,⟨⟨Z478,(R (R (R Z4034 u56 56) u72 72) u120 120),Z478,Z478⟩,⟨Z1366,Z5143,Z1366,Z1366⟩,⟨(R Z2238 u108 108),Z5754,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3032,Z6759,Z3032,Z3032⟩⟩,⟨⟨(R Z747 u16 16),Z4318,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z6008,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3255,Z7083,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7489,(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z4652,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R (R Z5477 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2626 u99 99),(R Z6252 u92 92),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z298,Z3800,(R Z7720 u92 92),Z298⟩,⟨Z1203,(R Z4857 u72 72),Z1203,Z1203⟩,⟨Z2043,Z5644,Z2043,Z2043⟩,⟨(R u113 Z2933 113),Z6538,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,⟨Z1406,Z5175,Z1406,Z1406⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5811 u56 56) u120 120),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3051,Z6845,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4378,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5347 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2446 44),Z6052,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3317,(R Z7122 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R Z7516 u92 92),(R u65 Z117 65)⟩,⟨Z1121,Z4704,Z1121,Z1121⟩,⟨(R (R Z1869 u99 99) u108 108),Z5521,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2677 u120 120),Z6378,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z3866,Z7849,(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5677,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,Z6618,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z548 76),Z4218,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1469 29),Z5219,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6920,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z926,(R (R Z4453 u56 56) u120 120),Z926,Z926⟩,⟨Z1604,(R Z5380 u20 20),Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z6092,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z7212,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z7285,(R u65 Z24 65)⟩,⟨Z981,Z4516,Z981,Z981⟩,⟨Z1749,Z5424,Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6156,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3649,Z7625,Z194⟩,⟨Z1155,(R (R Z4785 u20 20) u72 72),Z1155,Z1155⟩,⟨Z1948,Z5566,Z1948,Z1948⟩,⟨Z2777,Z6444,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),(R Z4002 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z5112,Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z5735,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,Z6696,Z3005,Z3005⟩⟩,⟨⟨(R Z694 u16 16),(R Z4286 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),Z5292,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,(R Z6987 u92 92),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,Z7338,(R u1 Z42 1)⟩,⟨(R Z1036 u92 92),Z4568,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1818,(R (R Z5460 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6214,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z269,Z3739,Z7675,Z269⟩,⟨Z1186,(R Z4820 u72 72),Z1186,Z1186⟩,⟨(R u103 Z2007 103),(R (R Z5594 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2828,Z6488,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z488 76),(R Z4046 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1374,Z5147,Z1374,Z1374⟩,⟨(R u44 Z2243 44),(R (R Z5775 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3037,Z6796,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z758 80),Z4332,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R Z5316 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z6016,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u128 128),Z7089,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,Z7495,(R u1 Z89 1)⟩,⟨Z1091,(R (R Z4660 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u44 Z1835 44),(R (R Z5490 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2652 u20 20),Z6272,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z303,Z3816,Z7743,Z303⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4863 u72 72),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5648 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2946,Z6552,Z2946,Z2946⟩⟩,⟨⟨(R Z534 u12 12),Z4172,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1410 u92 92),Z5184,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z5839 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3057 64),Z6860,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z883,Z4394,Z883,Z883⟩,⟨(R u29 Z1568 29),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6058 u92 92),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3614,Z7540,(R Z139 u99 99)⟩,⟨Z1133,(R (R Z4712 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u109 Z1905 109),(R (R Z5528 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨(R u93 Z1281 93),(R Z5081 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2138 44),Z5699,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2984,Z6656,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4236,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1483 29),Z5230,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,Z6946,Z3080,Z3080⟩⟩,⟨⟨Z932,Z4470,Z932,Z932⟩,⟨(R u80 Z1640 80),(R Z5388 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2515 113),Z6104,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,Z7228,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,Z7310,(R u65 Z28 65)⟩,⟨Z986,Z4533,Z986,Z986⟩,⟨Z1755,Z5434,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6178,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3689,(R Z7637 u92 92),(R u65 Z226 65)⟩,⟨Z1165,(R (R Z4792 u20 20) u72 72),Z1165,Z1165⟩,⟨Z1957,Z5572,Z1957,Z1957⟩,⟨(R Z2781 u120 120),(R Z6452 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4012 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1354 u92 92),(R (R Z5123 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 (R u35 Z2191 35) 44),(R (R Z5743 u56 56) u120 120),(R u44 (R u35 Z2191 35) 44),(R u44 (R u35 Z2191 35) 44)⟩,⟨Z3022,(R Z6720 u92 92),Z3022,Z3022⟩⟩,⟨⟨(R u80 Z711 80),(R Z4294 u20 20),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1503 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R Z5986 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3205 u128 128),Z7011,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R Z7345 u92 92),(R u65 Z62 65)⟩,⟨(R Z1040 u92 92),Z4584,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u35 Z1822 35),Z5466,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2590 49),Z6222,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z283,Z3765,(R Z7691 u92 92),Z283⟩,⟨Z1194,(R Z4829 u72 72),Z1194,Z1194⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5608,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u103 Z2832 103),(R Z6510 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z498 76),Z4132,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1383,(R (R Z5153 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u44 Z2248 44),(R (R Z5785 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3043,Z6821,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4350,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1535 93),(R Z5322 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6024,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3268 64),Z7095,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,Z7504,(R u1 Z99 1)⟩,⟨Z1107,(R (R Z4677 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1856,Z5501,Z1856,Z1856⟩,⟨Z2663,Z6288,Z2663,Z2663⟩⟩,⟨⟨Z314,Z3825,Z7803,Z314⟩,⟨Z1229,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1229,Z1229⟩,⟨(R u103 Z2061 103),(R (R Z5659 u56 56) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2965,Z6562,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z539 76),Z4186,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1417,(R (R Z5188 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u45 Z2306 45),(R (R Z5847 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,Z6889,Z3061,Z3061⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4408 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1582 93),(R Z5368 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z6070,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3328,Z7176,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3618,Z7544,(R Z163 u12 12)⟩,⟨Z1138,(R (R Z4720 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u109 Z1917 109),Z5533,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),(R Z6408 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,⟨(R u93 Z1293 93),Z5091,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2152 44),(R (R Z5703 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2988,Z6664,Z2988,Z2988⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4250,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1487 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z6953,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z954,Z4490,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5401 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6115,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3393,(R Z7238 u92 92),Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39262 ok39262)
