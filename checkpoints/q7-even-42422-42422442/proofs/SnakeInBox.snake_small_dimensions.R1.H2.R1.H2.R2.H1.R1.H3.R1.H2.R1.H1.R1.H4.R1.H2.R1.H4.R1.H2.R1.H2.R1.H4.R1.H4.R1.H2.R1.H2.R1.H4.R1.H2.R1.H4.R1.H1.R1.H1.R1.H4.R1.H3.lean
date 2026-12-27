import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s21661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715389548831227346974) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 85222083985428) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610133) (lf 107758045757508) (lf 64327403610133) (lf 64327403610133)) (lf 1153060609606910140)) (node (node (lf 7305658333200028598407) (lf 9372080988917983051816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508503) (lf 10402594872) (lf 65424767508503) (lf 65424767508503)) (lf 843877) (lf 3350935)) (node (node (lf 10537312389) (lf 7896107282434980642868) (lf 10537312389) (lf 10537312389)) (node (lf 12953575599) (lf 140754334580840) (lf 12953575599) (lf 12953575599)) (lf 13282128667113555558440) (lf 878297595318222876)) (node (node (lf 1351717) (lf 1044920334828765192) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 891795195497594902) (lf 44535120453641) (lf 44535120453641)) (lf 7986913395) (lf 963886879429279828))) (node (node (node (lf 1335435) (lf 8265060166213724373022) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1130531059885998102) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 1071965570348023878) (lf 135804116164807) (lf 135804116164807)) (lf 17249067201)) (node (node (lf 42334217805837) (lf 7379562415175108132908) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953542185) (lf 107762542116932) (lf 35737953542185) (lf 35737953542185)) (lf 8929278100447367282850) (lf 3178841)) (node (node (lf 12282159251) (lf 9371954895824997842998) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 738665111048454152) (lf 565315) (lf 565315)) (lf 7449976939) (lf 864783498371137576)) (node (node (lf 1368103) (lf 747682759690207244) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1153029267752779812) (lf 128106595147913) (lf 128106595147913)) (lf 134706483601589) (lf 6641602571436743295004))) (node (node (node (lf 9463472261) (lf 7379481348182792060968) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 1130531060825522212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1549291054346960968) (lf 3211529)) (node (node (lf 96217938911371) (lf 9371954890327439704108) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056371) (lf 1130531063107223622) (lf 2056371) (lf 2056371)) (lf 16443613413) (lf 3342697)) (node (node (lf 1237129) (lf 9372081002112122585152) (lf 1237129) (lf 1237129)) (node (lf 125907840344261) (lf 1044909887320621064) (lf 125907840344261) (lf 125907840344261)) (lf 16980484269) (lf 954857689941966892)) (node (node (lf 8486322024707295297670) (lf 1071941932861472780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 882796791798988838) (lf 59928820162573) (lf 59928820162573)) (lf 16577880247) (lf 8264925057125391384604))) (node (node (node (lf 1543626759) (lf 9298023796645367906344) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 91269867700262) (lf 1482805) (lf 1482805)) (lf 696349) (lf 3195173)) (node (node (lf 663561) (lf 8265060175009817395246) (lf 663561) (lf 663561)) (node (lf 16980091061) (lf 138005219033168) (lf 16980091061) (lf 16980091061)) (lf 7986798631) (lf 3187075)) (node (node (lf 12819095695) (lf 1130480481410842632) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821732469624815622) (lf 140747018469390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958063) (lf 900819991971561526)) (node (node (lf 57727112224777) (lf 137998239465486) (lf 57727112224777) (lf 57727112224777)) (node (lf 122059348295822) (lf 108857557303352) (lf 122059348295822) (lf 122059348295822)) (lf 17181884660) (lf 7822338307344378200092)))) (node (node (node (node (lf 548871) (lf 9297933719155262193694) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 1130537656821645332) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 1044942872669519940) (lf 134704470204565) (lf 134704470204565)) (lf 210015244632126)) (node (node (lf 13490004103) (lf 7895990184446622285868) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730988573316399126) (lf 129752774836280) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 942183) (lf 3178821)) (node (node (lf 14295408773) (lf 9371954894725486215220) (lf 14295408773) (lf 14295408773)) (node (lf 12819292319) (lf 1108015261108060268) (lf 12819292319) (lf 12819292319)) (lf 15638257865) (lf 756694358199435294)) (node (node (lf 88255274414894044026257412) (lf 1071941932593037320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852101) (lf 140747555405846) (lf 48933703852101) (lf 48933703852101)) (lf 16577880275) (lf 1135030262339436640))) (node (node (node (lf 7158066364012550996100) (lf 9371954882630858309662) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154436111) (lf 1130538756467507222) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553951430) (lf 1153055658313941062) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249050817)) (node (node (lf 95118293049477) (lf 7527172396562072010796) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414164371881738282) (lf 1062957274601717828) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7047258181) (lf 3342681)) (node (node (lf 14429708439) (lf 9298059838636526469184) (lf 14429708439) (lf 14429708439)) (node (lf 1663171) (lf 1153012773199069192) (lf 1663171) (lf 1663171)) (lf 68726792478797) (lf 963877533915988008)) (node (node (lf 88859811084653856798556166) (lf 882790748511567884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 90165859713060) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443547861) (lf 7822194192156302082076))) (node (node (node (lf 10000375941) (lf 9371729708147047514152) (lf 10000375941) (lf 10000375941)) (node (lf 532527) (lf 1130537657895387172) (lf 532527) (lf 532527)) (lf 1826971) (lf 3195157)) (node (node (lf 10671480967) (lf 9297969756748374245422) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150015983770) (lf 1130537660177088582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443547813) (lf 3162479)) (node (node (lf 1302683) (lf 9372081006510169096264) (lf 1302683) (lf 1302683)) (node (lf 125907571875973) (lf 9076861008551869251592) (lf 125907571875973) (lf 125907571875973)) (lf 139104127393965) (lf 1144008874291871788)) (node (node (lf 22542605918217) (lf 698140415144149006) (lf 22542605918217) (lf 22542605918217)) (node (lf 129756131049668) (lf 891803991590617126) (lf 129756131049668) (lf 129756131049668)) (lf 16577781975) (lf 8264952078723155656732))) (node (node (node (lf 4764917767) (lf 8265042157312772997160) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 1062940781927301158) (lf 64324987297813) (lf 64324987297813)) (lf 15101321431) (lf 3162407)) (node (node (lf 12013707411) (lf 8265105211006091182126) (lf 12013707411) (lf 12013707411)) (node (lf 9298023808193998979228) (lf 138004279394392) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15638257863) (lf 3416479)) (node (node (lf 1581215) (lf 1130493675550572552) (lf 1581215) (lf 1581215)) (node (lf 127008023060679) (lf 140747420925972) (lf 127008023060679) (lf 127008023060679)) (lf 140203773452463) (lf 900827140743299136)) (node (node (lf 92919941079177) (lf 1130537656418992142) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978770662473870) (lf 17180524600) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2072827) (lf 8265096193911231774748)))) (node (node (node (node (lf 1204357) (lf 9297942726354516951070) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 747682760361295894) (lf 7315234829) (lf 7315234829)) (node (lf 1098995421161226388) (lf 9076861041537218084932) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099733975230)) (node (node (lf 13490266249) (lf 7527082324569524437036) (lf 13490266249) (lf 13490266249)) (node (lf 855784546461073558) (lf 138005084799032) (lf 855784546461073558) (lf 855784546461073558)) (lf 1990885) (lf 3293509)) (node (node (lf 117110136348821) (lf 7896107283534492270646) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325151) (lf 140754334679156) (lf 17114325151) (lf 17114325151)) (lf 1908965) (lf 1008913529518686238)) (node (node (lf 125906229469349) (lf 140747891343368) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166948361) (lf 8560036937906308562980) (lf 48933166948361) (lf 48933166948361)) (lf 2007157) (lf 8264852999531353325596))) (node (node (node (lf 2483101701) (lf 7084324435803647606824) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 882795697320525860) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 17180590160) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3195139)) (node (node (lf 774704907278172292) (lf 8265060173910305767468) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1548443) (lf 1130537660042870852) (lf 1548443) (lf 1548443)) (lf 7315693605) (lf 3539297)) (node (node (lf 100615985488019) (lf 9298077853035035983936) (lf 100615985488019) (lf 100615985488019)) (node (lf 55531042086981) (lf 882780299124572168) (lf 55531042086981) (lf 55531042086981)) (lf 15906726093) (lf 783720904101576748)) (node (node (lf 127005338443943) (lf 85221547048972) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679563) (lf 1098968476817162276) (lf 1679563) (lf 1679563)) (lf 134705544077493) (lf 9371720694350722990108))) (node (node (node (lf 13221666949) (lf 8264952085320225423400) (lf 13221666949) (lf 13221666949)) (node (lf 532521) (lf 91269867438118) (lf 532521) (lf 532521)) (lf 2056395) (lf 3277079)) (node (node (lf 122893) (lf 8264961095818015064110) (lf 122893) (lf 122893)) (node (lf 4094074925) (lf 16845045840) (lf 4094074925) (lf 4094074925)) (lf 7449944167) (lf 3277173)) (node (node (lf 12684861581) (lf 8265105227498765598796) (lf 12684861581) (lf 12684861581)) (node (lf 8412670172896167502018) (lf 1153011673955860492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17114718443) (lf 918841538044854318)) (node (node (lf 31338833174537) (lf 137998239203342) (lf 31338833174537) (lf 31338833174537)) (node (lf 129756131000460) (lf 140748629147686) (lf 129756131000460) (lf 129756131000460)) (lf 140204310323383) (lf 7527136358968959959068))) (node (node (node (lf 11208302727) (lf 8265060171711282511912) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574676) (lf 1130538757541249062) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 17114587351) (lf 3424567)) (node (node (lf 1220629) (lf 9372080992216517935150) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 138005219033176) (lf 4362592287) (lf 4362592287)) (lf 16040911015) (lf 3408255)) (node (node (lf 1843393) (lf 882790748243132424) (lf 1843393) (lf 1843393)) (node (lf 8486466154191170060422) (lf 891794095985967124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248936169) (lf 1135012670153392192)) (node (node (lf 92919873962120) (lf 747682760227078164) (lf 92919873962120) (lf 92919873962120)) (node (lf 16309199059) (lf 140753326932024) (lf 16309199059) (lf 16309199059)) (lf 2072701) (lf 9298167905236374257692)))) (node (node (node (node (lf 1204359) (lf 8265006123018195828766) (lf 1204359) (lf 1204359)) (node (lf 846771849111306380) (lf 1130511268676403222) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 1062958370958999622) (lf 48934106488855) (lf 48934106488855)) (lf 17249067261)) (node (node (lf 11476787339) (lf 7379517379178834346028) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 891820488761327684) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1892547) (lf 3260743)) (node (node (lf 47832447049751) (lf 9298077847537477845046) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575929) (lf 1152998479547695112) (lf 4362575929) (lf 4362575929)) (lf 1908905) (lf 783718705078321192)) (node (node (lf 8412526040113757855906) (lf 1130484879725854732) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 140748494667812) (lf 57729796874249) (lf 57729796874249)) (lf 16980549875) (lf 7822176177757792567324))) (node (node (node (lf 4630618117) (lf 8264916056523206393896) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 90170356006948) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348809) (lf 140753326932056) (lf 53332287348809) (lf 53332287348809)) (lf 3350935)) (node (node (lf 7527046286980775231620) (lf 9298113870836938735660) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564827) (lf 138001997496390) (lf 1564827) (lf 1564827)) (lf 15906709733) (lf 3178857)) (node (node (lf 118209782210711) (lf 8265105220901695832128) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681079912863791333380) (lf 891787498379329544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16980484325) (lf 864785697394393132)) (node (node (lf 6715398561535624495238) (lf 1044920335097200652) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663115) (lf 9076861023945032040484) (lf 1663115) (lf 1663115)) (lf 69826975031351) (lf 7379481341585722294300))) (node (node (node (lf 1006706695) (lf 7896026211044618059816) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 891803996086911014) (lf 16308936883) (lf 16308936883)) (lf 794701) (lf 3408159)) (node (node (lf 663567) (lf 8265006131814288850990) (lf 663567) (lf 663567)) (node (lf 12953559197) (lf 138004547862608) (lf 12953559197) (lf 12953559197)) (lf 7986864231) (lf 3277175)) (node (node (lf 157234323775510) (lf 9298167936022699835476) (lf 157234323775510) (lf 157234323775510)) (node (lf 8412670172895966150788) (lf 140746884317196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1958119) (lf 864790095440904244)) (node (node (lf 2751766537) (lf 1130512367651176462) (lf 2751766537) (lf 2751766537)) (node (lf 16040845511) (lf 107758045659192) (lf 16040845511) (lf 16040845511)) (lf 17249001705) (lf 9298023790048298139676))) (node (node (node (lf 13355835527) (lf 9298113868637915480104) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 108862053597240) (lf 31339772796967) (lf 31339772796967)) (lf 1843297) (lf 3309881)) (node (node (lf 10537312403) (lf 8264961099116549947444) (lf 10537312403) (lf 10537312403)) (node (lf 4228243487) (lf 1130533264412213352) (lf 4228243487) (lf 4228243487)) (lf 1908841) (lf 734173611149213724)) (node (node (lf 1351843) (lf 85221278613512) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 738672807629848598) (lf 57729259987013) (lf 57729259987013)) (lf 15973843176) (lf 1008916280780783688)) (node (node (lf 127554691580040) (lf 1130511268542185492) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929188018558074372242) (lf 891820484265033796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224719085) (lf 6715371534432717832222))))) (node (node (node (node (node (lf 155653) (lf 7084324430306089467934) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 137998642118676) (lf 15772000427) (lf 15772000427)) (node (lf 64327135043605) (lf 1044942872669454404) (lf 64327135043605) (lf 64327135043605)) (lf 1139548161054703804)) (node (node (lf 1122313) (lf 6641611587432091074604) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 16845045816) (lf 65424633159703) (lf 65424633159703)) (lf 942181) (lf 3375425)) (node (node (lf 12147990677) (lf 9298059832039456702516) (lf 12147990677) (lf 12147990677)) (node (lf 12953575583) (lf 1071986464089030764) (lf 12953575583) (lf 12953575583)) (lf 1621353597059530792) (lf 864780749122306076)) (node (node (lf 88255274414894044227608610) (lf 1130531058946473992) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57730333745223) (lf 1153030366324899862) (lf 57730333745223) (lf 57730333745223)) (lf 16577896691) (lf 963886881576763476))) (node (node (node (lf 1597579) (lf 9298077834343338311710) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 1130533258909286422) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 140750776631366) (lf 118211661586583) (lf 118211661586583)) (lf 2105597)) (node (node (lf 95118293049483) (lf 7896071249239915102252) (lf 95118293049483) (lf 95118293049483)) (node (lf 11511056563710617616424) (lf 138001863344196) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 1876069) (lf 3211609)) (node (node (lf 14429642899) (lf 7527172407557188288576) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 1153011673687425032) (lf 581699) (lf 581699)) (lf 16040960235) (lf 900827139132686376)) (node (node (lf 30239724216359) (lf 1130494775330652172) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 891802891542118436) (lf 128106595131529) (lf 128106595131529)) (lf 16980549861) (lf 6715389547731715719196))) (node (node (node (lf 10000343173) (lf 7895990182247599030312) (lf 10000343173) (lf 10000343173)) (node (lf 4362461229) (lf 1062939682415673380) (lf 4362461229) (lf 4362461229)) (lf 1827027) (lf 3260681)) (node (node (lf 10671480971) (lf 9372080991117006307372) (lf 10671480971) (lf 10671480971)) (node (lf 1400987) (lf 1062958374113345606) (lf 1400987) (lf 1400987)) (lf 15906676933) (lf 3244397)) (node (node (lf 1220745) (lf 7896161336625625464904) (lf 1220745) (lf 1220745)) (node (lf 112713432342661) (lf 140746615816200) (lf 112713432342661) (lf 112713432342661)) (lf 15906480301) (lf 1008900885470511148)) (node (node (lf 1384489) (lf 1130534357749841932) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 882796792335859750) (lf 59928551661581) (lf 59928551661581)) (lf 17114783975) (lf 9297942725255005323292))) (node (node (node (lf 2617368583) (lf 7527172394363048755240) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 137999850078246) (lf 31339638464533) (lf 31339638464533)) (lf 1024077) (lf 3227941)) (node (node (lf 1204243) (lf 9298077843139431333934) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 17181139024) (lf 12684992669) (lf 12684992669)) (lf 6912794663) (lf 3219847)) (node (node (lf 14966579343) (lf 698136016694919176) (lf 14966579343) (lf 14966579343)) (node (lf 14430052551) (lf 140747018534926) (lf 14430052551) (lf 14430052551)) (lf 17114718443) (lf 900827140072210486)) (node (node (lf 3825541129) (lf 1130531059349127182) (lf 3825541129) (lf 3825541129)) (node (lf 130855441318030) (lf 140750776483896) (lf 130855441318030) (lf 130855441318030)) (lf 16510779624) (lf 7896125283639350624284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371720695450234617886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 1130538756333289492) (lf 59926403964965) (lf 59926403964965)) (node (lf 134154714497220) (lf 1062957271447437380) (lf 134154714497220) (lf 134154714497220)) (lf 1720444884563640382)) (node (node (lf 11342520453) (lf 8264925065921484406828) (lf 11342520453) (lf 11342520453)) (node (lf 100617327796375) (lf 138004547862584) (lf 100617327796375) (lf 100617327796375)) (lf 942187) (lf 3195205)) (node (node (lf 14295670933) (lf 7527136373262611120182) (lf 14295670933) (lf 14295670933)) (node (lf 17114325175) (lf 1130538762238869612) (lf 17114325175) (lf 17114325175)) (lf 15638257833) (lf 864780749256523806)) (node (node (lf 99517413531813) (lf 1130534357481406472) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 9076861016248450646038) (lf 57729796874309) (lf 57729796874309)) (lf 16577880243) (lf 1135030264486920288))) (node (node (node (lf 1089541) (lf 6420241649148895789096) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 140754333909014) (lf 7449468967) (lf 7449468967)) (node (lf 999917328870719638) (lf 127550328864848) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105569)) (node (node (lf 112710479093893) (lf 9298059827641410191404) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564861) (lf 1130533261996294212) (lf 1564861) (lf 1564861)) (lf 7047258149) (lf 3318163)) (node (node (lf 12282159239) (lf 7822338327135587500096) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 1044909887320424456) (lf 1728707) (lf 1728707)) (lf 68726792233005) (lf 1008913530189774888)) (node (node (lf 88859811120682653817520134) (lf 1130511268005314572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044945627757707400) (lf 1044925280483409956) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443547829) (lf 7895981168451274506268))) (node (node (node (lf 11074117765) (lf 6715425583125804515368) (lf 11074117765) (lf 11074117765)) (node (lf 4362444841) (lf 1130538757407031332) (lf 4362444841) (lf 4362444841)) (lf 1728715) (lf 3277077)) (node (node (lf 11745222791) (lf 7379517380278345973806) (lf 11745222791) (lf 11745222791)) (node (lf 4362575925) (lf 1130538759688732742) (lf 4362575925) (lf 4362575925)) (lf 15369543845) (lf 3285391)) (node (node (lf 1269907) (lf 8265096220299510841420) (lf 1269907) (lf 1269907)) (node (lf 125908377247941) (lf 639588118269378572) (lf 125908377247941) (lf 125908377247941)) (lf 9298226494919463764140) (lf 864786796906020910)) (node (node (lf 3825541159) (lf 1130485979371716622) (lf 3825541159) (lf 3825541159)) (node (lf 112713499443340) (lf 1153030367398641702) (lf 112713499443340) (lf 112713499443340)) (lf 16577781943) (lf 8264961085922410414108))) (node (node (node (lf 4765048839) (lf 9298059825442386935848) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 1130533259983028262) (lf 134702322458773) (lf 134702322458773)) (lf 1843423) (lf 3260711)) (node (node (lf 14161191059) (lf 9298122879135705120814) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 138004547862616) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 3539325)) (node (node (lf 1843359) (lf 747682759421771784) (lf 1843359) (lf 1843359)) (node (lf 15503909063) (lf 7305793440084505690132) (lf 15503909063) (lf 15503909063)) (lf 17114718383) (lf 918839888039215168)) (node (node (lf 128104447402149) (lf 140754333843470) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223437) (lf 127550328864824) (lf 6510223437) (lf 6510223437)) (lf 2089211) (lf 9298113862040845713436)))) (node (node (node (node (lf 1335429) (lf 7379508364282998194206) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 1130494776001740822) (lf 130303739125925) (lf 130303739125925)) (node (lf 134154714382484) (lf 1153055658179723332) (lf 134154714382484) (lf 134154714382484)) (lf 9445881521099197104318)) (node (node (lf 900812293645844612) (lf 7822230229749414133804) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1107989974220161190) (lf 138005219033144) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1876163) (lf 3342661)) (node (node (lf 117110136283269) (lf 9298059833138968330294) (lf 117110136283269) (lf 117110136283269)) (node (lf 9371810785588483047582) (lf 140754334695542) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15638241449) (lf 1134996726899245086)) (node (node (lf 125905424130181) (lf 140754333794312) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 1153012775078117412) (lf 57729259970569) (lf 57729259970569)) (lf 68727329415221) (lf 9297870667660967264284))) (node (node (node (lf 4630585349) (lf 7379472340983537303592) (lf 4630585349) (lf 4630585349)) (node (lf 105015105872015) (lf 1130511269615927332) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798001593970114710) (lf 1108015258624950352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 918820095354028164) (lf 9298077842039919706156) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2056381) (lf 1130538759554515012) (lf 2056381) (lf 2056381)) (lf 7852564549) (lf 3162467)) (node (node (lf 118208171532435) (lf 9371864829330008408128) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412128261) (lf 882780299661443080) (lf 46734412128261) (lf 46734412128261)) (lf 15906726061) (lf 878297596391964716)) (node (node (lf 127005875314855) (lf 137998105182220) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772262603) (lf 1107975676206120996) (lf 15772262603) (lf 15772262603)) (lf 9298262528114529304756) (lf 6641611578635998052380))) (node (node (node (lf 13221798021) (lf 9297969753449839362088) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 137999849816102) (lf 3691421747) (lf 3691421747)) (lf 1663131) (lf 3293463)) (node (node (lf 5435940877) (lf 9297978763947629002798) (lf 5435940877) (lf 5435940877)) (node (lf 8389107765) (lf 127553751547984) (lf 8389107765) (lf 8389107765)) (lf 7986815079) (lf 3342709)) (node (node (lf 846763051944411276) (lf 9298122895628379537484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7822338331541218279556) (lf 140746884055052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958123) (lf 954858789453594670)) (node (node (lf 57728185999399) (lf 882790748645785614) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040681671) (lf 9076861025044543668262) (lf 16040681671) (lf 16040681671)) (lf 9372058511608756486326) (lf 7822284264148849655836))) (node (node (node (lf 13355786375) (lf 9298077839840896450600) (lf 13355786375) (lf 13355786375)) (node (lf 1098977826827436180) (lf 140754334040102) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14967038111) (lf 3178809)) (node (node (lf 46732801187861) (lf 7379517383576880857140) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523358271) (lf 17181139032) (lf 8523358271) (lf 8523358271)) (lf 16577781959) (lf 3441023)) (node (node (lf 123158188507292) (lf 1130511267736879112) (lf 123158188507292) (lf 123158188507292)) (node (lf 1646665) (lf 1153030366190682132) (lf 1646665) (lf 1646665)) (lf 17248919785) (lf 1144019869408149568)) (node (node (lf 127554691580068) (lf 1130494775867523092) (lf 127554691580068) (lf 127554691580068)) (node (lf 14295916691) (lf 140753461166136) (lf 14295916691) (lf 14295916691)) (lf 8389566573) (lf 9371954881531346681884)))) (node (node (node (node (lf 1335431) (lf 9298023791147809767454) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674276) (lf 1130512368188047382) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254295) (lf 1071965570347958342) (lf 65426915254295) (lf 65426915254295)) (lf 2105599)) (node (node (lf 7453250302387237781643) (lf 7527091331768779194412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558581) (lf 1130512371275055172) (lf 35737953558581) (lf 35737953558581)) (lf 1892515) (lf 3293511)) (node (node (lf 10256777044238822162438) (lf 9371864823832450269238) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 639585919246123016) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638012073) (lf 810740302842593320)) (node (node (lf 8412490009117514285188) (lf 698140415009931276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745161) (lf 7305793448880598712356) (lf 57730333745161) (lf 57730333745161)) (lf 16443662549) (lf 8264898035527627112476))) (node (node (node (lf 2483200005) (lf 9297933724652820332584) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 137999715794980) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287332425) (lf 140753863868504) (lf 53332287332425) (lf 53332287332425)) (lf 3449251)) (node (node (lf 918828892453707908) (lf 8265105209906579554348) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2056383) (lf 108862053744710) (lf 2056383) (lf 2056383)) (lf 16443580645) (lf 3211625)) (node (node (lf 7896026205551422750854) (lf 9298122889031309770816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681115941660810297348) (lf 891787498916200456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676941) (lf 878307491996762156)) (node (node (lf 8486322024707362447522) (lf 1130531059214909452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679437) (lf 1044926379994841126) (lf 1679437) (lf 1679437)) (lf 13798700558169410289718) (lf 7527055294175667142684))) (node (node (node (lf 1543577607) (lf 8264961092519480180776) (lf 1543577607) (lf 1543577607)) (node (lf 12282388627) (lf 1130512369261789222) (lf 12282388627) (lf 12282388627)) (lf 1024097) (lf 3440927)) (node (node (lf 106505) (lf 9298023799943902789678) (lf 106505) (lf 106505)) (node (lf 16980123837) (lf 130852286480464) (lf 16980123837) (lf 16980123837)) (lf 7449927751) (lf 3309943)) (node (node (lf 157234323775502) (lf 9298167937122211463254) (lf 157234323775502) (lf 157234323775502)) (node (lf 1630279) (lf 9076861010750892507148) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 900818892459933748)) (node (node (lf 7046766629) (lf 85221681266702) (lf 7046766629) (lf 7046766629)) (node (lf 14966907023) (lf 1044942872669356088) (lf 14966907023) (lf 14966907023)) (lf 17248985321) (lf 7527172387765978988572))) (node (node (node (lf 11208417415) (lf 9298122875837170237480) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796951) (lf 138001997414456) (lf 31339772796951) (lf 31339772796951)) (lf 193520556769360) (lf 3391803)) (node (node (lf 12147925139) (lf 8265006135112823734324) (lf 12147925139) (lf 12147925139)) (node (lf 8523341871) (lf 1130534363923857512) (lf 8523341871) (lf 8523341871)) (lf 1621353597059760200) (lf 756694358065217564)) (node (node (lf 1368227) (lf 137997836746760) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 140747555143702) (lf 40136939708425) (lf 40136939708425)) (lf 17181819116) (lf 1144024269602144328)) (node (node (lf 127554691563656) (lf 1130512368053829652) (lf 127554691563656) (lf 127554691563656)) (node (lf 1744981) (lf 8560181070686570725444) (lf 1744981) (lf 1744981)) (lf 1153060609606975724) (lf 7084306415907579953182))))) (node (node (node (node (node (lf 286725) (lf 7527046288075924013086) (lf 286725) (lf 286725)) (node (lf 11745452171) (lf 1130531059751780372) (lf 11745452171) (lf 11745452171)) (node (lf 134704470319301) (lf 1071964470836330564) (lf 134704470319301) (lf 134704470319301)) (lf 1720444884563640382)) (node (node (lf 9740205152082650513412) (lf 7084333445201925619756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93694038668630720082395158) (lf 127553751547960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 827427) (lf 3522881)) (node (node (lf 14295474325) (lf 9371846808334429126708) (lf 14295474325) (lf 14295474325)) (node (lf 17114341567) (lf 1130534364192292972) (lf 17114341567) (lf 17114341567)) (lf 1621353596925313064) (lf 900827138327379996)) (node (node (lf 88255274378863047984037892) (lf 1062934733338279944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 82469278318614) (lf 48933166964745) (lf 48933166964745)) (lf 16443662547) (lf 1008922877850550356))) (node (node (node (lf 1335443) (lf 9298113863140357341214) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1130534358420930582) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068487) (lf 9076861042636729712710) (lf 135804653068487) (lf 135804653068487)) (lf 17249050849)) (node (node (lf 112710479093899) (lf 8265006130714777223212) (lf 112710479093899) (lf 112710479093899)) (node (lf 1405154423445291048) (lf 1044942876092203076) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 7315726437) (lf 3277145)) (node (node (lf 10671546503) (lf 7822320312737077985344) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 747672308692598792) (lf 1614019) (lf 1614019)) (lf 9224444023324234301610) (lf 918841537642201128)) (node (node (lf 88858040197222780681601030) (lf 85221546852364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839325892) (lf 891802892078989348) (lf 127556839325892) (lf 127556839325892)) (lf 16980549845) (lf 7084324429206577840156))) (node (node (node (lf 11074084997) (lf 8264925063722461151272) (lf 11074084997) (lf 11074084997)) (node (lf 385069) (lf 1130533259848810532) (lf 385069) (lf 385069)) (lf 1827019) (lf 3293449)) (node (node (lf 11745222795) (lf 7084360467899201519662) (lf 11745222795) (lf 11745222795)) (node (lf 2056363) (lf 1130533262130511942) (lf 2056363) (lf 2056363)) (lf 15906676901) (lf 3309933)) (node (node (lf 10067542152) (lf 8265096218100487585864) (lf 10067542152) (lf 10067542152)) (node (lf 125908377215173) (lf 1044909887320686600) (lf 125908377215173) (lf 125908377215173)) (lf 139104127590605) (lf 1008913530458210348)) (node (node (lf 2751782949) (lf 1130537656284774412) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 1153029267886997542) (lf 112713566560397) (lf 112713566560397)) (lf 17114783959) (lf 9371729701549977747484))) (node (node (node (lf 4764852231) (lf 7822320299542938452008) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864357) (lf 1044926383417786406) (lf 64325255864357) (lf 64325255864357)) (lf 630813) (lf 3309861)) (node (node (lf 1543675923) (lf 8265096203806836424750) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 17181925456) (lf 16980091053) (lf 16980091053)) (lf 16040927463) (lf 3375485)) (node (node (lf 8191210140077751713934) (lf 698139315229851656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 9076861011850404134926) (lf 15503794375) (lf 15503794375)) (lf 16040943791) (lf 1008913531129298998)) (node (node (lf 7046897705) (lf 1062934733740933134) (lf 7046897705) (lf 7046897705)) (node (lf 130856783528078) (lf 5906235448) (lf 130856783528078) (lf 130856783528078)) (lf 17181884648) (lf 8265060165114212745244)))) (node (node (node (node (lf 1106053) (lf 7527055295275178770462) (lf 1106053) (lf 1106053)) (node (lf 3020201997) (lf 140754333892628) (lf 3020201997) (lf 3020201997)) (node (lf 117112082825364) (lf 1071964470836396100) (lf 117112082825364) (lf 117112082825364)) (lf 9445881521099734106334)) (node (node (lf 13490004101) (lf 9297942734051098345516) (lf 13490004101) (lf 13490004101)) (node (lf 105015642742935) (lf 130852286480440) (lf 105015642742935) (lf 105015642742935)) (lf 106994141370981130044981282) (lf 3227973)) (node (node (lf 99516339626117) (lf 8265006136212335362102) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226783) (lf 140754334613612) (lf 12819226783) (lf 12819226783)) (lf 15638257865) (lf 918823944785068062)) (node (node (lf 125905692598437) (lf 1130537656016338952) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 747687701855387684) (lf 44535120437257) (lf 44535120437257)) (lf 16309182643) (lf 1144037461594194016))) (node (node (node (lf 872488965) (lf 6641602578033813061672) (lf 872488965) (lf 872488965)) (node (lf 7449468943) (lf 747687708499165220) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553951382) (lf 129749620555856) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105537)) (node (node (lf 112711552835717) (lf 7822338316140471222316) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548467) (lf 1071964473856475204) (lf 1548467) (lf 1548467)) (lf 7852630117) (lf 3375457)) (node (node (lf 14429642887) (lf 7896125303430559924288) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 140746615619592) (lf 1613893) (lf 1613893)) (lf 13429720636300764741676) (lf 1134999476013858856)) (node (node (lf 88859811120685952352403462) (lf 891797947766325260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556839325832) (lf 1062939679261327396) (lf 127556839325832) (lf 127556839325832)) (lf 16443416757) (lf 8264916049926136627228))) (node (node (node (lf 13221601413) (lf 7379508369780556333096) (lf 13221601413) (lf 13221601413)) (node (lf 368681) (lf 140748495478820) (lf 368681) (lf 368681)) (lf 2056403) (lf 3326229)) (node (node (lf 11745353871) (lf 7527091332868290822190) (lf 11745353871) (lf 11745353871)) (node (lf 4362575917) (lf 140754334302278) (lf 4362575917) (lf 4362575917)) (lf 9003074085041038983332) (lf 3342703)) (node (node (lf 1269899) (lf 9298113888429124780108) (lf 1269899) (lf 1269899)) (node (lf 117111747289221) (lf 6125057699778824273932) (lf 117111747289221) (lf 117111747289221)) (lf 1957999) (lf 878307492130979886)) (node (node (lf 2751782921) (lf 747682759824424974) (lf 2751782921) (lf 2751782921)) (node (lf 129756131049612) (lf 91265371340838) (lf 129756131049612) (lf 129756131049612)) (lf 16577650871) (lf 9297978754052024352796))) (node (node (node (lf 9597689991) (lf 9371846801737359360040) (lf 9597689991) (lf 9597689991)) (node (lf 846776247694688404) (lf 1130534359494672422) (lf 846776247694688404) (lf 846776247694688404)) (lf 17114603743) (lf 3309863)) (node (node (lf 14161207443) (lf 9298167915131978907694) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 138004682096728) (lf 4362592311) (lf 4362592311)) (lf 16577847527) (lf 3359103)) (node (node (lf 1581213) (lf 1130494775062216712) (lf 1581213) (lf 1581213)) (node (lf 14430036103) (lf 882786896194338836) (lf 14430036103) (lf 14430036103)) (lf 16040960233) (lf 963875884313002048)) (node (node (lf 128104447402121) (lf 1130485979774369812) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223433) (lf 17180590136) (lf 6510223433) (lf 6510223433)) (lf 2056435) (lf 8265105201110486532124)))) (node (node (node (node (lf 1597573) (lf 8264952079822667284510) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 85222217941014) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 108857557385286) (lf 1761367) (lf 1761367)) (lf 9408965512754617893054)) (node (node (lf 1006739467) (lf 8264952087519248678956) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220161174) (lf 17181139000) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1876131) (lf 3162439)) (node (node (lf 7822230220957683957892) (lf 7822338321638029361206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581121) (lf 5239505895649074839560) (lf 1581121) (lf 1581121)) (lf 15638241449) (lf 1144003926154002462)) (node (node (lf 99517413499013) (lf 698136016963354636) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 90165322645540) (lf 57730333810761) (lf 57730333810761)) (lf 68727329169461) (lf 6346436651858344083484))) (node (node (node (lf 1409392645) (lf 7527046293573482151976) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 891802896575283236) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348821) (lf 140753863868496) (lf 53332287348821) (lf 53332287348821)) (lf 3260675)) (node (node (lf 918828891447050372) (lf 9371864818334892130348) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564851) (lf 140754334285892) (lf 1564851) (lf 1564851)) (lf 7852564517) (lf 3195235)) (node (node (lf 100615985488007) (lf 8265096213702441074752) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681115943860034904130) (lf 8560172030501967134728) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 139104127639757) (lf 810742501865848876)) (node (node (lf 100617059360903) (lf 85221547114508) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 140748494864420) (lf 13758980235) (lf 13758980235)) (lf 2023543) (lf 6715398554930970476572))) (node (node (node (lf 7231862348606289805445) (lf 7084369471799921393704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282405043) (lf 882796796832153638) (lf 12282405043) (lf 12282405043)) (lf 1126021966727823514) (lf 3326231)) (node (node (lf 122889) (lf 7379562416274619760686) (lf 122889) (lf 122889)) (node (lf 12953559221) (lf 138004279394384) (lf 12953559221) (lf 12953559221)) (lf 7047274567) (lf 3162487)) (node (node (lf 1302559) (lf 9298167931624653324364) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1153030365653811212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943791) (lf 1135002774548742190)) (node (node (lf 57727112241161) (lf 1130511268139532302) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624729743) (lf 891820483057057848) (lf 13624729743) (lf 13624729743)) (lf 17249001717) (lf 7896071240443822080028))) (node (node (node (lf 10134610055) (lf 9371864816135868874792) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675319459988) (lf 107762541953080) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 2089183) (lf 3211577)) (node (node (lf 10182981046450943836164) (lf 7822239241346715402292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228309023) (lf 17181925464) (lf 4228309023) (lf 4228309023)) (lf 16577781927) (lf 3506559)) (node (node (lf 303139) (lf 891797947497889800) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 140747421188116) (lf 44535120453701) (lf 44535120453701)) (lf 140753462198504) (lf 954873085252239432)) (node (node (lf 1044928033423917192) (lf 85222083723284) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309215443) (lf 140753863868472) (lf 16309215443) (lf 16309215443)) (lf 68727329366077) (lf 9372080982320913285148)))) (node (node (node (node (lf 1597575) (lf 9298059819944828796958) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 137998776270870) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426780905495) (lf 140750776565830) (lf 65426780905495) (lf 65426780905495)) (lf 17249067201)) (node (node (lf 1155085) (lf 8264961094718503436332) (lf 1155085) (lf 1155085)) (node (lf 31339772813353) (lf 107762542051396) (lf 31339772813353) (lf 31339772813353)) (lf 1990891) (lf 3342663)) (node (node (lf 10256777044239291965446) (lf 9298113876334496874550) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17248559293) (lf 1152999579059339272) (lf 17248559293) (lf 17248559293)) (lf 15638012073) (lf 819747502097350696)) (node (node (lf 8412526037914533249156) (lf 738675560435449868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 882795692287361060) (lf 128106595147973) (lf 128106595147973)) (lf 16443662517) (lf 9297915703657241051164))) (node (node (node (lf 4630683653) (lf 6715398561528040243240) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 137999715860516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549287205854937160) (lf 9076861061328427384936) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3547567)) (node (node (lf 1171471) (lf 9298122878036193493036) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 138001997561926) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 3260777)) (node (node (lf 1237141) (lf 9298167925027583557696) (lf 1237141) (lf 1237141)) (node (lf 97926681115943859833552900) (lf 1153030365385375752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676909) (lf 918828892922937388)) (node (node (lf 8486285992611741450374) (lf 1062934733606715404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 140748628885542) (lf 59928820162629) (lf 59928820162629)) (lf 17114783987) (lf 7822203199355556839452))) (node (node (node (lf 2617319431) (lf 7379562412976084877352) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 91269867634726) (lf 16308953267) (lf 16308953267)) (lf 794653) (lf 3490079)) (node (node (lf 5435924489) (lf 8265042160611307880494) (lf 5435924489) (lf 5435924489)) (node (lf 12685058221) (lf 138004682096720) (lf 12685058221) (lf 12685058221)) (lf 7449927719) (lf 3342711)) (node (node (lf 10671546511) (lf 9372081019704308629600) (lf 10671546511) (lf 10671546511)) (node (lf 12027736550504451858498) (lf 738668409583337486) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2089199) (lf 1135006073083625524)) (node (node (lf 31338833158153) (lf 137998239399950) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040648847) (lf 140750642249784) (lf 16040648847) (lf 16040648847)) (lf 140753999134952) (lf 8265042150715703230492))) (node (node (node (lf 13355901063) (lf 9298167911833444024360) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 10402529336) (lf 31339772698647) (lf 31339772698647)) (lf 17248821471) (lf 3506491)) (node (node (lf 14295408787) (lf 7527172400960118521908) (lf 14295408787) (lf 14295408787)) (node (lf 8523341855) (lf 1130537662458789992) (lf 8523341855) (lf 8523341855)) (lf 1621353597059760168) (lf 774708756574732316)) (node (node (lf 1400995) (lf 85221278679048) (lf 1400995) (lf 1400995)) (node (lf 48933703852103) (lf 7305793441184017317910) (lf 48933703852103) (lf 48933703852103)) (lf 17181819112) (lf 1008918477656555596)) (node (node (lf 3154485291) (lf 85222083919892) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610181) (lf 8781541999571487998020) (lf 64327403610181) (lf 64327403610181)) (lf 9445872513900345131196) (lf 6420241643651337650206))))) (node (node (node (node (node (lf 155655) (lf 8264916051025648255006) (lf 155655) (lf 155655)) (node (lf 15772016811) (lf 1130533258775068692) (lf 15772016811) (lf 15772016811)) (node (lf 117112149942421) (lf 140750642348100) (lf 117112149942421) (lf 117112149942421)) (lf 210015244697662)) (node (node (lf 11342520455) (lf 7527055302971760164908) (lf 11342520455) (lf 11342520455)) (node (lf 93696104730989123407855638) (lf 138004279394360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 876647) (lf 3547567)) (node (node (lf 12147925125) (lf 9371864822732938641460) (lf 12147925125) (lf 12147925125)) (node (lf 12819292335) (lf 1130537662727225452) (lf 12819292335) (lf 12819292335)) (lf 1908967) (lf 1008895937198424092)) (node (node (lf 88255274414891845003001860) (lf 1130533257969762312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 140747555340310) (lf 57729259986953) (lf 57729259986953)) (lf 16443662515) (lf 1008923977362178134))) (node (node (node (lf 1597587) (lf 9298167906335885885470) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1130537656955863062) (lf 4228243495) (lf 4228243495)) (node (lf 135804116066455) (lf 1153051260267364422) (lf 135804116066455) (lf 135804116066455)) (lf 17249050817)) (node (node (lf 112711552835723) (lf 9298023798844391161900) (lf 112711552835723) (lf 112711552835723)) (node (lf 1405158271937331240) (lf 1130531062973005892) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 7852597349) (lf 3293529)) (node (node (lf 12282224791) (lf 8265042170506912530496) (lf 12282224791) (lf 12282224791)) (node (lf 1630403) (lf 8560036922513145774088) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 954870334661230632)) (node (node (lf 88859811120685952419553314) (lf 137998104985612) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 110514207752328) (lf 1153030367264423972) (lf 110514207752328) (lf 110514207752328)) (lf 16980549813) (lf 7527046286976412385308))) (node (node (node (lf 13221568645) (lf 9297942731852075089960) (lf 13221568645) (lf 13221568645)) (node (lf 385065) (lf 1071946881670430756) (lf 385065) (lf 385065)) (lf 2056415) (lf 3326217)) (node (node (lf 96217938911367) (lf 8264952088618760306734) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056347) (lf 1130534361642156102) (lf 2056347) (lf 2056347)) (lf 16443547845) (lf 3342701)) (node (node (lf 1286299) (lf 9298122893429356281928) (lf 1286299) (lf 1286299)) (node (lf 117111478853765) (lf 140746615881736) (lf 117111478853765) (lf 117111478853765)) (lf 139104127590573) (lf 1135001675037114412)) (node (node (lf 31338833174565) (lf 698139315632504846) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 891803991053746214) (lf 130305886822541) (lf 130305886822541)) (lf 17114783927) (lf 7084360458003596869660))) (node (node (node (lf 2617434119) (lf 7896107275837910876200) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864341) (lf 1130531060959739942) (lf 64325255864341) (lf 64325255864341)) (lf 1024029) (lf 3326245)) (node (node (lf 10134659219) (lf 9298113871936450363438) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 127553751547992) (lf 16980091037) (lf 16980091037)) (lf 16577798375) (lf 3391869)) (node (node (lf 1302685) (lf 738675560167014408) (lf 1302685) (lf 1302685)) (node (lf 13490512007) (lf 738671708118220820) (lf 13490512007) (lf 13490512007)) (lf 17114718439) (lf 1135007172595253302)) (node (node (lf 7046766601) (lf 1130533258372415502) (lf 7046766601) (lf 7046766601)) (node (lf 130856783495310) (lf 127550328799288) (lf 130856783495310) (lf 130856783495310)) (lf 17181868264) (lf 9298077833243826683932)))) (node (node (node (node (lf 1138821) (lf 8264925058224903012382) (lf 1138821) (lf 1138821)) (node (lf 7315234853) (lf 1130493676490096662) (lf 7315234853) (lf 7315234853)) (node (lf 134154714497172) (lf 140750642413636) (lf 134154714497172) (lf 134154714497172)) (lf 9445881521099734106302)) (node (node (lf 110512261111941) (lf 7379508371979579588652) (lf 110512261111941) (lf 110512261111941)) (node (lf 135801968320663) (lf 138004682096696) (lf 135801968320663) (lf 135801968320663)) (lf 1892581) (lf 3260741)) (node (node (lf 117108525670533) (lf 9298023804341949300790) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325167) (lf 1130538762373087342) (lf 17114325167) (lf 17114325167)) (lf 15638257833) (lf 1008895937332641822)) (node (node (lf 99517145063557) (lf 1130538755527983112) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745221) (lf 747687703466000420) (lf 57730333745221) (lf 57730333745221)) (lf 9224480056519836713138) (lf 1144037463741677664))) (node (node (node (lf 1409359877) (lf 6715389554328785485864) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 137999715598372) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108003719927611542) (lf 130849266401360) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3187075)) (node (node (lf 112711552966797) (lf 7896125292435443646508) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548459) (lf 1130534361507938372) (lf 1548459) (lf 1548459)) (lf 7315693637) (lf 3514795)) (node (node (lf 14429905047) (lf 8265060184905422045248) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 7305793433487435923464) (lf 46734412161093) (lf 46734412161093)) (lf 16980484331) (lf 1144006675268616232)) (node (node (lf 100617059377319) (lf 1130512367516958732) (lf 100617059377319) (lf 100617059377319)) (node (lf 127556839309448) (lf 1071946878650286116) (lf 127556839309448) (lf 127556839309448)) (lf 139104664461525) (lf 9297933718055750565916))) (node (node (node (lf 11074183301) (lf 7822230227550390878248) (lf 11074183301) (lf 11074183301)) (node (lf 532525) (lf 140754334023716) (lf 532525) (lf 532525)) (lf 1728667) (lf 3162391)) (node (node (lf 783713206178758790) (lf 7896026214343152943150) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389140541) (lf 10402594896) (lf 8389140541) (lf 8389140541)) (lf 1892455) (lf 3195253)) (node (node (lf 10537312397) (lf 9371900864724097204300) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182341) (lf 738667310071709708) (lf 125908377182341) (lf 125908377182341)) (lf 1648378493627318318) (lf 900827139535339566)) (node (node (lf 7046766631) (lf 85221681070094) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 140748629082150) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140204310421687) (lf 7379562406379015110684))) (node (node (node (lf 10134560903) (lf 7822338313941447966760) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675319574692) (lf 1130537658029604902) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1827031) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 9371954891426951331886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592303) (lf 138005084799064) (lf 4362592303) (lf 4362592303)) (lf 16040911047) (lf 3383707)) (node (node (lf 1843357) (lf 137997836550152) (lf 1843357) (lf 1843357)) (node (lf 15503777927) (lf 1153029266679037972) (lf 15503777927) (lf 15503777927)) (lf 17248936173) (lf 1008913531800387648)) (node (node (lf 128104447385737) (lf 1130493676355878932) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430150867) (lf 1108015258624950328) (lf 14430150867) (lf 14430150867)) (lf 2056427) (lf 9298122869240100470812)))) (node (node (node (node (lf 1138823) (lf 8264961087021922041886) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 137998776074262) (lf 130304812884109) (lf 130304812884109)) (node (lf 65426915254343) (lf 1044943972181082182) (lf 65426915254343) (lf 65426915254343)) (lf 17249067261)) (node (node (lf 9597722763) (lf 9297969755648862617644) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 17181925432) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1925351) (lf 3211591)) (node (node (lf 1237015) (lf 8265060179407863906358) (lf 1237015) (lf 1237015)) (node (lf 4362592313) (lf 630578719991365640) (lf 4362592313) (lf 4362592313)) (lf 1908937) (lf 774711505823563816)) (node (node (lf 125906229502117) (lf 698139315498287116) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 1044925280483213348) (lf 48933703852041) (lf 48933703852041)) (lf 13724904574675183108148) (lf 7527028272577902870556))) (node (node (node (lf 2483134469) (lf 7822194198753371848744) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 1130512369127571492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106603593) (lf 1108015258624950360) (lf 48934106603593) (lf 48934106603593)) (lf 3285391)) (node (node (lf 918828892453707914) (lf 8265096202707324796972) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564843) (lf 108862053679174) (lf 1564843) (lf 1564843)) (lf 6778560549) (lf 3342691)) (node (node (lf 118208171532423) (lf 9298113881832055013440) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926090784102505085681668) (lf 1153029265873731592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 130307900154029) (lf 819749701120606252)) (node (node (lf 127005875364007) (lf 137998105247756) (lf 127005875364007) (lf 127005875364007)) (node (lf 1925323) (lf 140748494929956) (lf 1925323) (lf 1925323)) (lf 65428660084791) (lf 7084333436405832597532))) (node (node (node (lf 1105927) (lf 7379517376979811090472) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 1130511269750145062) (lf 12148170899) (lf 12148170899)) (lf 794709) (lf 3359007)) (node (node (lf 5435940873) (lf 7896071250339426730030) (lf 5435940873) (lf 5435940873)) (node (lf 12953559213) (lf 129752774836304) (lf 12953559213) (lf 12953559213)) (lf 7047274535) (lf 3252619)) (node (node (lf 1288063580368977934) (lf 9372081008709192351820) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670170696942895236) (lf 140746884251660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114718439) (lf 1144009973803499566)) (node (node (lf 3825541157) (lf 891797947900542990) (lf 3825541157) (lf 3825541157)) (node (lf 16040681615) (lf 107757508788280) (lf 16040681615) (lf 16040681615)) (lf 16577896681) (lf 8265006121918684200988))) (node (node (node (lf 11208351879) (lf 7896161319033439420456) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 138001863180344) (lf 1499191) (lf 1499191)) (lf 1826975) (lf 3277113)) (node (node (lf 10182981059645083369476) (lf 7896026217641687826484) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523341879) (lf 1062977065811017832) (lf 8523341879) (lf 8523341879)) (lf 15503777959) (lf 3539327)) (node (node (lf 319523) (lf 1130512367248523272) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 9076861015148939018260) (lf 48933166964805) (lf 48933166964805)) (lf 140753462198504) (lf 963880284506996808)) (node (node (lf 1044928033423917192) (lf 137998641856532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134419) (lf 891820483728162884) (lf 14430134419) (lf 14430134419)) (lf 1711436585663037500) (lf 6346436652957855711262)))) (node (node (node (node (lf 1204363) (lf 7822338308443889827870) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 137998776336406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1540295949653041174) (lf 1044943972181147718) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 17249067233)) (node (node (lf 5167620109) (lf 9297978762848117375020) (lf 5167620109) (lf 5167620109)) (node (lf 35737953558569) (lf 138001863278660) (lf 35737953558569) (lf 35737953558569)) (lf 1990819) (lf 3424599)) (node (node (lf 10671546515) (lf 9298167919530025418806) (lf 10671546515) (lf 10671546515)) (node (lf 140750441922748) (lf 738665109437841416) (lf 140750441922748) (lf 140750441922748)) (lf 1925227) (lf 819747495654899752)) (node (node (lf 8412526040113556504708) (lf 1130493675819008012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 882795692824231972) (lf 110514274869385) (lf 110514274869385)) (lf 139104664576213) (lf 6420241642551826022428))) (node (node (node (lf 4630814725) (lf 7084333443002902364200) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 1044925283906158628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549291054346977352) (lf 9076870070726705397868) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3178761)) (node (node (lf 3154370575) (lf 9298167914032467279916) (lf 3154370575) (lf 3154370575)) (node (lf 1466523) (lf 1044943975603830854) (lf 1466523) (lf 1466523)) (lf 15638241445) (lf 3309929)) (node (node (lf 10134659209) (lf 9371954901322555981888) (lf 10134659209) (lf 10134659209)) (node (lf 117111747322053) (lf 74772696924168) (lf 117111747322053) (lf 117111747322053)) (lf 16980484301) (lf 918841537910636588)) (node (node (lf 8486322021408760414342) (lf 1130533258238197772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 7305793449980110340134) (lf 44535388872717) (lf 44535388872717)) (lf 16577880279) (lf 7895990175650529263644))) (node (node (node (lf 4764803079) (lf 8265006128515753967656) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 137999850012710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1024085) (lf 3178789)) (node (node (lf 663565) (lf 7896125293534955274286) (lf 663565) (lf 663565)) (node (lf 12685058205) (lf 138005084799056) (lf 12685058205) (lf 12685058205)) (lf 7986798663) (lf 3449251)) (node (node (lf 14966579351) (lf 698134917183275016) (lf 14966579351) (lf 14966579351)) (node (lf 12027736542807803314182) (lf 1153030365788028942) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17114718383) (lf 864791194952532022)) (node (node (lf 57728185999397) (lf 85221681332238) (lf 57728185999397) (lf 57728185999397)) (node (lf 130856783528134) (lf 108857020432440) (lf 130856783528134) (lf 130856783528134)) (lf 140753999134952) (lf 9298059818845317169180))) (node (node (node (lf 13356032135) (lf 9371954888128416448552) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 16844980280) (lf 65424767508519) (lf 65424767508519)) (lf 17181712606) (lf 3522875)) (node (node (lf 117108525670547) (lf 7822320306140008218676) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575607) (lf 1130538761970434152) (lf 12953575607) (lf 12953575607)) (lf 13282128667113555558440) (lf 783715955829489692)) (node (node (lf 1466531) (lf 137997836812296) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 882787995705966614) (lf 57729796874311) (lf 57729796874311)) (lf 17181802728) (lf 1008918479804039244)) (node (node (lf 11745468587) (lf 137998642053140) (lf 11745468587) (lf 11745468587)) (node (lf 48933972254741) (lf 1153030369411907652) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609606975676) (lf 6641602572536254922782))))))
set_option maxRecDepth 524288 in
private def p21661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39408d440789d20c9c51d8a39005600cc0178b9d16ce12f41ce835506ae0f141b884071ab935c619384bd009a0e741ab80291adf0fcc22a4d6d81aa2d72695c09709d20c9c5d48339173a01341ce802906e20f6c1fb842c993734ac34d416382f6017c1ad8a3b1472035406d8b5d169e025c26f86950dc218fc6b6802b006600bc5ce8b67064a343c0a78029078a03ac22a8163193633726b6c05f0109137e26f8cc89ad70c9c25c804d073a35a61e383549acf016c0424d6581b62d3c019802f173a2d9c6b1c3c71a1d35861e284549abf108422a4d5d88de11526adcd2116f134ce699866e9ab3332c69686949aaf1a2c19cc0330642036c5a7833906760eec1ff8b671a1f012406a8d0f16b935560a78049016534f62578d3d1759354e5da8b9d0bb612cc5d84d518b7a12826a7c05f1a61353634086dc8d6b1b8c35a848c9a9705ec0df4d498dc21b52656c1e3172918e61938371195a18e26a3cbb11a8b176c5da4cad87f632b26a1cbaf07ba2d726a0c17700ba333e2708cce9a7f09fc355866d1a6d34f62b98bb49a77109c5bc4cad87fa10045ce8cad16cd34e60198cb09a6f05dc27181aa9a6b08a40d44d338d021a746654d318646137c20b83609a5f17645da4d0d9a1a19ba680c4d704fa340465d8d289a5b1b8431f80849a571aac3364d29894a1402693cd230a0134966648d23994e1ae2690c02f1a3f04f45b34d1b845606a2658c32109660ff419d4c9b81aa2d7466c82350462338c1e383c504360f7c16b846b02e510c6193839f196110be217844308611a960a1807f09ee0e7c193837117622d9c0a0846f082a011c5d98b79172a1a945d584bd06ae1b3e1f7842c8d4b134c2c08267050216ec36a86e10ce60a940e1809289132ea41938073012213dc1b8841502f6070c27c8d1b087a1a8c35286a10dc61b2c37086cf0d7a193c64b8baf07ba15945ae814316ce326c5bc806101ca046c1408bb31a3a2ec425382670b2e12242804d1d8b06131c2504d1b8122022c19383fb06ae131c5d884011a33050c5b34d1787fe0cea685cd091a16046a689cd1307362ea2624c3251891344e36a864f09a6344c2dd84830a021afc355864500b6046c00180849a2b00cc0424d1388362ea2688c0491a1f053c66c4d0d8d021b0427e402d806200b45a74d0b84ea1a62684c4df083a0d82683cce900be1afc0428d058d56191214cc4f300e60dc214bc297056a0a62681c04119b5328e0ba8ca29a0305dc67e4cff82ee09fc0e981ab1976140a661c17703a206a4661808499fb135c03381aa99f705dc072827d035633e608d866b04eb1b2c3284113831e044c139c275055a09ca67bc60719eb1abc0ac4cf388de0d8c214469f80fe1a7a678c12908e610b2677c105081d33b623a855d0c19319e1878c66859b0b3c16582cd112d324e2e38c9299d70ec41f04ce989aa1402673c4cb033d3396203845499c7025c0584ce1860e0a4266fc11104e1337604b80ce99b7025c05a468782f6070627a81c08cff1bdc15486870cfd1bce14386df8de619c636f867099b3025c0594cd7829a051c0594cd587e2163a669c69719a31b8c367420182fa08040144ccf84fe06aa666c01b0941332e2718cc986460d7a663c32300d60d82368c6cb0da133160bd84f10941330e342863e998301b404c46618cc21b8c3204cbf89fe32f60d48cbb8d0a1ae265cc695196f1b8431f4cb587320dfc4bb4cb39522098c5044cb1808e0d5a657c4a10bda162422a4cad80a20d5a655c321067132a6191835c994f1b8434a418582ea06122c2c5ed0b09329619084a907160ce22c2c58508a9328e13184ab0076061a650c4a9071e140264fc17700ce09f40d48c9d854a19a43708672813307fc04c80ce817704a42398164816f02dc00780ba8b3f16bc2cf84a08c7717a42d28602883f107c31d865a8c6701441a94631801618cc3184c9b828207ea308c5eb0b7a1844221858e99330c3c30a4c9789a2140a64ac4ab0309324e185860e9923101422a4c8f88f205ca646c4eb037d322e04c8231019d32262dd84830a01321e12e82c8990b16b42f14c838cce19d231bc6370d4a10f2639c14718e518562f5861499031b2c33b4c7f864a05e4029802898fb31e42804c61800e000463046498dc6192263dc6e10d9131e633386ba98ef132c02983548d231aac348400987fe001c000800898c303dc630843c8ccf1b8c3304639882a10f207ac6390ccd026e0a6809a801310f400486a30dc6027c32480f498eb1b2c3524c7388aa0acc0a94c718a9a08f2637c4f5037d31b60bd81c098d7033411e4c69821e03fc014410981fa04240144c678bd611d42b586128daf05ec27b81c08c971b2c32546c38dae1b0a630cc610c9118062f4860098cb1b8c345469f89ee06fa31dc63b0d3d0cde34886ab0cc900260048001066e318e21e868b18c31b8c351460f8bd6183a62fc68b0dc61aea62ec1ff0471316e089834d0825090615e824098b305f40bf82c898af07fc10e4c55855e08e2629c5e905ca15243014c5183160b7410c4c4f86520cac22a4c4d84aa312e0ff82dd0591312626383568d67197c342c6e10cd118f631e86848c5f18bc359848c988f0fbc20746e78dd21b9a377c6830caf1bbc32b46af8dea1976357865c8ddb1bbc3764c4585ba086a621c6ed0dde1a0a620c2f102b1) (ReplayFast.packedGroup 6 0x2427c81fb06be0c9c1cd81e710ce34a45bc807d027a0dc45b384f7005e2e3c02e8d1e9a530c9c20d8bb309e60dc403c8d6c9a4b10641b04d1b82ee346a68fc3270012079c04286470c8a1a0435586c10cda325c68f8baf09de0dc268fc00900fe01e45c78cad16b9343e0bd828f0d3d32b626b8cac9a1712a426884fe86bf0d7c5d14c9989aa34921afcb2100be00241c384d5064618fc1af43c580a20c940bd8a3b1472035406d8b5d169e01dc04b8d0f00520f140758d5c975728ec51c80db169e358468746d598be33a235bc4d309fd1a962b58c988c7f00241c384d503ce1a6c34a86ab0dc21afc31f80851aca34a45d644d98ac22eba212c4251abd1236337848d0d021ada211c3db08a90f9e193807d084e0dc2004cb9508462e3c0e58423171e34bc5d984e1172a0f9c5d584e900120dcc19384d900e60dc40b1841502ee2ed42ed8bb10b0216ec36c86cb0cd61a92369c06719f51a960d581a700c608ac6a144d988462e3c5ca83e7064e00241b98bab164201740e886a5001a01f45bc827d1a5e2ecc2708ba908360e4426c8cfb173a2ec45b384bd08120d5a352cb2108462e3c5ca8bab07ce13a4193800906e628ec51c8371082a058c2378d0b176213645d9842708422ea41c88b9d097a0514028864d9aa60d5226cc1d100ba13846a64423972a2eac1f384e9064e00241b9817b00fe0dc421181ed037e17345d98d0b176216040a18b6704ce1a945b38bb117522e7469f86d3025e1a045bc864d199d108e1f38b2108460f746b6442397560f9c5ca8b211a1634bc21182770a32355a211cbb3175e13645d8858117562ea40048391173a12f41f3807f09d20dcc1938371082a16ec36e86810caa1b541f7842306ae2de4028805b1ae91b565d98baf09b20f9c5d584e900120dcc193807f06e210545d885810b761b54370867308de10b40f182a504ce347a685cd4517550f9e5ca8d4716422ea41f38071171e01bc5bc8d0b1745351e5d18009070a2ea21f3cba300122ea41bb8b9d17560dcc1c28b21172a0f9c5c7806b09c6072c6978bb3082e09fc203866f0d021b742dd85811a8d34be6978baa9aa70ec422a43e7808e07b404943e387c611141f34d3f8966100c2cb4d3d83a2327613f8c9d080d34d610884af078606b267cc283083a33e469b4d0b8396138c03584190d9b33ec68c46438a9e19bc34086cc890b1944365864280130024242807916ba01cc06a8b20890b12140044ccf81ca0ffc01e80f6995b05dc0e68d3489bf11ac23f448597461214038806f00ae2e3c2718b9516f20c8c656448596422e8c02b848500f62e3c09e8b9503a22d9c0178d58890b2c845ca8ba300ae2de45d4841909be12145c744df8646137a242c48516411b6e20e82811a15193e5b38b95176209cc1338403109d137e0e884e3199e0472242c0771ad9047613e8d3680132eac08e8b2109be0504274832707420dc420a8b79175214645ca80930c9e011c0218041173a2d9c5a783210012121226fc11d16422eac0a08b951746137c0488b790c9e2ea420c806907462e7419184851a31193e13b827d0db5121669e848489bf193c5ca806909be024c009804700862e745b38d3f17522e3c20c84eb037e09dc6a944df80d2137a6abc17b0d3d353620385810b7635343374c8d8b9a0a5a36dcb8f02f63232241c3ff007a10f435186a70dc61aac34586db0676120c2dd451580d61452699c06b1a66101a6a9c0e507fe046c21e86550d021aa269fcb9504fa138c0348323175210641b086990d96194469dc11b01ca3462695c5cd085d34261928356999f326c1b04cad84fa2ea420c83610d361aac33681cb1a6d137e19181c303da2e3c0bb84e304fa137c0d5464f82822de226fc66f0d021a741b084191751121601e83ff01ca0cec08d868906731b84327411d975634245ca81e309be0ce42748327023a12142408cad171e017404286450d5619b420381ab1766058c2eb837117620e742598b9c995b137c08e817b1ada28ec51c809707b60f546b88d528c8309f40d544df972a078c5ca8ba91746047424184811a5e137c5d94639864a01346b445159a62326c20344df80be34c420b869b0d2a1aac37086db0c7e16ec04282811ab50476656811c88830ec41f2440782ee333a19cc4070059058e13f827d1a762eca08ec51501b62d3c06a8b5d012e28ec51c8b951a5e2ecc08e822102c62e8c274840709be2e3c0bd81bf088209dc18a82a70cea1b8c3458ba906720f6c1ea8d711739137e02e84e1198511060b18ba309d2047428a8d2f01aa2d740bd81bf046608c40bd80db169e101c06a8b5d08822de402d80850c821b8c3458d2a888305ec06d8b4f01aa2d7404b8a3b147205741458ba905920f6c1ea81511ae205cc5ce813d08f20ce45b3868b07fe1b8c351844082c734bc5d98b9500be058c26f8b8f1a7e1a6a08ec5151a5e2ecc5ca80db169e03545ae8cdd02ba2de402d8281023a2e8c20380850c8a1aac33c82a70492145c420411d80b6036c5a780d516ba058c08e8b8e8a2b2ed404181f102f6143c28e851501b62d3c06a8b5d012e28ec51c85d90bb62ea45d98bb102c62e8c31c83d507b61a8c6b886e31aae2e72684c0db169d06b6290852c823b138c191817705061074684869b0d321aac365866d0ca206b408e822102aa33726bacb671ae7)) (q (ReplayFast.packedGroup 6 0xd861918360835305dc0d441a782ee069a153c38f054d19a635586a68cab1aac34d46358dd218d2329c6cb0db10aa633e82a88c6b19ec154400b8c6a002a328c06b1a6d0a6619382988c9b0e146a7464982f2339a323c5ed19a919162f58cec8c6701ac66540bb829202ea309c1df1945183619286328c0701dc64540ef829603ba2c7c5ed0b1d17fe2f5860c8bfb17ac30941bd82f606f20ddc17b0375054e0a38152833f05e40cf419d82f206720ccc1790331066e0bc819a837305ec0dc4353864a0d4a1acc32506b114962f785248bf717a42ff44d98bd217f2244c5e90bf50dc6193837084bf05fc12f43f986560fe20b2c14902c9120e2f4860286ab0c941aa4351864a0d42203c07b080d10fe23a86a487cf13cc1f3442780fe1b5a202c32518ed0d7615e82b7052506fe26a83231a4e0d720d5c11f005101861c7843e800f00b40a08006805f160c2e9400989ae05dc21381aa800f2ea40038b79005e01845ae80691746191c27b802d00e206fc1ee8baf064e0dc42378b95001213440f28a39005a28ec2418b9d080a2ec425384fd0d7a1b2c33b82a504ce3462241c009071e1912003c009172a2de401780691746191c27b802d00e20c9c0df837105022ecc5d4842100c22d741ee8baf09a211bc0f28007000228e451d848909060e3c5b38b9d080a19345d884fd0802099c35d864901ed12265ca8b79005e01a45d18647037e0a042448bb2837f2de40178069174601845ae83dd175e2de40178069174600b41cf8b9d17520dcc3228b94805f2ea40168d19147600b451c81bf005e0dcc32384f700e20c9c1b8846f00120e3c5ce8405176213640238b95082a2de46b982670ca61aac33c865103860a92202c047064e131c2188355080a354a328c02d0c9f01c404944d9805a136468c451f8ac215e226cc1bf0c8e00b4038800904ee1b5c28f84d109b1147e078864f16f206fc01783730c8e13dc0168071064e0dc42378009071e2e745ca82811766108432682771aae1b5c11081c3008e05ec27e86b90dc21b2426c854d0a9e0f9428f83b11a3a103c1a9464d805a011c1938a391476128c326464f8c8e00b40df84f700e20c9c017837306e22e545bc8281176610842378a3914760f5422a4647805a2de45c78067037e002426b8b95005e074c1b98ba90d9a0c9c323802c805f2ea45bc81bf064e00b40048b95005e2e3c0bb84d703a609f467e866f0d021aa43608ca10a022e74251839f08620fec21e8647882a106c14c8bb28907050c016402f837e13dc5bc8b95001200b4039832703ca120c1b8841509122ecc140802f0d02195469d448989ee00b4039832706e210540048b950b9a355c36b8489173a2ea4004802d176a17545d883fd087a1a8c371868b054e3462241c009037e05ec5d48b79005a02441cf869f173a09dc1908bb509062e740048b9503ca00b42ea81430826193a241cbb309a6106c2418d188c8b00240f2802d09a210fc68c42a7807a0a9a1abc1cf06ad190602383a48c73130c31c463f860e3132318c6810cdd05460e98150837f00b40a181be890b073c0bb8c97045632f21e2c3b107990d5e0bb822b197d06fe5b38009174613545ca8ba9037e2e3c0e98631090906fe5d18009172a2ea41c18b6709aa0c8c016817b00e218c45bc80e508320f141b08bb30d2a1a6427a86e10d961a84328843d1ae60fec20083ff04ee2ec45ce81bf098e0c94023809106ad18c60a0802c890b2de420c8cfa887f00f46508c5f054d109e65d8500880f05ec1478c6e878b0c8c36d435f8c621a5a19dc47705d30ec41ef42a7864212a468b428d86463492076c58508aa03b41fc402f89a600ba0e0c3210675058e0bb81aa82a305dc26b864081d701ec0bd828f0381039e26a8cc8805f1b0436e8c88805b2c845d4802d082a039c5d180090736079c27c8b9503f600bc5bc8427176605446ab8b8f00ba101c075866e82a32e54017812f16f100be20a80e7174600241cd81e700b600bc5c7817709ae058c68081ab175a19a46b28d2c805f016c20a80e7174600241cd81e702f61a7c13b802f16ce054404283c500662e720a8c009082a0e6c32380eb8d021aa421e8457087d00be02d802f090a35ca073c00907360c8c26a805f0c7e0d82017c02f010900b61af832700122c845d4839b09f22e540fd8d1f075e0544028802d16f201f407380eb00ba01645c78b5d02f613dc0de8217818a00a2075c0e700fa00240758bb309a6085c67f8b8e842f0144193817b09ee06f401480c51ad903ae00481e71a1e2e3c0758d21010903ae00481e70c8e191434086ab0d8219b464b8cad1a8500b6004839b03ce016c10b8b8f02f61a7c03f80eb04ee2ecc0168cb71a25085e004839b03ce34045d680db1ac62d3a075c4f30012079c0bd807f037a00b432386810d82325c26c402d80a20c9c00481e7010a03540168b5d012e0f6c01480eb1755054600484f917522c845ca81fb06be0e6c0f38a3b14722d9c0a2807d1a5e017402c8b8f16ba05ec34f84f7037a343c11a823104ee0a34145822117662ebc16484d3192e1ae435e86e10d961b2433b854f054e0a942908bb5062a098413380db175a2ec45a785f9042e05441744d2f80fa00bc00481e7010a191c32286810d561b043368c97175e13bc1ee8b5d195a2e3c694c17b0ac206f268fcba91642) (q (ReplayFast.packedGroup 6 0x2a7266ac9a9135a2674257819b038607a40f5895f19aa26e26c4c9c1137a129415882c3043a052c15c814d134208e41158d87041e26740bc8c7f005226a419389ad00d60de41ab4d8782960534399873100513616107899c8c6f105c31b8d309b0706bc0fc4d81821605126bfc5310a7612826bec4c30982102a6a2c6231a890d0e31182e71ade18042cc8d76826f0d0c1d74133826604dc0144d7b84d635a26bcc205047935de29c852f094135ce1d88d73079135d617385e90a7e0ec42418c91079114262848369074935ce26386e31a1235c60558152888b112c222842c9adf0b9c2fd4d6d820609ca6b4c4c9033d08fe28c85e4847708fc15b823a9acb11bc091842c9ac7186c2e28644887f171421f4d61820a10326afc1af06bb0d7411c4d5d8992066a0ddc4f50375356e1fb80ee9ab30bf43044d4f8772026a6a6c4c5033531c605e8c709a8f132426284829a8b0b9c3004d438c36157c6494d3f8b4e17ea69ec53d0a66128269dc2f30c0d34de12a82709a5f11141e64d2d8b6a045c14b46df8dbe181a338c10b081d196e338865a9a53131c1aa4d2789e206ea692c3f301dd348e10e8219098a0672690c10304e1347e0c5826e9a3b0fbc2154d1b86d6128268cc0770051345e04381fa9a2715043004d0f85fa181c357815a9a0f0af410d4d03856e086a680c5b90c0d0666264819899ff045c2da829499fb06bc11b4cb980ba0e14271808519720d825dcc4b7177133ee0eb8ce698c70ffc01e8c63038133e625f804503351b861d086e099db12d41328c3c99cf00fc25a8337196103a6074825e96cf100c5b34cd5806619f2350c0770d41328626b8ca09997012c0cd4b4989962d2265bc4cb00a632da661c04f099209ac0ce4cbd89562ee265dc4cb00a60d6263bc6bf090130ce25584d118fa2ee25a4c0531a11038e0718b4901c230ca371c0510dc5108e1ea842298df137468d44b584ca12d2624c4b7195512d625a8186987f042c13843b38766149261ecc83054930de32a8cc8984b0e741aa4c1189ee06f25f7c37f09fd2f4e1df83d110692ee601b820d03092e8e01e8263030d058e033827d02c52e2e264819c96ef00fc1bc818718f233a25b2c2dd18ad2d6e09180ee961707bc022807119751a7625f819a8c630fbc6ae4231807e12dc11882630d2603d40c3423187fe0702071c14101c62d9406c8c3281c732f45ad8041171630dc03680e301260dcc1188bd300ce2c2c612841909c60d8434e863117462fba585c373073e0e846088c3d039e31ba118c06d197a2d6c02080e3012e05ec1188c25064e13dc6ab8029037a0c1c584c25b052908c603680e30d4230fc65e8b5b0082024c1b98097171630dc5858b0900d2106426d83610d2e319413a8c3d074632ec2758c11177206f425b803f195608c41dd80b519b20b8c10d427589f215e2071c091186e32f45ad80e317dd054620c837d06c1038e0208b8b01c62ee40e181510cea19cc64086670d0a1af45bb8275187a07b45e98067034a19441158c77184909d613a8bb896ef01b413b827d17a6193c6248c3d187e12ac26884fc82a32ee40e1815104ee2ddc13e8c3d03da2f4a5bbcbb9038601b427c84ab03e6312461f84d109fa1aec33382758c262dda0a8c2a504c62dda071c1c3012e01b45858b0903d207bc5f78bd3187a019c26b815104fa19ac34282750d72328460884cb18fe038c08d8419184a10c41ea83db1add32fe25b8185066e070265ec0df186532ee27584bf196f352c0de819d0c7e066a656c4cb0339181633f8604994b132c0cd4699851a106431bc6370d310d7e0728095006a0c8c1af828c994711bc2204c9780e60e840494b7782862dda64ac0470746024a645c29704fa2162644c03f095613fc35d8c650cce32ac0c283bb0412340a63bc3dd187d31be26b86cb0d761ae46328685186e0a9c5bb813f17de2e545c546d989ae1b62627c4e300d608ac3524c4d8a8615e236ac4a90daa1aaa624c23509e231b2350c2350d411b6e36d86aa97372e6c654428d80d20a325dac2ff063d2ece12a826c976313d40de4baf829e09ca5d6c20709412eae221844b07c92ea623b81649747072c08e4b9f877a32925cec3b107912e6e63a8698972f129427d4b9580ce054236cc6d90d992e4635d8480971f12a40044b79894e1402355c0390d552d9e25981c096bb11dc1848164969f011c25e835496431a140d24a3b9992348c2404a3988321b4a327c1ed0c9d28d60bd80288d471a8c5cb81cf17191ba6206844b079514162788d288a07138c0e586d28903141424085028dc7102462446e180e61a5233cc0e50cf10ed61da809a8dbb28d451b84548db7317c36546d999761b2a36bc6cb095200f435d8c6503811b36031822909ae06a2365c4a909fd1b2627783708d8318cc64d86508d570efc65245838bce160c2f246a58d4a18ca354c44308960f82353c63309c608a4352c69d0c6206a2351c1e503962e42350c4f103791a7e34f8ba506ea2e7a34fc38906fa2e6a005c64b00151a6e27b83708d2b13a41b840ed989e03b2345c4d719fd1a0602e8cc28cfb0e1c683435789ae0d5a242c4d7090919ee02e8d3c8cf301ac67c467783a63402337c3251a390476035811c82eb05d464a418382ea060a0c4c1750311061e0ba8186866b0c8419a433d86420cf20d2c1770349) (ReplayFast.packedGroup 6 0x12a41c5814b028e05340148327135a13545f786bb18ca199c0e081870c260fec1308115132d027e11689db02f62aa40a58147057e027c0e181e90e7e26c44ce89b9138226a44d2803f09560e2c68586bb18ca199c0e081870c260fec1308997008604524d8c22d13b605ec55482bf013e070c0f480df0e7f26c454e8adb15a6001c5dc84d109521b1a04fc2bf08a608b44ed817b15520f2c161814b0562051c0a6873f148e26c456986c5064e00a40228219000e076c3ca809f1069291e11689db02f6114c0a58449029a2a340228a46951b08b44ed82bf02f62aa4546804301be26e44d4838b15852a36229814b08920534523c029146b0c9c1ef473f84121cfc51a8aac8e7f011439f4a3582f62aa45238a35071626e41068a3e946b05ec5548a470296053451a8a8d064e00a402180df158726744dc89c1132e076c26886d707fe26d215fc453045a276c22481ed09d6352c15f83de955b26c41068006948f291c4d442bf85720afc370812f0b9a0a524edc2c3057205340a489db155a08e40674aad9b3a276a546c4530892113c4d6820d0db9276e4ed80df15192aa60a5814d064a011c0144a8d93b6265606c89949513158411c4a47841a28c24edca47156e26c453480d113b529a616182b9029a052406783dd0471291e4d88453089205340a4835b01a2276c067856107bd290e2b78ae2946b0d6c3624a0184ca20b24fec5990b1d26462b98ae292bf0f9c0a247518ae6293239ec573132108b6116873c8e9f078c5424701809e35ea363c6670d7613f20c0c39303011b16229844907bd1a9e03583568d3b076c65e4663931215bc4c8449780be0d821d5c325064e0eaa1e7c05f03ba02120c4c1d1010903ce24b854a811f105c65c4063811e018c0c48985008a290c15882c3043a03cc55489bd079e1a7456b808b17a50f3e0eb8a888313023c06d89bc81e726f40238d94811f018c15882c3043a114c0c4822d0cc61a9c02383cf01e6023c3628211078620d41238561110d03ce22780470086103422983cf008a198c10886c7078622a445680f314020e244fe40f3828e1e9c15882bf01e51b1e02386c581be2a72353c2b105860874031822d0e02198a079c0f304da2242331c45312be011c0228043079e1a746cc89971352113c4da840d07fe22b2321c37919d10f061ee81a981aa276a0c4c1a90312078c4d280db03110cf636286911955062639e8063008e06a432181890782075c53a41898586018c022869d08a6011c1e78043035200ac158821d0312267406f80068313075c0c483c3134906262578521028e1e9c29686c50d8e1a4407a833d031203cc4fa46438d4e075c54641a980c600ac11681a90782083c25881850cc61b0c3218989008e2ab2321c3c10962083c290852d0e7a011c6cc41a985620b0c10e8453065a0f3c0d486430e7b257c380c0df12f1190e229832d079e011434e864313391a9e4c48045148d06a6257802b041e061433186c3035227044c486438786022c41a41a9895e0cb429081a887830f04029804712cd0f064b88045146108b607080db136106a66cc852c83030e6c55040a18c8606a2031c2b105860874229814b05720534031822d02f2060463f873f00520f3c19383c10142084466a89c1135226b44d08d89047208ac4dc81ef0a36257c1bd874e8143114c1e782c3028e0ae44de8b031b2e08e4534822b0ea2028438043c185620b0c10e822d029a052c2298c7f079e1cf451a82b105860874229814d029608b463f83cf0e7a05e4014818100c60ae466a823907821a9a116c06305620b0c10e814b057205346c8869d0e7a08b411c817b00520c946cc8325146b26f46c78aa8845b1a7439e814d0292361c35383c1160608b406789e48783361c39e8453029611240a683c115b60f7c1158327146a2972353cd87029605344de89c1045626840bd8029064a366234ec69d1b0a26f234ec20d0422290a031c2b105860874229814b057205346c58ac31b3a08dc34e8c3702f231fc39f8029079e0c9c6cf89a1132a26a44d680630d4e0de41bd89b903de257a6cfc2111b42361a61bc2b905620b0c10e8d8b1b3a08dc5618453029605346cf8211186e361c0148325079e368639e83c314aa08a44e94d9f934226544ce8229041e361a61bcac304220ac4161821d158636746c5869d0e2e12542298449079a0f8439e8c371b311a766c584530d3a0f346cf473f8296053439f469d838626840e281cf133a1a744dc4d9f82960534108873d1b320f0463f8a5d038a001a6cec14d0292366e2b080ce8e7f066c0bc849300511cf60a5814d0e7a1cfc0144d999b320f041de89a89b3326c41e18a9c95870ac4161821d029605345618029137a05e4521820d028e1bf46c8809f0e79364622983cc986f114c57b83cd06a92bde1cf839d03e92b0e15882c3043a362c4de8453064a0f3c5548ac31b22290a561c49303362b0c57b81ef1b292b0e0e18a69064e2b0c03584e3064a2aa41bc84a9186e138c35f8bef15ad364e27c81f89b17114c0a5814d02f600a41928493079e362c4de8d931486066c6cbc1e91b2b036c4c24d93864a2aa46c8c20d0e7e363e1df8ad69b17114c19283cf1b1633526c6c1db18fa05d26c5c453064a0f3c107873f1b1626a41de89b09b170c946c54cd589260c9c1928cd504221cfc6c5c3c30782)))) (q (q (ReplayFast.packedGroup 6 0x5360f4814c83ab135c0ea418980ba06221e7c385079d272625b8b768dab0dfc36a499789aa2fba36dc38b0db51b661c586d8845b0e3c116435f8b5a265a069c0d306bd271e1fb8d6493830fbc6b049bd85be34824dcc1d3194126de16e8d1e936b076c619415180d205424d8c03f197d26b617b8d0092c70b844b145c388ea170a4d4c03f189126961c88d38934300f45b346cd839e1b324c4c4771311034e19380d2933b014c652499b83de33e234dc3a3169d01fe03f869a8c93014c3244569861e15a40d88c5c821f043c0a9499784aa337a303c2fd0c0d26560d78ce09323195c37681590502181a4c4c30d019a05924c2c5ad081d26064bc84a10bda0964625497d84ae1f3a4bcc1b10ab631724bac10304e609b42c382570942156c3e7441f936e26d422a413982722d7204ac41f02b100d6155821a8017025401a800a92e3315418f496b860e33f24b3c44312cb16b433849638b4e13624a1c2bd055a24960c5821a8f9f08e411e80971a311e0616e8d0704dd170e2b385c30bfd1cf62a1821c8c3f1e04182873d0c3e249a3c0c3050e7a249c236c46d08fd1d4603b86868d2f1a5c1f2474f8a92180239ec47908ea0c1449382b908b2115c22d845d124624944948d750f9d1a5e66e807907bd198e187855f0c1d17ee2e18d50889300cc254867c874300c4255867c873b1b8423783a1097a10c45a783ef1aa50d7e25e839d184a01fc684869506af0ec4318422d83a62e3a0c0c28d1936058a0a6c07109ea32da02cc14b029a0162004c27d0011018e2d285fa805b01d409d402b805a0d5c4bc802b01b2258a015c02d06ae00ac03c897512fa01dc4b5835f00c625e41be8c4f0cc500ae016835712fa08b41af814919ba08844bc802b12d629a44ba837d017100ae0c08357005a26244be822d06be018c229844912f20f7c19380d300560134024804b12e225944b3838907fe12dc0e08c650d76342c34b46c58d8a2aec55b838915311b163628aa106fa2a72362c37706ea2b3a1abc22d130a0d5a352c14108591a5e39e898086af0d5c03140b980d602e21e0c03f096e06121abc147029a02c411ac543016506a603c8a68830305340a4823500ee033a0bac01d199902e627186a4805b00b403180e11321020e25b8ba2805b018c116802d06e618e40c0802d045a018c1b98639154a0e44573405982f2012c014402d805a0384569402d845a020c0318147029a038402c802b006600c43a780b9042a00b202cc0e100b20f04116805901c205d419381a901a6013454e41a980b203840ba81a90296053434b8c7f000e2b6c52e84ab06ad1a5e53480d513a505d6070805902ea06a603c81a882eb038402c83c102ea12a4070805914d203544e68adb06af01741ab417581c2016411683c1064e034c025835f00c6051c36286bb18ca199c34b80b7041205d400346c59a162b6a02cc22d0d8a01640158033006203843a8806280b3020c1af8063028e053402c80e1016602c434b8209042a1a4c3c0802c8d2f0eec377874e80b3018c006869712860eec02c8c650dde03843a7469780960034041835f04120164333817501c200b202cc0590d2e03840738ab680b305340a4805f00ba016452c89d7046a033a4a1c147016d1e0607a81748ea31d3c0a3814d01720854003474f878e2a72377c4a919550d7e031874f0dde0d7c0e1822d13021a740ed89668e9f1bbc0f3874e8ddf070c377822d0d3b012c34e46ef86be1cf40ec87508d3b131410a819a86bf05040a186ef130a070c1af899507460e843c08071028e053404f869d19ad1e06224844f0856250c0e5844f081a052c0a689f114c229643c08a54932b070c4c2835f0c9e072c25c81c303ae28b40cd82150459250e0e58a1086bf250c327835f14a1250e54089f5142a052c224844f029a0e8c1d0840d14ea10ac53c878187fe10643c18781011200a21afca1500ce05dc54089f50892113c049806d00e6273c2158a790832138c4a1863914fa26941be835e92872a044fa844f081a29d41ff837712851bbe3778985801a010404f46ef930a2a140e186ef039629924c2c1c30dde07940e78a508ddf052c0a6817b00e22aa401483270d970e9404942bf8296053415f469d8a8602c2031c06315ad0ac6020809281a7052c0a6817b00fe00a2031c0d300c626f416182b10436035e2298147029a02dc058804d0791034e03189bd08a6052c0a6804b01a6035c229844907c201b4070898481af01cc03c898501ae2792069cc7f0792335a031c06301ba2612031c0d313ca0274036806283ab12940ea84fe8a0b13ec62f86aa8a071bbc18d449380fe304207bc291039609f441e400b801603da116c22d013e01bc038807300da1414249869d0832050c36580d1139e273428189c68d9726944d08503132d1a764d680d113ad14164cd80d11391124e4da80d113bd0afe24984950051027e15f809f1486018a19bc4d50d950afe11689db02f62aa40a5814d057e14140e181ed03d20cdc193808b00510cde34e8aa5147e2afc1df8039041a12dc0c28375066e32aa34ec4530892113c4ca899d0d561b6c34984d501ea1a7436e499d953228c426a869d095631f24cac37f07162a62282c9db0a0a027a15fc9db013e0afc35089948e7f0c9c1f042bf845a276c0bd8aa91352070c0f681e9137226944ce808b007e) (q (ReplayFast.packedGroup 6 0x32da5b3cb67048a031c45f84670f592d9e5b388ec8bfb0c142fe4d7187ca15642508d7f098e0f22310c44d081917f631085fc9acb3594122824710713596422824d111535762a0855a9aab0fdc2154a7999ba003466c4a5994b229e2681cd03063d33e61808cf78c520c7a64dc5b5022e33da608c6290a8215da063cc33018e31f464d8cf906020c3460881729aa3078c0f381cd1775347e2b0823a98a3117c49a40c798fa314467c82b519360b7468f818b018d347e63e8c5114f1346628385e498a333e417f8d19056e0ad416e8d1f0316314410d826d0a86355400b8c6d028613ac0fd4d1999f20ad416e8d191a3d34e61fa85bf0b3a2aa2690cd3d0a4b14942504d1f9936347c64d824702da2d9a68fc46702da1e6a68cc18b194a07c267ccc7d19f2326c23387d71823304468bc463125d304616e8c109a0f050c0fd46af85fa1aba11ac235043134064b781e5130533fe28584a099fb026466e821c99f30b7465f4cf586c6338623783de951b11bc5464cdf8a9a0f8a66bc06d0126003c0674cd587f211525c9c2fd135a046467a4b29977a2ca40ee8b92997b01d404c4c9b993631f449e82dd197a33361808cbf8c5a0c7a357c1ff046e317405e854d0d5e056a65ec87d048e23b265cc0711a9532de310831e994b050c1364c9b98fa24f43168c9a9943196c1444c9b831631f449e82dd063e0ad415b826d18a2053c3f8810b08c2256264cc1fb03e6324e038868698fb0c540d546af8d5e35624e7c3fd17b925d60ff89748a7b14f44e74975861a25d2638c55d171d31ae05783c498ab1aa421541b98376109c0dc807b085d0c461888c4b8c3617f2492c5a702060b8462541ab8356249453e85a70c4626de28c85e692eb15846354925986606aa395c54d0e551e2e09e89888a67094443e41ab835614cc4ba47898b5a042c1394533924a07fc16e81ab0f161e24299474389da174a299c25110fa1d0c0c58b4f0a3207ec62883bb043606c40458cd70a6614f469e859d136d312e6b68153042a120a619c6231865312628b83ac988b169c61bc6231add30ce2a08962924b06ac4924c258b3a178a1d3c365074d2dde1038524951b2a34215499182ce209a4bec18f04e517f62ae85fc92eb093c45f4925849223b2438c61918cd1d1623a84408e870b744aa887d0a862492300c53f0c011cae05e84408c7f1e3c0b941ab8c7e06ac438872b04aa0c1c4de8a7d035e265414985d70282360a395c97510e218fc0d5872b02ce146412782cf0e8a1d0c44e880713e225f423188b092fb158408182df02a6147c055852712862ddc2fb4975835618fc528878c92870ad415e897c90ff181c67f815890e305cc0d5863f049e1eb423288b10e2311dc2b087108f1b093c46047658a3215da08fc10b04ae047a395c63f14f91c4606684408dd709b405180a90dcb05fc54e466383fe0c3c2af866308a613d462e463f8f1a0b740d5825110fe051c08186e504aa0c1c31f89bd04da17b42f784c902f2062c39584a10aaa06dc62e46e582060bcc0ff82dd059e21c40c58c51128635b410d826d01521b9437584c10a6605fc15a863d12ea0c6c3b2899102ce1c42438c2dd02062f4c231887093e30bcc61949819ab231c40ad487f83fe0b7443f818b0436150c550487f88ce1e6a3c7c12913111e360d582dd184a051c0818a510f1a1e3c12889f110fe14cc29e818b13020ad41364c25984a119c3f94c2594a206aa608c10317a506ae54081ab04aa0b74608810304da062c52c4b5d8bde080c16441ab83562a02177c54d0af106ae1778b5d059e309412488ef11a2203c5b381ab18671b943758a479322291a0d5c103059e250c52c4125824a06aa612c167182309245b34bef80da024a4a1c2dd0316250a5e9c0af02a52d762ae8b5c977316ac28885e6975b065c5d1c5ab04e517f623a85fc96bb2d745c7c61b19252d765ae8a8096ef16444de4b6788ce1f0208fc11f1a492ab60648aac96bb2d7430d864496bb2d7452c494384da09cc4a185910a4e17da5aec51903162d3c68b8686969f14640c581f296070fbc67742178196085a573c14b04ae312a063c26d0206119c3eb40c1818e030256dcbcf170e09f45f4410d821a35c256bc0bf05f2056a569ccdd001a336a567c12713112b0e16f89bd0206054c13680ab1ab92afe4ce841295770b7c66f4ab788061b5a556c0c3005103060608028955309642c74aa584de09c4027819a9543118c23387e48a4b0edc2924a9d84ae00a254cc8a5048a23622e8c24d10bd173e2e885ce951b112c1ef4453847201dc11e40d788a6035c1e64a8598b22eb41644a81849229d6127888a85df0bbc53a407780ee352a53ec251049e20e253cc8d9048e217a53ac2ed11a129a612c82c894cb0c9419383a494c302fc0ad41578232055a51ac32914692976026835894b30944124884494ab0cfc1e441118222054a2e7c5cf0941294630d8c668767080c1d94a478c7a0c6a44ac24f1129290e1288850947f0b8c057821c9463157c2bb4a2d8232056250ac1b103e528462e0855493eb15542bb49f184a20924127887f11de23040c581ff1889279619f841293bf17042e584a0936f26dc15a898093b7154c2ac84a093af062c0fd49d388de0f924e7c2dd032e156e0ff821a8aab15542ad84a0939b0dd464c4971860225c20c0c4e30301) (ReplayFast.packedGroup 6 0x2d241e44bb3864e13dc03f8d3909412a9628385110bb615cc552817f057a14925adc3f716b51ede3db87a504921e7a3dbc24f048a1eda595c4f71afd1b7e23b8a351bb10fae1f683ea86a310141a8860d098e09ca28dc4bb097e09ba1edc45b08ae24da144c2f70dbe0a221eacdd91bb5014e029851b075a014c28d81fb032207c42bc852700560f541ed8365064e0ebc65d85311afe314461247e188ba116422b87e080a7014c6244b278e2e093c3904b2580222eca029c3db07aa11e46f5862d0c46145c1d785790986149c015805306b231340cd8943864e05cc0668ddb092637644a1849d8df6119c39642579aa2095c0e781e51649095e6a88b2703962caa09bc25719a9014e1b180110a2e188c1d781370986014c15982dd093a1152029c01100a2014c1368cd58582096466a4deb86c6040c16f80790a2e15e46f583af09860d641e381529bd7059c08182df00220ebc0a28bb380a62ecc09d4de981d610a20fac17902f607d2399c249049e1cca0f8c17903e101560c7805496b7095c5ad40f3891e03ca135c40504d5379e22d845d08b21f9a135c40d04d6102a067c00f001a033a46acde704a2091c46a4de79082092442e4de58216376a41fc71904861c5a3f5c45b08ba115c3f541f182f607c2109c2dd0426065441f4a5d8986297224ec54b093a0fe26f1c0cd0e9937860398ddf808a024a6eec04517dd376e0ae81449bb3041c07d8aac9baf065c25d87809bab34241e84dd38842108a3fbc24f0fed2a7622d882388b2208a46bc24511ad211e22d8459126120fe54e82c890630944423474d8e9a20fc1238830929b150c635480380ea01b40a247fb8ff60934401488589ba1b4a418c24510610fae1f58862907f20fc12688849057116c22c845712991d36127824904a220aa39dc74d048a1cea08ac019001a04526d3c59b1b4d198612981fc8ac704140a94085810a19840c241758ac605d42504649898a067a248c649033e13141e4402d9ba200b214fc29f10b6214414d885e84bf067400c849104bd374600f8019019d05d60ba8023019d373e1ee83a49b9b151c2d184d88b17162c12f428784a60bd41434db5824236d26e5c5ad187d1bce08c86f294c30b8c5e9410f85c602a4087460b85ee182a17dc2fb14c12606183898099ef0b6c17f8cf69b930b6c031448d82ee12340d34dc7918e0a6c4684caf8b7e32ba6e2c5bf07ea10a26e1c5bf0b9234f2657c5c91afd31462798cae8c6b06bc62842d1889a03ba0fec1fd05a218d251fc543147d326e0f685e4932b0c1c0d782fd132a326c1494dc18b0a16ca3a7c2e50e9d33fe17282c88c2b06340f945678a2633fa2b1c0210036033a185c30b08ea159c2b186149b7f17143674dbd824e0a5a2e7c2d7063d159e23a84a10b9e159c30a458d8b1a0fdc12f42ed85360bb26b4c5411b2e1362357c1af060e1aba58cc1af060e3172017c5e5005e179a35ac6b501be038458c4b5796c203545a146b596ae036c5a145938b261ad233fc17902f607ca2a2c1f31ad207e2105c20b0cfd12262a285a3091136ee27484a09b7314fc1e24d8b8a7e0ec46c54db78b4a179a4b5c5a509110d7618381af12d6197437a86071ab216d42a6835c92d70bf46ca8159017a045c4b582bd132936d612d89949ad301146b446f385ee16e437989ac85170a2c11b4db3843636c60258daf897e0672323c59b0c8d260632b86ed10fe0af44c04dad8b9a04bc6468493085d36ae097846f0d9d32b62d485e685db0bb418d498185fa2602516c2f5145901ee186807a8cb7014c656428782320a1c32d8158853f0a7c47c82a112190a7e14e829f11f536a6180831e9b4f16a42504d97843a086c0258b8a8167008400980b292871a8c4a181db03b22caa4a1c1d70d450126025804904d906ae2aa8942818f031c31181aa96cf095466540c7818e06ac2d389b6818f031c6cb8b669b4b053c34e82729997053c6654d9f802e003405a4d9985fa05626cac2fd02b5347e6ca804504d9346e2b08440840b081405283b498ab11bc62a4c51819a347a5b3ca7d0ba3174445247cf80e2347a3b7c33f081906ae6cf8d1b1b3e06ac6cc8c5104ae0af40bf8da516ce15843b7810305be118c497810d0f9e054a628cd9f1a36367c6cc81ab18a136966cf8d99056a06ac49e8c51937a16b46284da3840a353a6d0c17d02f608e26bcc2171af1367e0b68d989b3b0edc31842858cb60a126cac26d02be066a0d8c2df028e29a411c81b10941182e2dc860a99c736546714131826a04c4014407b819a26246a5807b046d36666cb81ab0fae06ac233893c9af308ec6bc81b50051365e16a8ccd16cd29a62f68a689b2b012402582729a9708f411b84f11a95043616f810c9b0f0fdc22a4b6796ce361a6c8c17902fe09ba68dc1ab12791dfe1f283e3076e346a3bec77d0efe00a255dc5ad1575332e0af8ccb04d921fe17e86570dda21fa0afc26d099209c2076c15f01d935c61d883e50aa635c2540ca8115312d9e0b68b66855319741544d8f84de13145524c7d83e607ec0388c6c92fb041c4be4b6798fa2d9a6c5c3c5079201346714b67818e2d9c54c4d89848a22926b2c5170bcd2d9e0638b670c5a26dc6b24d87818e361c12280c7035622926c3ca8111b1361666e800d19c535ee2d5859d13b535d623b844096cf169c5b34cb7860a))) (q (ReplayFast.packedGroup 6 0x138c66340f58bb21e0c2eb8bdd17da01040a88bf10a322fd42458b99007e32c434980f50d1e192c25986d1030e07145de840702862dec6678b688da32fd424586d91731122e0f7869c82a317645f487830bae2fd45ee84b317da1bac1de83350d1a1a3c36186d10fee14b4245859704c205445cc81ef1b5d05462ec85d717da1bac5fa8bdd09661e0c5f483bd066a1a3436187f70a5a121c3448ca709ce26c40e181c5177a101c65c8b7b0b9a054439d47f78412083c4cd8b98867b0f0c01c833d1a691e0e2ec8bdd17da0e245f4478197be0ddc5eb474d980e0ddc60e473f841e0f0239dc6e117c51cce61183e71aae2e2413e8bd08dd7273c5fa46e5888611fa158c00d05611b66134814316d119c60038c3504ca2fa22fcc07f0b9a355a2d0c2d71a05159615b831e8aa718b46b2453b84aa30fa0d5c2590355149616d86290c0113a63138dc8899b14fc21dc62312d50e8628683a483c307841d043cf80620f3a21ac1cf0db10f961728dcc82af0bd40ab43d988b62a821ebc0c51b450f4e2b28b768757045c6454367864e05ec595435996660e2c5a243458dc609b209dc12f1a55007e08585ad12ce04ec00f41f5821616b455f878882770ca439f4137887210ec3c140fb81f62d6a09ac44707c103ce263835880fb035406880d9162d012618982c8805b111c22883e4804f11bc21540118c5a012400882dd026a009c23c817302062f4c0a2807d0ade014c079802d0d52054c2668d5081e70b742b78053075635ec00f407d85ba0f8c2bc832700fa054c10a86ea8093004409a802708f215c41f1832709d218b402440b581c2037c58a40498ae615c40b98dd7068a176c4de402d864e0f9c6bd85e2802300440858145026a009c23c802d0ae2158431685ad190a05cc6b6841301d607e44ce402d82162eac4c24011826a009c23c852501e615bc2b085590c5a05cc0818145005a10d4008812d025e31b43a6401182060b7c0a980111b3e04ec12a8b67137a01240fa80b5004635ea016c103028a0b7c0a383ad07560ebc1b1836707b20f4c592853b079a04dc01689bd03ea16746b8400d802e003405840f387ae149409a802708f2168429883e3064e2eac16f8103028a054c1f3807d0bf2178c2ce85ab01e60ec408680a513a61b9403f81f9158503ce1f180f30aa60dc22fcc2df064e14e429785f91b4a364455481f90b6313dc25045a18a4a15e22a9c3e3064e11bc4e9877f0772004c05a43d78a4a04d423c8531075e0b7c081815307ae15e229dccbb17460d62292c135004e11e429285318c5a05ca292c57107c60c9c5d582df0a490d160bf83448a4b14642ec85db15522a92266c40f081a16c40268354886b0b7c1d88d7307920f145a48bae87af0f1c52e4345857a0964292426b880e10a20cac45908ae21ba00fc2dd00a61e041388197003d04d61a281950ade15c423b80270b4204d42d68c850f020f5c67586a904d504d60138195068a168431682dd0ade014c2ac85610ae211dc4eb813504ae14ec67583e106a20ca4266853113b634e421a453b868a15c40ca82dd0ade014c2a9847702920c9c29d45a185ba15bc02985530ae211dc0a48c49075614ee1e98d7b0bc61e040cb8c50886b14ec432843510cd14ee21d843910ed13362d581970999080e25082031a4114c646a81bd89322ccc2988b44832b06540de80270b5a0d142b88c8507ae1aa43384345837a009c1a243d787ce36021a2c4770b5a0f9408583d4832b06f423b80270b5a145c1d7834502160f541f2856f04e605e44ce819503f10f56225840e86bf0b8424141bd8c46059c3f54195875a0eac2bc851f1af6154c6628195084d06c6127883a82eb0ee41f041359a4e06f41848135175100b616f81371995007e12c89da8023007c00880b4804f009c2b785610ab2154c01682dd06be0f540d88781032e05d412c8c3e87ab37941afc6230fd6009c016856f05ba15840b38103100633f2029c1790a7500b602980270ac211e43168de5005906c62d885a102e906562e085e280a7009c1ee83d70ac215c42b784790c5a014c0b98103075a065461281b0832b0b7c569815280a718b40294027804e065423c862d07aa18b41af80268dbf111c22883de8c07116c22c887287ab032c06285ad02e6042c6778d6d08260fcc63f435f832a11e4016c5ad02e6360416f835f160600b21e5c99d07950b4622d821388ba1f7a0cacde5004d044616f811082c30e4c600415d9a02078c0f38a86804f009c31182dd0c5a11e40ae817302062f4c415415d804e057423b8a350c0631320aec15d02c211dc01382dd146a180c2bc8167032a0f540be80b30431065623b8a350192030c0a48179032a084c55686df0dca0b42301c5db0ae61e040bc83d489331264604837b183d14ee0be821a8a630de459d4499870e0e4c5fc423388b2115c49541b185be35cc6b641078ff609443fb4053819a376c6f181f11bb21ccc39d40278c4618b40298d510762041c2b9853b0a62250c23c817302060b7c0a98097076205144018cdd093207c40fc8d830c062ecc11981b107be009c237813a8933040c16f8153021a2b0c5b382b5057a1b9424c845292870ec423b8167146a0f7c23c89428e9b07e43a6494387aa05e40fa8942820f15e461285110bb635b41398ce3020e37526a8c62310553356262854a984b) (q (ReplayFast.packedGroup 6 0x9e414cc38f072a2a7a13cca6315062bc45768aa304fe08ac2548d0d034d089e6268c85033d088e1c181a586fe2b4205cc0b906f20e0c55140b9957a0e3c54d4091828207bc0f48a67150e28840e180911582138c0a18ae914722812048c1ef03d2299c03481c3028202445338a8714420dcc05c83dd15f613740a18ae9140a1b4c20a841b05322bfa05cca67150e288413e82c105760a441628237005a0c9c2f785ed02f213bc14584a115aa2a9c2628b9d15f20ef4466409184560242034c1ef03d201a40e180b90d0a2a1c53381a5028228820d2c067023a09f46378ac1034a02461588afa80d302e4653868503d2070c15d82c109021aec6328141052201a426b86cd0122019c0b18c6f13a22a3c541828d07ba29ea048c5ed088e17ac2268a171396287c0488a290446286c215806b0ba631bc2768a24844717bc22882c7088e05e419384f318a20a2c26284c91432288c51381d11439024650f827f0a2a069c50d822b07ba2892034c1e9028202e46538a130122067452d8069199102460a081e91426294c16082bb0522070c05c84810d7a31d46a48447089a088c2798a7114c610b420d828101222442111c227064e17bc2f681790516128452b84c914de088c53882810b0216ec20d8a62844717b42f582230ba5089e19385ef0bda17ac0bc84cf09a60a2c2508a7114ae13242e98a6f0447105453183fd0879071e52f806b157102e635c868903d207bc0e18481150e299c0e38ac11a6607bc0f481c30d7212045338689038e2b0405c81ef15fe071c56081e914ce2a1c0e185ef0bda0acc15d81790456089c1118afb09da1b0456a8279197e2ba41458aa7074a0a9425084c509922be40e88afc854b17ac3b4877b06321812145c5ef0bda05e419284cb0941074625683fd077a0cd20e3c1ef03d217bc22882c7088e05e419381c7154e074457f8c51094613142648ae915f22bf41fe8335077a2b520e8c1ef03d2071c5538321064e299c54381c30bde17b415d82c102f216d4270827f0526074425084a3098a132457c8afd0b020a2c57d82a5056308a41ee89e2854b299c13f84e100e6070c0d3866b0ca616ec20a80910d910a2e115852109190746533827f058a0aec277823915f608ac04888ca838f0c9c5338a870bde0b1422885ed058e111c15d82c102f2132c1cf8c5109422bfc14984ef04fe08e457d822b1195067626a84d714b506062b78ab4829b298c36689e0823712a42538ab081eb12a432140e586ea0ef42578cc9000232aa06ec2bd0515021610781d9010901460e3818080071464001404380a2007e023814480071764001804300a2011c1b9895f01ba039400f8c2281cb0e141cb8c1c81bb2d1c5a1837d1679015e59481d1038e2c8a021c00306e603d42eb85d901ba010c022800b0dc217e42e6837300160f9c139841300ae046c0a68bc51742072c072414d86e60e2461d8b75176e1ccc132840311e9046e003867115b6075c425400b80ae002a072c413181e304c5b7826501a7100442740038bb2000c06980dd81ba2cdc5a383891685037606e83970722301a06ecc0f071a30c2069c5d90a22000c072837306aa034c5a38c2301ba15ec1ee80d516c503761e38c3101ba2d62069c3730a220d542ec800301ca046c1cb80d3078e1ad2069c51101ea175c2ec8c1d15ca122c2bd83e701a6078c1ee8b8715b62f3c1528b6100b619cc1148b208237176459e85d9023635ac35a411b8bb215ec1ee8b1d01b22d0a072c0e506fa0e145a140e5968e007e1c08c3080071764001801f00af015c60783751861015e1ad837d0e99007e00185d9192e002e5ff8c2307121d32001c3730006007c2888d0901ea175c2ec8c970c9e32545f78bcb16be30a45aa805700de2e0c13e800b1336053401b81c719d9002e07a827d02ee17645aa85110bae072c614800b033a053401b8cec80170fec13082dd021614ec5b9871f01ca002a00fc00306e614441aa8d090bb20f1c08d814d133636bc2bd8bef003d046e1b98003023614441aa83c701ea175c2ec82b10412325c3278c95179630a4613806f095a09945c1818304fa30f2158c3730a2234242eb8c9717de0ac43548cee823703d42ec811a829b293c526839d174d046e64b864f03962f2a001c3730a2203d42eb85d902360ce41be8ae515c630d424584b3000e05345e781cb000512ce0eb80038c9e32540378b8715b6106400143398a220d541e380f50bae176461d8c39095a0ce45db8265041e193c64a8bd100de071c5c481830d66047219ccaf315ea05346d78bd104c232545f784e3039601bc5b18b890452327a08dc5d906e6046c5ac8bef01a22d8a08dc37d0282139c2ec8b870832046c13b8cb915b5046e2ec85d70a22122c5c38c3515c62b9407a800303ae001c0a681cb179d000e0348ae315ca0a9433a86730cce1a1419c811d02362f3c0018b0b096a001a245c261033a19c207ac48b01ea17645f684b3165a0e5c5f444b3952a2a5c1ce8be306fa2fa2245c5d909162cb4259814116f512ce2ec8a9701ea2a542458b2d073a2f8c2888bed0bae2fd41d184b3064a139c368869900e21a4a34cc69909c6136c5de8bf302f632e45088bb08da307b4349cbbd09c61a62245c5d9091512ce1fd84011a1201445b440f58bb203d4596848b81c22fa207ac5d917d203d406f8b5282a3) (ReplayFast.packedGroup 6 0x3c4310821506b6017403484b30796100c4328727074a03d403485ef0bda05e434e84c5078e26ea259c069077e21bc2018b0707d215b457e4387998a1b7a071caf90bae038a02fc069089a0e1c661840b00bd0f2e0348b070d3a2712199c3bd10c61c941e3431990ca0ff4568405f80be0e1c0348cc315be0d6c02e8ad107fa219428b83a4807300e418c43318ae62b9202fc069070e330c1ad83cb077a017c07a856d0dbd03d625f805d00d217bc2f68179160e03d425084eb09ca29ac6278b0481eb1c9c1fe8aea80bf0efc1de806900ba12b443283310666050c25989bb12c2017c4e680f4896701a434e8af90cfa261a256c35b07490fa61ad86de879701a410a872500ba218c1ad85ef0bda05e41d284bf078f143425043c380d20ef41df83bb940e1a744cc4387940627dc1ad805d00d20acc2f482c102f218841c384c9097e057c50483a501210e1e1ad85ef0bda111c22683870852282c20b872910ce0e861d084a0870f0eec20c838713da138c20389f2877718841ad85ef0bda111c22683bb0856101c4f983c302a2281432a86bf13710f0e2f785ed09ce128439385d707fa28221ddc72910ce128427383a4870f17b42f58415083227b420389f300d63324360865504ee1afc2e989b909ce28121b8c51714c90cb620b8c610c6d0a660a18a0482cb31ec2a740f7994e17bc2f68723094213d43198a56812321ac4328595109901761b980f70122101402e816507020dec54f416592f60dd44b9405d81ee0dcc048840500ba25dc1e38a9a81230dcc0488b4904290246048816500d2013c0858dae842b01a410a869d08a20f2210ac06908a208541e5409181ee017403482990cb6024214cc44d1309085616282b30e7905960b280f700ba260c56083850531059607b805d196a25ec1c38ab881ef0174034804501ee36bc32d816501722b020b2c06901ee196c0228daf00ba059405c8aa682cb0de419640f7842a01b4223801d00ba17bc22885ed02f203dc0b28ac1097e0eec2504165842a01bc02e8a1b00e2296c03689d900d2114422382bb05820dc40b281d304fa0a443fc80bf107a15841f440f7842a098415d806d00de01c403482c5058203dc1c183710522298c0e98a1f023a09f43358c81046e0a8c124883c86e3017411340f7842a01b4223806f00e20174034845106e203dc1ddc4e507d103de15d82c5046e278c53382291442299c15d82c101ee2a1a1b8c215003a17bc2f681790516128425f8aa7065b0ddc574421586e601a46ef41eb83d6085455e837515a108561c48377157107ae54d8a9f06fa2a8a02ec37300ba07ac0c9c0691bc1017602e80e5067101760c98399073608540f381791546132c2468a5f0516133c27e805d0d721a141ad83c2842b064c1b98a9f00d2196c5a485ad06e107ae0728409130503564c5896d058a0aec11c81cf01a9064e0c9832d04f1064e072818995aa0e2457440e582f212fc1ce40d5845620f2034c069031207ac06a80e509ee0a2c0c9821513060e44574421587260e3c4bf419392e62a9c1cd8aa281cb0354072818903d601a44bb8ac107362af206ac0e501aa0eec55c40d5895a0eec10a818902f21234262818d03260352158c05b0561035622880db01aa0f244d98cdb13b912b61dd80e5031205e4265848f957212362f785ed064e16c21ddc0e1042b03940c481eb00d217bc2f68179130625dc19384f70516128426284c9130e070c4c684810d7631944b9897f03a225ea072c18903d601a40e1848d13061354247897f09021ae465380e512e60a2c27a898f082e32a2072c069091a25ec0c481eb00d212344c184a9091e13540e189970db61aec35c896118ca329c0728215098a261a10ac4d50bde17a407380e50002261c37782150775123e0c481eb00d212344c1838312fd12360c481eb091a0ce21ddc3bb0a9512361c384d500be070c51d448b8bda17ac27a828f0ba510264bd839512fd0f0e3668c6f15ba2ae41ee89dc86e3129c56f433981c22b520c4c06903f2142c0bc84bf073a0ce41b885ef0bda0a2c25083c3153600cc0c483c7871a2ae20c4c1c303121764566418994b62b2c6a0866d1a0a06221e1c447057617ac160844d078600cc1bd83c70526102428e877b0ec616e42148776881329c42718681162608ac2b88b0e878f0f0c1bd844d0bb2175c28e840b0eea2bd41fe8b1087870f0c55985d915690f0e52b81c31a8219b432a864d15450ce619c837100d205e44c184bf0a1e0a2c4b9839d0786263c2ec8992878725dc4b681c304fe1b044bb837512f50e762f785ed064e36ea1b8c37114ee0a2c19c850b150d0dc603481f900d225bc1b88a7b06f6294c0e1839d189e2a3a1cec571152d0dc62f785ed02f20c9c19c8a87097e36ea19cc0691b250c661e18caa85630e4c68a42a5894a13f214ccae9070e25fa141cab506f6264a111c27f0506285a0f4c5b9152629c413e8a28812302444bf8abd06f62a8a048c09112e60e1454d409186ee0e444bb406980d202440f4822309e60a2c13cc29915460e2c568422384462af41ca8ab8844f2a0c1c18a7a83d30504048806903d207bc0e18227033a0dcc05c8223157a2d2453d8a5b14362b2c20d86d313f610242f1422783d20504048806906e607bc02281c3088e1134039842d0d920dc4267848f04f210c4113835484f3))))) (q (q (q (ReplayFast.packedGroup 6 0x25b4149898f04fe0352032c35b0bde001419285ed09960e1c002828b00ca03841ad80f51305019602e806501c225b44c581cf189d01960708005051613b402e896d131e01ac345896e80bf0a2c07280f4807b149c002828b007a03942778578807b001414580f5000a132c19285ed02f2276c2bc4005807a0384002403d807a017c07286df0ae22b3202fc03d00be25dc002803d15362b040738ac5077a011410a805d00d20b04226817901a226bc0328a5b039e10d439289d900da0272032c6df00d20192068c4a9067a03440698ac70d422762073c03d153612a4002805d00d21a744d786ab18ca1aec06889d901a61a8456384d109f5034e52d819d0235017e002806902f2017c06980e7130e25cc34e84c5026a258424684d1023625b2073c327000a085403482c1089a05e4022807301ce03c409a8b0501f226fc04e89e7086a03dc53540f981ce03c409a8b05095200143558c650d76017427d84d701f229aa09ac327000a01a42f785ed02f21a74262848d0942133c27789c314da046e0e786da81e30c9c2f785ed02f22aac55784c509de1282073c00500d2039c555869d01be26aa073c4d1000a017403484a909f61aec63286ab01e20a9c07383cb19860eea078c06908a2111c22684b281cf01742688005095213ec35d8c6513420ff419a81430785034e02f800500d22be434e80df1375017e193800500ba17bc2f6817900be039c0698aa715f613bc25084c915fa2ba40e8868f0c9605040a18a21140a2a1c1338cce81a703c455781790bda17bc19384ef09421324558805d00d21134551840b0236295c53b81d30cee286409f8a7705660b044fc815f04ce034a08dc00500d21a8406c89d481e303c4293857901f301a407bc561092503c600283bd094a149c193821500ba01a42f785ed089a05e42bc84ef094213240788a6f14c6102c0e883fd01ee1a3443784870d8615fc316852d049624aa078c1cf01e103de0e88c650d762e5a078c4d7094a13fc35d86b918ca1a141ee814d03a203644f440e7800a085402e806912e60ef40ae83af10c5027604b8cd9005203e40a080ee80bf149c1774039828627ea002c03d00ba01a42f782c508a217b41638447057617ac0bc8ab9153e0c9c0728ad50072001456c84c51a7a123462884cf09de297c11c8ae115ba073c1158d0b1092210435c83690d0a210c2dc81a6800b00f455c80e50a4e15e401c81790bda17bc01e8ab9064e13bc250819701ca2b5453f81e500be2b7c54f805d00d2120435d86bf18ca34144d089ff000a135c2698a5f15c2101c50e82b1028625ea002cadf153e319456a84a9064217a42268ad1081632c41fe8005066a21e442785290b25017e01e8ab901ca2b541938a9f00d217bc2f681790992330c24684a113fe133c52f8a7f03a601845684039953e00f455c80e515aa12a410a805d00d20acc1608179013a26cc0738ad90072319435d805f15be13246618199091a347c52f81d512f5017e2c8805e81cf17bc2f48cd4813b00f455c80e515aa01a4025819b09921a7456c821500bf039c56f8a9f0bd21134568840b07fa21bc41b852b10f100f602f809d15aa00f4073c1e514fd02761ad86df00be15c4572405f807a01a41f4805f0ae203644f586a114e6072c54b405f80be01a404e83bd077e039c57c869d1375039e1f4805f013a0efc073409d87d200f41ad8069013a03644f186a114ce07344c183a51bb902761f4809d01cf0d6c228844707c200f41ad80690d42039c02580f703ce03c44b640f7839e00f2078c06d0d95039e0e789a2813b03c402f821500ba027416282b3043a0d6c0738af904220e9445440f180be0fa402e856f1602039e26a84a90a090196228844702ed017e1f4805f00d21a8452b803d039629da02fc35b08a204d201ec21500ba01a401e80f113f2330c02f8aa709aa046c07b89ab09fe1ae465380651a222752032c06501cd03de04e805f00d200f407889f9009e017407b82090422353455540f7858a0acc55a84ad07d220cc2b7821c81e300f40788aab03020fa2078c0f1007a085402e80690bde17b42f485eb02f2149c02f8aa709aa129427f86b9035a1c8c43588630a5620cc2bc831901ee3314559815114ad0c6602e80690bd2113426481970822024455841ad80be12b20bbc6a107c105466538685064605dc32881510b6e16e431788810a5221d202fc03d00bd03d627286de80bf0d6c55a85710dbd00f610a805d00d217bc2f6817901ea00f425f8333007a12fc02f80f100ba01a40bc81ad0c4217b42f485b30bae09845688ae107fe0cb20d6c0f10bde17b4226841115be0c642018727078d00f607a805f007a03c410a805d00d211340d684c908220cc426a8337156e2b7a19bcb9f18be0cda198cad515fa0ef4201886e835b03d4257805f007a01740d684d509fe1b5c35d83ff18ca2e7c56841ad81ea12bc02f803d042a0d6c02e80690bda05e456a83bd10c61c9465583a90d1a0114361819b041206b44ed8afa81eb017c02e80f515b20cc456a84d50dae0ffc56840f580be03c41ad805d00d217bc2f681790c4203d426484e10a160ffc43287270741142e2f785ed15d2141c28b8723094113860348451088e113426a80610daa12ce575869d083d03d602f80f10c420d6c02e806901ea13e41d2886507fe100c57740f580be) (ReplayFast.packedGroup 6 0x9943ad405980a2264c0378b0100b205ec0368acd091a00145278a970062077413b8ced1622131c55a839309822c3403f812f1456016c034406f80b205ec0368acd091a2a5c0028a4f00a2264c0ee8031097612f45888ab5096a199434889a515e901b6005805902f6014454b8005149e17bc16285ed05660b040368b0109d6128425d84bd0972146c5888283161a086c132820f111d01b60028a4f00a207844c9405984ee2a5c0028a4f00a2264c0ee82bb058229cc149829107ce2b34328866d1a0a0f3c57a4051952e001452782c5088e0aec160844d03ae0144036807100e601bc4f5823714e62b345158291045209f402c8b1308661074467405180a229cc0bd80a1091a14442f384c10afd0286005817b15ea00145278a9703ae0acc15d831f0bde0b142f68447089a2b3405080e7030a10a427a8407051e12840f685e70982131c5808b0d04362ad410789c911320a6c450418595ea2b3405080e7000a293c54b81d709162c4c20b8c9b10cd039e5668af5152e001452782b3088e0b042268a2b085610640a18a0d04da098c48040a1801605ec2f785ed07060ddc5808ab509d612f4250405195ea00145278a97028228ac0738acd01420142073c00b1456019c54b827d05760b040d082910bde17b407384f3030a000c2888761094106160d08af5000a293c54b81d70bde2c040f985e7045a1c743378ab481cf28ac0d08af5000a293c54b81d7088e1134589842d08361a540f983aa81430df45724059800a20f44658003193100760058059013d002e1b8800b003a039c0c287050142115c3ba4185803a1174073418185ae36a20b2c6a303ae076c0e28bba82c718b428b85e482bf001451e8a3307fa29220a6c2c5029905765c681cd163d05461078b50829b001410d413785c234fa09ac005058a0acc10d411d8b4e189c6b740a1820a028208dc5411a8903e629f8d4481ef0b942a084d881e30b9468940e780160dc43bc40e5820a2982050c32506561032042c2e702a5020e16a8d36807b062c139402385aa0c1418f401d864e0ca423583e101ce0074011816b1b3500562d985e68017002c04180f706fa00f405083250ae2301426d808301ee0df401e80a1064a0c9c1b980850f02039400e80150126193c0e1814102862f045bf8b6d01e21b4a07bc325007a0c9c1b980850016020c0508bd501ca007400a857117fa024c32781c30282050c5df8b7d16d603c4442403d810602141b9801d002a0ddc1c4803d012503c60418415064a0cac20680f080170c9c192800a81430c9c19280a117f60e545fb40a187060df46014083810a0c9c192814d0386020c07c81ed02362f0c00580f90ae215cc07b80a11815046e0418375023630b419280f9064e04d208dc083010a053419280f903da0dd45e6813703de046c0e1873f0cbe1a1408e8141170904de5ec837517c9028629084db0141020e193832517f202140a68083179207b409b4083864e2f840a8814d010a0c9c5d281a1064a2fe40e181f30106093c61183c10ae2050432f8c2117021a1426e8162810705040a18b8116e209f4041826319060a8a0a8c327064a2fe40a6808503de307c26b84a917c2070c0a08b811a1a2e520a6c08506e6007400a8092826f307c1c58c14826b15cc005411b864e0c9434f800681f303e46008379185503e61bf8375181103de6178375181903d624c838507360e445fd40d586ee0e0c59a4085810a0352078c1370f0e10dc3c240d5864e0c9406a8b3316760dd459f40d5864e0c9406a8327064a30041bd8c1481cf11ac51a40e5864e0ca4192832b001611f40f586c508a90286035822b014100f60428327064a002c5fb838f182e07bc0f68bdf000e2f1c01f84b701ca306c11584dd0ae63064290803d02ca197a072c327064a2fdc1c78c170ae2002a042c085064e0c940718b2f06fa2cc2071c38906ee2ce206ac38d07022fe2042c3910109027616a8ccc810b0c9c1928397070a2fda034c4b10109017e0f8872080bb00fc0e0403d841e075c0c2400582f217b42f7806900ba0014192899d0996196c1458261007a2b4453f809d07f632ec02f8ad501aa331462640d5864a17bc22882c7088e297c06a843118a225ec33d8ae081ab297c0f28ab9038e14542428ae109da2b7204ec03d15a20014145805d013a2b5407284e709d6035204ec03d15a20014145805d013a2b7427784f109da035655c81c70c6e2b8204ec069013a13e4002865b133a15342d68c4d1975027601e8a7f000a0a2c267805d15be02740f28b78813b00f402e8005051601a432d826115a22b7c253809d15ba1aec66885970b022b8427984f515721a9c52f409d89de13c42768ab9038e0274570405f80be0012069c5c9085101961468a16807b0014145803d09e613b436f403d80ca00f427c800500d2321432d4065800a132c03284310dbe001426583250bda05e44ed40d1839e0794529409d8b0234c46698596807b0194002803d07462ba404e8ac10516132c192805d0bde17b454380d1070e299a01ec065013a00f400280690cb6267402e84051692034c2a18ac481a7042c1fd826105660b04138854301c6281c1968aea81a3072c28a8c4f15fe13b457d409d800a0e7c0c9406580ca001414584cb064a01a42f78451058e111c15d82c102f203844bb896f01ca123462884ef1306)) (q (ReplayFast.packedGroup 6 0x4fc4b94033806629ec0ed84d509561124674806112de1ae44fb813f194e0192019c4ab03be339c019803908922b2402c803f095617b42f48c650cce01741e0818707f609842d984c1041e2b1201cc4ab0bda111c2f4844d12ee26344e48ce904c21aec632866700ba26a41e083fb0b6613042ea89870852263c2958417128d00ce0ef80330071016635d86b70baa2b2a01cc231007100ce0ef823119ce12ac2f685e9139233a413086bb18ca01741fd8143141217542d984c100b100b60028451088e113451986dd09aa001451781e5089201844b4814313dd001e02d805f02f60104002848d00fe128c20a802d1466318c4f78005145e0794519817b091a120435d8c65000e00cc0a18968800f001451984a30382057c2608a45173e001a016c05b00820024034806b14ee01b4547802d136a269a036ca77000a0b1422882b30ade29fc545821b0792083c1de88a8805b076c547802d09a23222034c00b00be01fc27b805b02f6010427c80050bde17a40ef806903f6355c43585cd0bc6369c22f886480d301040ef805b00be05ec246806d00d208c403f800900de050c504406f8baa01ba02cca071416134c02c406f889a111c3524069800a0b141598ab1098201c4107821b0b56223c131806880db001415982c1089a16441328ce704de102c47f840100d3050c4fc405b808209e4020805f00d2164400282c1056609bc0bd85e900da28f4033806f091a130c575805b041e17cc44b406f834a2af2036c383072a2ae41ca80690b2213e403f806d15ba178c2e68561084d01b62a6817b091a130c13a406982f601a4541822715220e3c24684c714ed01a60bd806907060e541c7806d00de2b7c2478071898e1304555406d872a0e0c0bd806d001617bc2f680b915922b1c2638cc480df01a41c1800509a201bc05c8ac9146e1b8c0ef89fb054a31e4309406f80d20e540bd806d891a2b7c263827880d32bbc13c800b000a28f40ef84ab02f617bc2f684c70dc6128450184cf0d8e184a02fc04100be01bc034406b92de038453f40698082034427c800500be07dc2f4886b001218ac22d886880bf05040358005008213e40f980d100120acc15d85e90bd60b04148805f10ae21ac436806910ba16d42ea8d3b059e09bc37b884d0c7a0bb202fc00900d618ac15d82c10522001402084f903e6034400482b30bd209e4036805b09ae01c42ea826f00e613f435c8685012e028402f885308b62142050c005145e09f45074097905e215412181a680e309e427c80050566111c160844d085a178c371826d00e2088c425885b10b210e451e8a8304c6280a038caf1072a2b82035c62d001101a62f5886d05760b041488857088e113421681e910cd017e033839500bd019e541826515dd0146564826514f50106038804100a1017e53f826515bd01462f6800900a2176c00285ef058a0acc035805f097a12e410d844d081600142f4809700d2019c0508a3d149228cc1c8809080cf113420585e91522019c04840a18142083c5758aab160e0e4467d40a1906620b41328ab107222bba034c097000a25bc4b480691402263204bc005014225bc0eb896880bf17b42f7806b000a0b1415982bb0ae2037c0bd8da10ae618b410d805f012e02844b4405f907e017a06fc00b0bda17bc28384a0814300140ec81e3145d01ae00581f10acd019e5418a77072225ba028c00505660b042ed826e808301c40048447089a05040a180510082193c2ec842d0dc2019c2ed80d880cf1134223842d000a0b04159826d00ce037c0358a3d157a287c53180a115e1037e0028a2f142e294c5498a7b0143025c33c406b85760b0414880050142283c50d8a131452025c0358c9c814300140508a7114962b2c04b84e314710286140841b11ed019e00289f713e627bc4f68a0b03ae019c64e4051800a0b04159826d00120b14228844d043215cc02883cd01421a6c20680df097603644478893065e2a8c558840113f1036600280d881bf113420685e9000a0b04159826d0bda16cc06f80d981b228bc524826713dd037e4478735073a07aa06cccb304ca09a44fb40a1889a111c2288c73058a0acc002821900a20f3434d87a7081a1184456409783ae0714529408f800a292c1318a0a80e30014050808f0cfe07cc03880e700160b042268141011603bc01480971376037c56a4097812e278c06c8ad481cf050c050408f814200145208a8703ae023c07381851099039e07380a0811f02840028a41150e039c047818584c60a62073c00505660b04652408f800a290454381d7011e0624553408f800a290402d882d041e083404740a18672260a047c9bb0c722be2039c0050956129c524406f88120e641cd8ad080db297c1ca8a6280d300144b4820f130d0146002806900a22912034c20f041a26fa02dc005058a0acc10c863902990166257803f041e3632028c211133d00260028a4f152e01444c981dd00b22c04255806900da2b341f38af514560e6c02d800914e607ec2fc406d800a078452740698bca016603485e1001601a4589805113262a5c57a8005149e077401885ef0bda12ec02c84a1073a13ac566808f14e501660348b1300a2264c54b8af500b20014527817b14e609fc33d876104c60e4450686e3156901a60058a97000a293c2f785ed05660b0427385110bae000c2508b1104de) (q (ReplayFast.packedGroup 6 0x36c01080b1060e00940a6872d0e3a27c400d4025829a1cba010c0db004200940b38714804b08840bd817d05e60c6c34186ed0c12153411c830d024a118c386402181b6149c1108317004a008437886e700361cb409280e2804b1cbc38a830d01c500860bd817d0c12153411c830d02bd006e009801b004a05fc0bc80210bee164422d846304de04cc3be415d84a61bca0a8c2e51ab9042604f82e50a82014a04fc14d013e2c9c128824d0e71036e18780b182f605f4544409f82fe05e404f82ab016209b4084809f0602036c38c82450e2d04260a181f0816302c422d813302a102c604f8303016205c40b6870f08ba1be2058c09f06020c140588749048a1d5a058c185013e0bfc0b681090162091439b4109848a1cd2058c2530212027c17f82eb02ba07f427480b0830b027c180875509d205b43a984610dfd05763b387470cc21d720a8c46702da1c1a084c65905f502c63a084610df9027e04f82b3197d027e0be817f01620b6c04f40b182ba02c408485190a2e0542084c17b02f20422058c0b1030d0546009801b012502c618e82d9030a02c40bc821102a102c60098021016105760c2818703e2057406d871682bb07c416c80130042062410880b102f605e4107815d03962d320c4c2d90939061e0be817f013f027c16441858056316416c814d01b6127204fc013003600840a380b1013d060e16b801302fa05e4010823500a5059631584de826705c409881330ee209440a6872c826705940998177829a1c82099c16502f605f4123874b0c5611b40998307151105960b78251029a119c37d415f829a1c22099c77302d61c2c315815f0ebe094c0b28721026611fc23486f30ed90596315849b093e14642f285d308d211fa0afc1710eb2094438d814d8a3219fa099c29d05421d7a098c62509bd04be0978c8c824b1c4c186875481eb11c46df40e382f605f433f856d0471036e126817b02fa094412387390e620c0454440b585360a1a03ec07d016a2c6c06d8b4a81ab03d40de80e301aa2cba030c23d1b420182084c1f302ca1c5a073c50302b1038621c83ed08f5037e2a48c6a81b30d8c013408d83fe028c0628d4e811302340448006806b07fc01a8c5c81a318ac28c857c81830b042f482b3000a09b42d9400b801606aa05cc00b040502860058da6812f002c098409180160492047c00b195d01ce0058dc280e3002c185406f801635e2036c00b1ae101ae005877e80d3002c4ed40678016085a032c00b1559018600580c080bf002c542405d801617ea02dc00b1a790166005855480a3002c4fa40418016277a01fc00b026500ee00581088073002c1a14037801635da019c00b1afd00c60058c68805b002c10040298016167a004c00b0941001e0058028800300040e1800700be010427c80090bc617e40e18451088e05dc36f4009801605ec2f784510bda111c263848d198a0f7a000c00700be05ec000848d098e010427c85e30082001c02f817b00021234263800505820acc137807f0012016c22385e90bd616d41f3802d120624142e684271312204c68780bd08c6346c47e402d87ce01fc0bd848d098e00b424086bf1a0a00c45138265142d00c606c8031006609940a1898c806703640a1896e806300c46b3402d81b2001416082b304de105427c85e9149200b421e866918ed00b61fd8d07012100060058009000e016c02f817b008213e400285ef08a217b4223844d00021b7426a802d0066098401b84f5094219bc25180d919d21ae4653828d092e283c09f8968806f11342288005088e1b7401685ed0bd2178c26385b307f62e6c21e403380be0024000844d08a2001422386dd005a0104003805b09f20acc16080330b6a10a448083450bc500ce005805f001200042268451000a111c36e802d0082016c0bd85ef0bda292c27a84a1094606fa016c005082a105c20c8a4b0916283a000c00b0082017c003805b02f600142f785ed0566111c2f582c1089a12ac00084c70dc6128413684cf09ea140421486bb0cce00b442689051202061c0d9803b11e616e4505402d80160104255805f00b617b42f7817b000e000426384a10dc613d4004802d0066105c0df403394f6098c4fd402d811e2a4a000c00b0082017c003817b09f217bc2f680010986128427a85e280030104255805f0012016c27c802d15162b1458384d519d2099435d86b90cce329c2f18187051a00045118361082a122a016c0410956002402d802d00a2036426a8ce90d721afc6538d05051a00cc09e8a16806709941e78a27027e2632016c00505820acc137805b041e05344474009800e016c020800508a2111c2268a3d150612ac0ef802d157a33a435d86670c26280c3718aef00ce12d40c18037083e18e4004402d8082001451e8a83000e016c02f817b09f20acc2f485eb0582123403f84c3098e2bac1378aef00ce241448185f50bc617342da83e7084e23cc50f89890ab60bdc13d8813111e082c303400780b6017c0bd8041000a001c51e8a831546077c019848d1722001451e803f1506077c25586670782061c01680668067001451e8a8303be12ac2f685e9157a2724674826100ce1aec632866700ba0f041fd85b3005b1304004c20f15d5001e02d80410012001c01684ab006629dc54d81df09aa33a435d86b90d7e199c6538d050c260a341e789f91432) (ReplayFast.packedGroup 6 0xb2c176401b85c6077c082810f02a6028c0e883ef0036009a0e8c12d03a1077e4a6811b1055073e05181ce83bb02340e78c5682770d8c09d41d788ae075a0edc25b0069076622d845912ad075e22c894e83ab0fbc4b241d18246001a0e5c02d059106b60d681c101ee01842a082db18660f942cc831f056e365c28c80691821070e0b48060835b0704314806082a305b4030c1c1026206b403081728267188c172854101ee0f942cc813280c3018449c824911d225d40a841ad80c224e40e0811b02a3093c45d406d8762161403640df8a0e15d2030c0df02e601840e587110359037e0e080f9039501860e081cb01be0544030817282a3037c22e81c280c3314c0a884c905ca14fc62b804b03fe0524030830d171600d44bc858700b202e400441cb83a2072c22c824f115d072e0e881d5039609240e1846511bd075608d81c083a7188c3a741d183a211743ea41d1838203e422c892c839f02a400340ff87e603fa0e6c45d08b21f8a0e0c1cd02e207040e6895b02da073a0e6c1c11276092412888eb10f603440e0893b12b60924475824f117a07340e7c45d0fdd0736010845912a5072e4ba8172839315a42af830f0a32186c518860f0b7a016a0e2c4f50ba506b60d681c8838305940e041c38faa09243df41c18386116c0e041c382da070c0b981cb038a093c22d88ba8397072c22d802108c625420e5c1c50492116c47441c78a32186c2e186450aba16f402d85768387059c0e389750386093c3d584650e2222ba0e1c7d508ca070a0e4c8890492228a0e3c1c50492119c3df41c588b624e20d5c30700ee057c0d583671a5d070e388892c8383119c3f640d18ac203420dfc5190bbd06f62f68c8680c30c340a4854305ba07fc29e8b6514d204d4056805915ce01820d8c5891ba20fe20d2c61b034906b612788d683571bb430385b50cae366408b8297036a21fc12d80aa829b016c0a641a98a8211dc2f4814918a636e41d883c90b0a131c64880ad00d202cc68483650675069e02c823c834b19142ae85bd0b86016c05985110ae9067616d8cf881ff03fc3b740838b5a020a0cdc25d13f9066669c89630b4e00dc2e485e0832f17242df8008832b151c241419386c60ec467040ab814a02ac003418b86da009a0c4cdc5074a0d0403441878c4600e42e48d18830b0d5c1d885ed00022954019833f0a11060e6a983f300c905fe2cc805882fb106c303417986c6009c5468c5507ea0fdc2b88dcf00d20d240324159831a144c0fd414d83fe0ab412d821b18ae012c003413f860e06bc11c82bd132904ce0ff80590eca365a00dc06b028e0d8c1b680010c620edc1dc801a81bb0c1c6af40d3867e04146b080d30dd20fcc1f88033014a02241d3407980f21a52018c2b50481006e00d803081b7006c06e408980360222005c01b001502ce00d80b28143006c05040978036025a048c01b0121023e00d808e80e7006c0394071803601c2036c01b00d901a600d806880cf006c03340658036019202ec01b00b9016e00d805a80b3006c02c405180360142020c01b008100fe00d803e8077006c01d4039803600e201bc01b006d00ce00d80328053006c014400980360022003c01b000d034e52a844b0edd015e02b8bbd1732072459640c58aba1d1203bc6ed0cae0564696860680bf06342ad4031814205fa015cce5069e0afa009c02b0ac201ac237801300620fbc11d805f1aae05f468e405f8b9a0c1c367823d01b60abc16182c500bd01ae1f7846f06d6034a018c0cb018a004c0b2802b0f1e158423781330b9a01ac03b803102e618b44b8413381960314009816500561e3c2b083ef08de1b3c2148dab02fa06a403b8031030601dc22982bd055e017e103864700be028428885e280ef0aec162845280630fbc237814702fe00c43188423081a0edc21480d30cdd01ae1f78d5701a601da009c78f0ac2368415c82bb06020d5c03581790f1204cc009406b87de11bc1b18cf30a2e0eb468e857d027e17546234013892a004c1aa89c102e500ae28c851f0a3200ac2b085bf0cfe05341f78d7d00d5060e1808172829b14642b0857d0196031428c867f005617540a6817f8062311a0a6c62b0c5a18fa015c3ef08de05342f783d3076e149c0158454829b05341f7846f08520dac28c80a10bc505f66ab826a82f715f4291857e82ef1464022c1f9008a07ca03fc35700fd057e2e0825d052905561f88d52824b144465640038bc2000c2f3410985ce120a071c5cd1b55037630d8b8f0b8e15442ab80a10bc101be183806e818317b406040db856a037205cc537076501be6d0806e80d711bc03540b380d202e204fc3ef01b1009604f802480c7185c031402588b2065422e8797004a02c62d28c36813f009422e8457013e03e43cc40af85ce1864300409f82aa009423c84e902e6014e2d282e7020a18ec4f284130c720212012c45b08ae21e4301845d0f3a05b4082886114c206c2010c1ff147d006e04f8021003600941248251029a1c6201ac5e919fd009600d874b048e05da00dc09f003600940848771006a014c17184670e0500d608487710a86118c3b54025813e00860b681828037027c00d817b02f200842a18561006900860bc817d0166086415580b0803709440bd817900360b3c16581510e5a2d3c3ae401b82fa05e41718219015e014c293825102a2)))) (q (q (ReplayFast.packedGroup 6 0x1ea005c9ad1886043a002c02304c2002c0028137153a03ec08e814705be040c0a985ad12ce0f5411d8696804709840058023026e019422d816d0199019609b82610016008c032845b08ba1fac0488de7021616b44f282d10006020c12182008107187404180ed0fe903361228249114d004649d8119121d002e06685ad0f1207d40898191002204440058aba81db2e4c3e640e788b6206a066c01101ce311412780cc81cf03046228010819b05b41ed40c188b6115c45c40b783de260444f409d849e1f62008c09d0021024622d845d0f5d00460088c8e80f70944127879480ab0464073401182ce2b3c38880b7002226243c583d7028202444be818f00aa16b40fd851d06a100463c58011040601ea008c989028200443c5878f019a07d42d5859d0182016407683b70012141c2f284f307c506b61d88a54833307142f240ed829203b204dc5eb08ea354a032c09b00ca07040b685250399026e0328005013606640b68de6821b01a405240d7876211bc174869706d600ce01983c48137006c0b6862d1772075469c846f0312026c03480cf1b0a0ba4684836b00660f42052c57b0afa141c019406580c2019401e82490332211a032c061014a035c0cd806481af11bc69c824100d6006c06b40a5828e0b7c23781890762000422a81e3020602940a984210219035e01980d6823f116c404410d8156200c67540fb88b611743c940a581f60b7c086810302a6029405581d103bd047622d809588ae2092032c45d08ae08dc0fe403d804600f422e87b3023608e201ec023007a11743d9403d804600f4011823c807b05b44624023800a00f416a8023012a18b400d816d00ca095a04ac45b035a117404a409b9a72026c651409582da1f0c316811d0b4e06640df87c5023e154c3df87b505fa02543dc41ad835a204212cc4591019008e01e861d0045047e3e184e90f7900f622d800508f2047c12c81730b5a042c01e89251062236a12cc005191e047c49281f8823f001423c8173188a047c46d425788ba095622b87bc845330cc1144235828e06120fcc45b08ae239a002c005046a05a40b3845d0f8d01160f980450c91001611a845d02d2001409bc623026d00160b387d90f6e001423187d0800b00140fc424b8292061203cc3b10476295422082e900f215e2120c357041e08ee2ac83b102aa01a4019834b079108de12787a8846b08ec11a82491866117411b423b849208ea11ec24f110508ee0b3845d049e1e7a11ac249046908e622d88c8846f059c3d9423582ce08c622d845d0f85047e127888c80cb16b46e5853b0bc2179c12c85070ba5001623b814902161e2408f85ad18b6103c0aa8bad000a01940c186a906de02ca116c1190b720a220abc119050a055a115c22b041308b41048220845b0e241ca8397166908ae1ac8b3e8213151c2d7810881bf150406f4095823216e404a40fd84b603f4692406382323284516405d8c2e122403185a512d60ab415586110a6a0174004860f09ca1772025c2e71a8e012a06fc62301bd08a631181be843b141c02d821c80e3171c0384219843228b2113c5b90169088e05e8cde8443300c61583911681076e0ff830703b5025621b8094843f0b5c65b406f8ac201ba0dfc2e10b4e258c12a85390a5e363c02081be8433197437a860a8393186c2af81c9171e198a101c2bd055e09c20f0c24f113506b63138136814301ac050401d800a007204dcbb900d100fe1b1803e805b00b404d419f888611020ccc623033105562f68154826730cc099419b803606b20cbc5c10335039e17880e6810b117422c87ba809f17340cb404b833e013c0258084807f145c01f8c48803b07fc00e41cb84be352a0bac46f084e05d401341b98b16072a0bac4271bd105362f78d9c81e704b40c5401d836a03cc00e82c881e709740db814c80af17a4318403b828a062c01d401b82ea0b5c10c8da9043205d416b8bb5043e14640dc85070a22145c18f82b7056a006c0b4846f040602cc2df83f503c210b46cb81410a8603cc03e8b5700ae0faa10fc21902ea17942f3858300e617242d084c9016508766d9821c808f011c2f340f394f2033c6914047874a0eb402380f2843318b40ba4211889e084210bc4270d0e10ba00ac5830029085666e807580ea077a02bc0571b62095a108c44d0b1a0b22107c45119ea000204dc007039e026a106c45b08b2238a0cbc1970b162d72105c5190c2908261cd838f166102e62a180b90aee141c0044203977234e410182078b9202ca101c5e10bca16ac28380b2807f190401f420188b611743ec41fd88ba07e622b87d2815b0d3405683d083e302cc02d85130af105e62a0843a82eb05e403583ef02ea006c6478cf1032716fc09280b282f305d4078817881bf0f9407b8599016601a406f41758036323c0ba8149032600041ab86230036379a0c9c3630a2e00fc1a383a4831311bc1b185170312064a0bcc01b0fd505d600d86230fd500fe1b1846f02f200fc0618174814f195c3768d950e563562014c3b7077200a401d840e80cb019405341e38296361a0cac2e50b460652053c1e3014e001a080c2e3000e073c080815283df0bcc3568a470d6107b64e08d29160507ae044814483c7078c00341e980ca0fdc211802683cf0dac2e4842e83cb001410f41e3805a0ed20f0c3f50b1d077e1b6842e821f) (q (ReplayFast.packedGroup 6 0x8fc52c400582de000c002803508be239201ac249005900ce124880e805b05bc0b68003000a206400188d91b12000c016893f11b20be4169845f126a2964018890d00ca089410c403185c6158c082808300ae073a016c00311b2362400188d9017e117c49a80db121a000c0e3807710bd00160b78003005a0014476811b14e900b6124800582da0012012c0e900910016001816f127a236431180f11b11000e0018005005a000c0028975004900b616b8ccc804b0094647401b828e158400d4025800a000c012802102ce031454e4025800a000c010808f08b2115c22d802d1726009448a80b112310096018802d000600143578251004900c6002800302da02bc1198109004500b622c8003011e001403f81d903ae05b40848933005a246c51686570d0624940878906805b008c001400f8202003c016401d85c6051c046856103fe0c1c0de8c5d036e007402d821a804702340ff82e3028e0c1c03881bd006a040402c81b5019600c200dc46f1946032c0194005812a006c23b81490046029c0448005010902560448003000a037c12a846108ce239a019c2e90762083c0f1836b08aa02ac1fa8032800b0254044845b049202b41d88003003611dc0a481a90a861f6423089370476295400240ad8492000c0fe845902f224c2053c543047606b4002c0ad1aea0004002409582d2006a044c1670037006c044809508b6204204ac003003602240e982588113116c00180890036029c04a80030a86066c23c84cd035a20741f684390a6230c204ac1d30129029e001801b014e05e441140a78036116422b881e8113006c22d80a702da02c404440a78006046c04a40898492206a00dc01b014e08c4001819b0036029c05e8ad708b2195c35680e108b6000c0448543035a084a044c45d0fcd006e05380bd003602dc1064057810e015a00dc01b000605b405e80e515ae1164066865717261ab4070824905c6158c05181051216248c0418088819b116403f8249126502260e7808900ad006e00d8150817b029c3f580a7017a20aa053c0c5000611e46198623014e05ca062c11b0005030617181dc817b253400140b781ca000a00dc01b000502be42383db01ca0802047c19b0005014628c85e70bca160c2d4808f00a101b623b8d8b00d9029e07b859907ca15042e782b7001201a43b240a58bce17942a28c99192603ac3808144813b32642f2409b845e018a048c0410bc9018e12982f500c501fe0d2800280ef068c129829d05ea055a002c477000901c60a581da807b00f4463405d857a072a008c14903d100261728d68800b05240c14003800600440b6800508ba11643d34005800600440b680910a4a0042001c45d00220174274800300e205b42a981630b52166c2da85fd08b618b43fa8d0f017e1f0c22c8059014a1f9a001c45d08b600440b680030fbe149422c87da80070014008805d02da13a4316800300ee146400485e480ef09343ce40098b0604942a284f502f60022038c01100ba05b401184e901f50176008816d0fd6004429287e0802301c4008884700ba01c4008823280e301c4127801100ee116400282cd112222cc124888708be22b42b08a51002622d4030802903c2094409f883480ef11641278011013a115c05888ac80e3093c008802308b2201202ec0b10139014e31180390a0e172c2f24011802202740a3802300e20274008805d00a6008c030807701a6038430f8c4a80ef051c23a809b018a157430d8a51036217fa038c09b0aba0fd452880d680bb1ab432b801100ba031405e815b05d6312a02ec09d002202bc029802301cd004604e81470022061402e40118046027402980cd00220184070805d01a6116c494405d80a603341ed40118d5a195c02e80e715ae0f6c11a86ed1ab2153432b8d99022e365405e82fd08b6236c00880a703560f8a02ec45b128101560d7854480a7014c04e80b7049e001402e805501b6116c038889700fe227a02ac0b700a6017412780c080a701dc04e80b7049e001402982cd01820bc412480d308b6225c02a868306360a8404e80b700a6093c0028897111a22ac41d810f07da227c23d81af087204bc0304055813a093c05b807700a60304124814700aa03b2060c023023d01de05b824f013a008c02982490182116c03b40c1800a1ac431e86ad0dda1ffc40587fd021e0bcc69d8609100216d42a680dd020d02de12780cd018101de3568005059a230c05b888c80e30bc40ad80bd1882045c124814700ee041407a8061145a11d404d815501f2234c038834b0b52104a07cc56b033d01de124807700c210fc0fc4077945a115c48e8d4311cd015632b8a2d05e2056c05e8c41022e1bb404e814700aa11ec1f680d3129201dc4894055820a10e402a894911e203fc10281ea80ff195c341810e80ef000432b86ed00ee056c304807f044503b60c28060819b03e404ec023191d020e09080fc80cb094c1548a2c80af04ac0a2405582fa3662014c29b00a9008e18881690106008c032814900c211cc094816707de10ac36784f30316379c1f7802900ad020e0118065029206140e1402382ce117404187b102d200143d087a500161e8c01187b6810711740b48083049e11643e8408388ba020c03284cd08b61eba041c16908b60194266845d013901960b3845d08ae01940b487d280cb115c11b40238c6a) (ReplayFast.packedGroup 6 0x94403f40238052008a00cc031002f006c0b94007800e01f200ac011013609340384011848a01ba003c24900a5000e0d4806c800305ac0b381290f1e000418481390b9a36b4071813b0186032428c807b0066010c0458024800305ac09481e70f1e05a423980030d9e16fc0008125014d0006001816b0f1e05a40008097003100060948003013e05ac3c7800104920112000c78f0252000c04f800108e61b3c2ec85d507de03cc1258007080a010c1aa80111932024a008c03b002e0512003c41302860092001c16b02ce1e3c0b4803f002a00cc001801f000e00442b98b9c802300c402382490145001e0b4816b02ce00c400183b100d21e3c01f812908e62d240218d090a22178c0038c990021007e0318461010d00460498bef06da0f82003c145022a085c0fb80a0800700fc09480030c1a007c1a9400382d6059c00a803f000200c4019812902d20524008844b0772111407980270bb2374c05d8025008e0ad40a1800301de022c003401182d61e3c0b4803f000204a40f38473029211541fa80a702d6059c034803f000200cc3c7812902d211cc0a485110bc6109406a83e10022022c0504069802a188c0b580310252079c3c7816908e605242ea85db088a37042648c7d0141011e0238bd717b20e545ed4047808e2f941c58bea808f0e3c1c48be6802b05ac3c78169002a1464050401582d604a40f3878f02d2160c2f38015006e168c0348574802b179c2f28031002a132464c80a0807f145c1b1803f0312011a053c0b30041025e09481e712ea11cc1f786cf02ea16fc059820b014101ee04b8b09000d019603280a70f4a01ec06887b6814f05c4032406f848e01ba01dc3ef0075000e001829e8147000c6e340a18006296204dc0031115026600188ec812b000c4aa408f80061fc2046c0030f950226001894a810f000c49a408580062562041c0030fd90206001879080ff000c49e407d800624ba03bc003117d01d600188b080e7000c45b407180062112037c0031071019e001887c80cb000c3d6406380061f5a02fc0030fe5017600187e480b7000c3e4405980061fa202bc0030f35014e00188e0809f000c3e0404b8006209a024c00312b9011600188dc8057158458c4017802e0ee4015403d808236f200ec003003a003a01cc5b905f2019404d8218806b1464052403380061f742308944803705bc016800502a2003c00d8020805b00140a88147005a2c0c0a680a0805b000c016816f006a00b40b7800f0006093c01988be806b345c49e402d800a061c0a84029800629f2012c22b04120094110838d181100961cc81608047000c2e8402180062a0200cc0031531003e0b6800502a20b8c0a3800f003200840398c57026a02a405181d108de019c6e98d5480430064007800502a201d40114019801e059c171800502a2051c0678dd1003217142e6831300e600840968cbd19ba07940dc4021800600140a880190b9a05bc00787510b8a051c17181671ba20c4c027820b053e14444a680cf004200941a98cd7005203546e98279150d00a6001892704922372012c0d906c6312466082108033003c0b3800502a20b8c10a8075013200b400c813d02a5006623782e3028e10bc0f3842d07ba054c22683f5004a07c46d6400f85c600140a8800f0b9a16fc0398019005207fc62b80c1043602a40a781231ab60ad402e805f034d00a60018019001e00140a885cd0d0e05bc2df85c90166082c52c4019800a0544007807305c604b400c8c57029e1f3c0a24019800a05441b68003001e051c1718019000a054401685cd02ce0c4c027812d02de00a40438a58805302040ac81ba801f00140a88029001e050409181cf00f9003e237800e805300140148150805b00146b18150805304b40ef400f885a11141fb800e804702344e381008043027c0f640058006001400ec16f018d002e28c89b70a8a160c0cc400582de000c005800502ce205400e88f917262944484401d8006059c6a1816d102a242447d889500061abc521400b82da000c00e802d004600140058167004200e40018005004600b400e800b004200a2005c00b006a059c0018463104100d6001802985a60122005c00302ce072401488290016205a014c00305a600a42318916803b000c0028167005a007401a8039849e201a01acd430ac2093c00188c104a204fc41c4033849e000c22f88b6805b000c0198005005a059c40c8003121a094c2b08a51127e000c379822d053e068428c80450af100ce001802d114a0014001824d006a217a016c003004600140108d168047000c0028023005a00cc01c891f044e264201cc0030a6600d66da81af02ee01ba019c02d00460014029803502ce012c01c850700ae041c00180330079015e2838a14809300a401ec24f113900d60998004805b059c0164033800616e40ae8063053e06840f9402d800600b448688191726008a016c00300a624f2011c003000a00b4011895d1322000c1658d430052247a011c1670006001443882cb1052008c01489208047000c438878d032a008a016c003127a21c449f400582de000c002803302da000c00280c7005900ce063803c8063000c063402d8006092447d400582ce05bc0018005006600b2002c16f000600d4002802d009223bc5c988d114ea000c18a803114b10126001831501b6186c46880b50b6a))) (q (ReplayFast.packedGroup 4 0x5cc00685410a5e14e41848127007a057c01b81b30045003600686230af500362f881310006003428c8cf700290036311857f0be204c40018cf70a7214bc02085410c46177c01085a302fd0026316801b0062002400785fd00bd002616b8bb5000605a4018800f0102023402d82d3199a173c02782b5056e00e4041845f00b20024006401b85ae2ed4009c467000500362f286470a320872004c06b0325000e009800300620034172801b0c521594004401b8026000c00ac00d02660282006c02305b6333400a400582da006a001c013004a00143888167029214fc0d4847700020ec46dc8b9d0006362c6758441001a01341af86c9084e124457b4025804a001600980050c520674018851901be0292002c005030e05ca002c061000a05ca012c01302d200040308005004e0094014846108ca0222014c6230a3236da013c16900020184002807d08ca018a012c24f04920194099804e802700940098169002f01fc00b82490131005e03f801312ea093c03b40138062005c28c80310c5a004c013809d0bca160c052818d040d009e00980310c5a05b4047851908c202142f385a908ca17942c180a5012a087c3a180b8802718b40188c670302002c0b6808f00261184042402580ce009c012862d0602173c1268076804f019c1238098804b) (q (ReplayFast.packedGroup 3 0x118c02e801b0029003e0028009048a003c122800500120044230846500e601d428c862d0b06049408640178a3200ac02a89b6800f01dc122824d01320674025804906ba019a002c019000305ac0b480050042007400b8249000e150c000801e800f0014010801d0492018c2328006802f0014010801d001a013c2338098800b05ac0b4802302d200c400287110c6a00341ec8016801714640058979005d008e4ba8022803718b4028401588be119c02c40018292000423b8078801f05b4032400d8be200340988002801b003429785390c460244007800d0c46141c01b86e5032d003e67b800f001a14fc114802c801f) (ReplayFast.packedGroup 2 0x2ca003c018800500120004006862d02da000c63880070016005c008400b98e20014000800d0012001c0b68467009d000e002862d0062003c00480030136093401a80708007000c002816d0012002c008c46700ca093402b400b800a0c040b680030c5a00c4528800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21661 : (runProg 6 (evenMask 217) (s21661,get4 s21661 0) p21661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h24 h46 h60 h64 h76 h80 h92 h103 h104 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s21661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5210,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R Z6206 u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2152,(R (R Z7741 u104 104) u108 108),Z2152,Z2152⟩,(R Z3208 u110 110)⟩,⟨⟨Z139,Z5417,Z139,Z139⟩,⟨Z1370,(R (R Z6506 u92 92) u108 108),Z1370,Z1370⟩,(R u49 Z2490 49),Z3613⟩,⟨⟨(R u76 Z496 76),Z5611,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1581 93),(R Z6672 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2652 u60 60),Z4136⟩,⟨⟨Z883,Z6006,Z883,Z883⟩,⟨Z1825,(R Z7363 u108 108),Z1825,Z1825⟩,(R u49 Z2895 49),Z4650⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5280,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z6272,Z1148,Z1148⟩,⟨Z2229,(R Z7778 u108 108),Z2229,Z2229⟩,(R u120 Z3299 120)⟩,⟨⟨Z267,Z5454,Z267,Z267⟩,⟨Z1424,(R Z6542 u108 108),Z1424,Z1424⟩,(R u113 Z2521 113),Z3725⟩,⟨⟨(R u76 Z541 76),Z5701,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6798 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2682 49),Z4270⟩,⟨⟨Z936,Z6050,Z936,Z936⟩,⟨Z1854,(R Z7530 u64 64),Z1854,Z1854⟩,Z2982,Z5089⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z6380,Z1200,Z1200⟩,(R (R Z2268 u12 12) u60 60),Z3352⟩,⟨⟨Z340,Z5502,Z340,Z340⟩,⟨(R u93 Z1495 93),Z6580,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2553 113),Z3800⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5752,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1750,(R Z6857 u104 104),Z1750,Z1750⟩,(R u120 Z2775 120),Z4342⟩,⟨⟨Z988,Z6086,Z988,Z988⟩,⟨Z1940,(R Z7589 u104 104),Z1940,Z1940⟩,(R u124 Z3029 124),Z5110⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5371,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R Z6422 u108 108),Z1307,Z1307⟩,(R u46 (R u45 Z2336 45) 46),Z3489⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5554,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1533 93),(R Z6624 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2590 49),Z3866⟩,⟨⟨(R u80 Z758 80),Z5956,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1789,(R (R Z7151 u64 64) u104 104),Z1789,Z1789⟩,(R u120 (R u103 Z2823 103) 120),Z4474⟩,⟨⟨Z1005,(R Z6144 u108 108),Z1005,Z1005⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7698 u92 92) u108 108),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124),Z5158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5220,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,Z6224,Z1095,Z1095⟩,⟨Z2182,(R Z7748 u108 108),Z2182,Z2182⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u76 Z176 76),Z5425,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1386,(R Z6514 u92 92),Z1386,Z1386⟩,(R u49 Z2496 49),Z3632⟩,⟨⟨(R u76 Z500 76),Z5646,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1591 93),Z6682,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 Z2660 120),Z4190⟩,⟨⟨Z908,Z6014,Z908,Z908⟩,⟨Z1829,(R (R Z7382 u64 64) u108 108),Z1829,Z1829⟩,(R u113 Z2933 113),Z4702⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5306,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1154 24),Z6288,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2236 u108 108),(R Z7795 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u120 Z3305 120)⟩,⟨⟨Z290,Z5464,Z290,Z290⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6550,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2525 49),Z3732⟩,⟨⟨(R u76 Z545 76),Z5715,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6817 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2742,Z4292⟩,⟨⟨Z959,Z6062,Z959,Z959⟩,⟨(R Z1867 u104 104),(R (R Z7539 u104 104) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u124 Z2986 124),Z5095⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5339,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z6392,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,(R u109 Z2321 109),Z3413⟩,⟨⟨(R u103 Z344 103),Z5519,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1499 93),Z6592,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2557 113),Z3818⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5788,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1754,Z6876,Z1754,Z1754⟩,Z2780,Z4366⟩,⟨⟨Z992,Z6106,Z992,Z992⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7598 u108 108),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u124 Z3033 124),Z5122⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5377,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z6430,Z1327,Z1327⟩,(R u109 Z2409 109),Z3498⟩,⟨⟨(R u65 Z440 65),Z5572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1552,(R Z6632 u108 108),Z1552,Z1552⟩,(R u113 Z2604 113),Z3875⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5976,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1799,(R (R Z7247 u64 64) u92 92),Z1799,Z1799⟩,Z2831,Z4516⟩,⟨⟨Z1018,Z6160,Z1018,Z1018⟩,⟨(R u103 Z2029 103),(R (R (R Z7711 u64 64) u92 92) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u109 (R u93 Z3141 93) 109),Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5233,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1111 24),Z6242,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2187 u110 110),Z7761,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3260⟩,⟨⟨(R u76 Z187 76),Z5434,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1407 u92 92),(R Z6524 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2508 113),Z3639⟩,⟨⟨Z504,Z5666,Z504,Z504⟩,⟨(R u93 Z1595 93),(R Z6708 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u124 (R u120 Z2665 120) 124),Z4236⟩,⟨⟨Z924,(R Z6026 u64 64),Z924,Z924⟩,⟨Z1833,Z7495,Z1833,Z1833⟩,Z2946,Z5068⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1186,Z6362,Z1186,Z1186⟩,⟨(R Z2240 u108 108),(R (R (R Z7802 u64 64) u104 104) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3319⟩,⟨⟨(R Z294 u72 72),Z5476,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1487 93),Z6560,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2529 49),Z3764⟩,⟨⟨Z550,Z5723,Z550,Z550⟩,⟨Z1729,(R Z6840 u104 104),Z1729,Z1729⟩,(R u120 Z2763 120),Z4314⟩,⟨⟨Z969,(R Z6070 u104 104),Z969,Z969⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7543 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2992,Z5101⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5347,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z6406 u92 92),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,(R u109 Z2325 109),Z3427⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5527,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 Z1505 29),(R (R Z6604 u104 104) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2576 49),Z3847⟩,⟨⟨(R u80 Z711 80),Z5802,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1759,(R Z6958 u64 64),Z1759,Z1759⟩,(R u120 Z2815 120),Z4388⟩,⟨⟨Z997,(R Z6128 u92 92),Z997,Z997⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7617 u64 64) u108 108),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3043,Z5139⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5385,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1356 u92 92),Z6444,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 Z2420 109),Z3575⟩,⟨⟨Z459,Z5586,Z459,Z459⟩,⟨(R u29 Z1556 29),(R Z6648 u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2614 113),Z3882⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5990,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1815,(R Z7258 u108 108),Z1815,Z1815⟩,(R u120 Z2871 120),Z4546⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6182,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z2115 109),(R (R Z7726 u64 64) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3158,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5263,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),Z6256,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2198,(R Z7771 u104 104),Z2198,Z2198⟩,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z232 65),Z5444,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1411 u92 92),Z6534,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2513 113),Z3647⟩,⟨⟨Z531,Z5678,Z531,Z531⟩,⟨(R u24 Z1617 24),(R Z6730 u64 64),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u124 (R u120 Z2672 120) 124),Z4258⟩,⟨⟨Z931,Z6036,Z931,Z931⟩,⟨Z1837,(R (R Z7521 u64 64) u92 92),Z1837,Z1837⟩,(R u124 Z2973 124),Z5081⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1196 u88 88),(R Z6370 u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2247,(R (R Z7826 u64 64) u108 108),Z2247,Z2247⟩,Z3328⟩,⟨⟨Z298,Z5492,Z298,Z298⟩,⟨(R u93 Z1491 93),(R Z6572 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2549 113),Z3793⟩,⟨⟨Z557,Z5738,Z557,Z557⟩,⟨Z1735,(R Z6848 u104 104),Z1735,Z1735⟩,(R u120 Z2771 120),Z4326⟩,⟨⟨Z983,Z6078,Z983,Z983⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7559,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3018,Z5105⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5357,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),Z6414,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u46 (R u45 Z2331 45) 46),Z3462⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5537,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1529 93),(R Z6612 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2586 49),Z3855⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5845,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1763,(R (R Z7021 u64 64) u108 108),Z1763,Z1763⟩,(R u120 (R u103 Z2819 103) 120),Z4426⟩,⟨⟨(R u24 Z1001 24),Z6136,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z2020 103),(R (R Z7690 u92 92) u108 108),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u124 Z3083 124),Z5146⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5401,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1362,(R Z6498 u92 92),Z1362,Z1362⟩,Z2435,Z3586⟩,⟨⟨(R u76 Z486 76),Z5593,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1567 29),Z6656,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2628,Z4122⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5998 u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,(R Z7312 u104 104),Z1821,Z1821⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),Z4572⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z6196,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2133,(R Z7734 u108 108),Z2133,Z2133⟩,Z3195,Z5196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5211,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R Z6208 u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2156,(R Z7742 u104 104),Z2156,Z2156⟩,(R Z3209 u110 110)⟩,⟨⟨Z141,Z5418,Z141,Z141⟩,⟨Z1380,(R (R Z6508 u92 92) u108 108),Z1380,Z1380⟩,(R u49 Z2492 49),Z3614⟩,⟨⟨(R u76 Z497 76),Z5615,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1582 93),Z6674,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2653 u56 56) u60 60),Z4146⟩,⟨⟨Z905,Z6008,Z905,Z905⟩,⟨Z1826,(R Z7369 u64 64),Z1826,Z1826⟩,(R u113 Z2921 113),Z4652⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5283,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1149 24),Z6276,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2230,(R (R Z7781 u64 64) u108 108),Z2230,Z2230⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z281,Z5458,Z281,Z281⟩,⟨(R Z1434 u12 12),(R Z6544 u108 108),(R Z1434 u12 12),(R Z1434 u12 12)⟩,Z2522,Z3726⟩,⟨⟨(R u76 Z542 76),Z5708,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2708 113),Z4276⟩,⟨⟨Z941,Z6052,Z941,Z941⟩,⟨Z1860,(R Z7531 u104 104),Z1860,Z1860⟩,(R u124 Z2983 124),Z5090⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5334,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1203 24),Z6382,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 Z2318 109),Z3355⟩,⟨⟨(R u103 Z341 103),Z5508,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1496 93),Z6582,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2554 113),Z3813⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5768,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1751,(R (R Z6862 u64 64) u104 104),Z1751,Z1751⟩,(R u120 Z2776 120),Z4350⟩,⟨⟨Z989,Z6088,Z989,Z989⟩,⟨Z1943,(R Z7590 u108 108),Z1943,Z1943⟩,(R u124 Z3030 124),Z5113⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5373,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,(R Z6424 u108 108),Z1321,Z1321⟩,(R u46 (R u45 Z2337 45) 46),Z3491⟩,⟨⟨Z406,Z5557,Z406,Z406⟩,⟨(R u93 Z1534 93),(R (R Z6626 u64 64) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2591 49),Z3868⟩,⟨⟨(R u80 Z759 80),Z5958,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u103 Z1796 103),(R (R Z7157 u64 64) u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u103 Z2827 103),Z4476⟩,⟨⟨(R u24 Z1006 24),Z6148,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7704 u64 64) u92 92),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124),Z5159⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5221,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,Z6228,Z1102,Z1102⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7749 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u76 Z181 76),Z5426,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1400,(R Z6516 u92 92),Z1400,Z1400⟩,(R u49 Z2499 49),Z3633⟩,⟨⟨(R u76 Z501 76),Z5654,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1592 93),Z6684,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 Z2661 120),Z4210⟩,⟨⟨Z920,Z6016,Z920,Z920⟩,⟨Z1830,Z7390,Z1830,Z1830⟩,(R u113 Z2934 113),Z4704⟩⟩,⟨⟨⟨Z35,Z5313,Z35,Z35⟩,⟨(R u24 Z1155 24),(R Z6292 u64 64),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2237 u108 108),(R (R Z7797 u104 104) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z291,Z5471,Z291,Z291⟩,⟨(R u93 Z1484 93),Z6552,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2526 49),Z3756⟩,⟨⟨(R u76 Z546 76),Z5718,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6833 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2754,Z4296⟩,⟨⟨Z960,Z6064,Z960,Z960⟩,⟨(R Z1868 u108 108),(R Z7540 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2987 124),Z5096⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5340,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1212 24),Z6396,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u109 Z2322 109),Z3417⟩,⟨⟨(R u103 Z345 103),Z5522,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1501 29),Z6596,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2558 113),Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5797,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1755,(R Z6893 u104 104),Z1755,Z1755⟩,Z2785,Z4378⟩,⟨⟨(R u24 Z994 24),Z6108,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7604 u64 64),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u124 Z3034 124),Z5133⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5380,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,Z6432,Z1353,Z1353⟩,(R u109 (R u103 Z2410 103) 109),Z3503⟩,⟨⟨(R u65 Z441 65),Z5575,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,(R Z6636 u108 108),Z1553,Z1553⟩,(R u113 Z2605 113),Z3879⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5978,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u103 Z1808 103),Z7248,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2833 103),Z4518⟩,⟨⟨Z1019,(R Z6168 u64 64),Z1019,Z1019⟩,⟨(R u8 Z2045 8),(R (R Z7712 u92 92) u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u109 (R u93 Z3147 93) 109),Z5176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5237,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z6244,Z1128,Z1128⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7767 u64 64),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3261⟩,⟨⟨(R Z190 u72 72),Z5436,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1408 u92 92),(R Z6528 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2509 113),Z3641⟩,⟨⟨Z505,Z5670,Z505,Z505⟩,⟨Z1604,(R Z6712 u64 64),Z1604,Z1604⟩,(R u120 Z2667 120),Z4246⟩,⟨⟨Z925,(R Z6028 u64 64),Z925,Z925⟩,⟨Z1834,(R Z7500 u64 64),Z1834,Z1834⟩,Z2953,Z5071⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5317,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,Z6364,Z1191,Z1191⟩,⟨Z2241,(R Z7810 u104 104),Z2241,Z2241⟩,Z3320⟩,⟨⟨(R Z295 u72 72),Z5479,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1488 93),Z6564,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2530 49),Z3765⟩,⟨⟨Z551,Z5724,Z551,Z551⟩,⟨Z1730,(R Z6841 u108 108),Z1730,Z1730⟩,(R u120 Z2764 120),Z4316⟩,⟨⟨Z971,(R Z6072 u104 104),Z971,Z971⟩,⟨(R u109 Z1905 109),(R Z7544 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2997,Z5102⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),(R Z6408 u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2326 109),Z3428⟩,⟨⟨(R u8 Z357 8),Z5530,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1507 29),(R Z6606 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2577 49),Z3849⟩,⟨⟨(R Z722 u110 110),Z5805,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1760,(R (R Z6991 u64 64) u92 92),Z1760,Z1760⟩,(R u120 (R u103 Z2816 103) 120),Z4394⟩,⟨⟨Z998,Z6130,Z998,Z998⟩,⟨(R u103 Z2015 103),Z7625,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3051,Z5141⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5388,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1357 u92 92),(R Z6448 u64 64),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2421 109),Z3581⟩,⟨⟨Z478,Z5588,Z478,Z478⟩,⟨(R u29 Z1557 29),(R (R Z6650 u64 64) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2615 113),Z3883⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5992,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1818,(R Z7264 u64 64),Z1818,Z1818⟩,(R u120 Z2877 120),Z4550⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z6184,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2116 109),(R (R Z7729 u64 64) u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u46 Z3175 46),Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5266,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),Z6260,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2199,(R Z7772 u104 104),Z2199,Z2199⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z244,Z5445,Z244,Z244⟩,⟨Z1414,Z6536,Z1414,Z1414⟩,(R u113 Z2514 113),Z3649⟩,⟨⟨(R Z536 u12 12),Z5679,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6740 u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u120 Z2673 120),Z4262⟩,⟨⟨Z932,Z6038,Z932,Z932⟩,⟨Z1838,Z7522,Z1838,Z1838⟩,(R u124 Z2975 124),Z5083⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5325,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),(R Z6372 u104 104),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2253,(R (R Z7831 u64 64) u108 108),Z2253,Z2253⟩,Z3333⟩,⟨⟨(R Z299 u72 72),Z5494,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1492 93),(R Z6574 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2550 113),Z3794⟩,⟨⟨Z564,Z5741,Z564,Z564⟩,⟨Z1736,(R Z6849 u108 108),Z1736,Z1736⟩,(R u120 Z2772 120),Z4328⟩,⟨⟨Z984,Z6080,Z984,Z984⟩,⟨Z1924,(R Z7582 u92 92),Z1924,Z1924⟩,(R Z3023 u60 60),Z5106⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5358,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1292 93),Z6416,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u46 (R u45 Z2332 45) 46),Z3463⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5540,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1530 93),(R Z6614 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2587 49),Z3856⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5855,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1765,Z7029,Z1765,Z1765⟩,(R u120 Z2820 120),Z4430⟩,⟨⟨(R u24 Z1002 24),(R Z6138 u104 104),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z2021 103),(R Z7691 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z3089 124),Z5148⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5406,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1363,(R Z6500 u92 92),Z1363,Z1363⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3591⟩,⟨⟨(R u76 Z488 76),Z5603,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1568 29),Z6660,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2649 u56 56) u60 60),Z4126⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6000 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R (R Z7352 u64 64) u92 92),Z1822,Z1822⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120),Z4588⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z6200,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2136,Z7735,Z2136,Z2136⟩,(R Z3205 u110 110),Z5197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5213,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1082 93),Z6212,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2170,(R Z7744 u104 104),Z2170,Z2170⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z165 u12 12),Z5420,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1381,(R Z6510 u92 92),Z1381,Z1381⟩,(R u49 Z2494 49),Z3619⟩,⟨⟨(R u76 Z498 76),Z5616,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1583 93),Z6676,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2654 u56 56) u60 60),Z4152⟩,⟨⟨Z906,Z6010,Z906,Z906⟩,⟨Z1827,(R (R Z7370 u104 104) u108 108),Z1827,Z1827⟩,(R u113 Z2927 113),Z4656⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1152 24),Z6280,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2232,Z7789,Z2232,Z2232⟩,(R u124 Z3302 124)⟩,⟨⟨Z282,Z5459,Z282,Z282⟩,⟨(R (R Z1437 u12 12) u60 60),Z6546,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u49 Z2523 49),Z3729⟩,⟨⟨(R u76 Z543 76),Z5710,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6807 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2731,Z4280⟩,⟨⟨Z957,(R Z6058 u92 92),Z957,Z957⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7532 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u124 Z2984 124),Z5091⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5335,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z6384,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,(R u109 Z2319 109),Z3357⟩,⟨⟨(R u103 Z342 103),Z5510,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1497 93),Z6584,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2555 113),Z3816⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5769,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1752,(R Z6863 u108 108),Z1752,Z1752⟩,Z2777,Z4352⟩,⟨⟨(R u24 Z990 24),Z6092,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1957,(R Z7596 u64 64),Z1957,Z1957⟩,(R u124 Z3031 124),Z5114⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5375,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1322,Z6426,Z1322,Z1322⟩,(R u46 (R u45 Z2338 45) 46),Z3495⟩,⟨⟨(R u1 Z408 1),Z5567,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2602 113),Z3873⟩,⟨⟨Z776,Z5962,Z776,Z776⟩,⟨(R u103 Z1797 103),Z7165,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u103 Z2829 103),Z4496⟩,⟨⟨(R u24 Z1007 24),Z6150,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z7705 u92 92) u104 104) u108 108),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124),Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5226,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1107 24),(R Z6232 u64 64),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z7750 u108 108),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3258⟩,⟨⟨(R u76 Z182 76),Z5429,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1403,(R Z6518 u92 92),Z1403,Z1403⟩,(R u49 Z2505 49),Z3635⟩,⟨⟨Z502,Z5658,Z502,Z502⟩,⟨(R u93 Z1593 93),(R Z6688 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z2662 124),Z4218⟩,⟨⟨Z922,Z6020,Z922,Z922⟩,⟨Z1831,(R Z7490 u92 92),Z1831,Z1831⟩,(R u113 Z2939 113),Z4706⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1158 24),Z6350,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2238 u108 108),(R (R Z7798 u104 104) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z292,Z5474,Z292,Z292⟩,⟨(R u93 Z1485 93),Z6554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2527 49),Z3758⟩,⟨⟨(R u76 Z547 76),Z5719,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1712,(R (R Z6838 u64 64) u92 92),Z1712,Z1712⟩,(R Z2757 u56 56),Z4306⟩,⟨⟨Z962,Z6066,Z962,Z962⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7541 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u124 Z2988 124),Z5097⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z6398 u64 64),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,(R u109 Z2323 109),Z3420⟩,⟨⟨(R u103 Z346 103),Z5523,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1502 29),(R Z6600 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2574,Z3825⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5800,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1756,Z6946,Z1756,Z1756⟩,Z2787,Z4380⟩,⟨⟨(R u24 Z995 24),Z6118,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7605 u104 104) u108 108),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u124 Z3035 124),Z5136⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5381,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1354 u92 92),Z6436,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2411 109),Z3505⟩,⟨⟨(R u65 Z447 65),Z5579,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1554 29),(R Z6640 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2612 113),Z3880⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5980,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u103 Z1809 103),(R Z7249 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u120 Z2867 120),Z4530⟩,⟨⟨Z1025,Z6172,Z1025,Z1025⟩,⟨(R u8 Z2048 8),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u109 (R u93 Z3150 93) 109),Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5242,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R Z6250 u92 92),Z1140,Z1140⟩,⟨Z2189,(R (R Z7769 u104 104) u108 108),Z2189,Z2189⟩,Z3263⟩,⟨⟨(R u1 Z195 1),Z5438,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1409 u92 92),(R (R Z6530 u64 64) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2510 113),Z3642⟩,⟨⟨Z510,Z5673,Z510,Z510⟩,⟨Z1606,Z6713,Z1606,Z1606⟩,(R u124 Z2669 124),Z4250⟩,⟨⟨Z926,Z6030,Z926,Z926⟩,⟨Z1835,(R (R Z7514 u92 92) u104 104),Z1835,Z1835⟩,Z2965,Z5073⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,Z6366,Z1193,Z1193⟩,⟨Z2243,(R (R Z7816 u64 64) u104 104),Z2243,Z2243⟩,Z3323⟩,⟨⟨(R Z296 u72 72),Z5480,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1489 93),(R Z6568 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2531 49),Z3767⟩,⟨⟨Z555,Z5733,Z555,Z555⟩,⟨Z1733,Z6842,Z1733,Z1733⟩,Z2768,Z4318⟩,⟨⟨Z979,(R Z6074 u108 108),Z979,Z979⟩,⟨(R u109 Z1906 109),(R (R Z7545 u64 64) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2999,Z5103⟩⟩,⟨⟨⟨Z87,Z5352,Z87,Z87⟩,⟨(R u93 Z1281 93),Z6410,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R u109 Z2328 109) u110 110),Z3430⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5532,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1527 93),(R Z6608 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2578 49),Z3850⟩,⟨⟨Z724,Z5809,Z724,Z724⟩,⟨Z1761,(R Z7008 u64 64),Z1761,Z1761⟩,(R u120 Z2817 120),Z4414⟩,⟨⟨Z999,Z6132,Z999,Z999⟩,⟨(R u103 Z2016 103),(R Z7688 u92 92),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3079 124),Z5142⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5389,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1359 u92 92),(R Z6494 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 (R u103 Z2422 103) 109),Z3582⟩,⟨⟨(R Z481 u12 12),Z5591,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z6652 u64 64) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2616 113),Z3885⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5994,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,(R (R Z7277 u64 64) u108 108),Z1819,Z1819⟩,(R u120 (R Z2887 u104 104) 120),Z4564⟩,⟨⟨(R Z1038 u88 88),(R Z6190 u92 92),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7731 u64 64) u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3176,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5275,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),(R Z6264 u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2209,(R (R Z7775 u64 64) u104 104),Z2209,Z2209⟩,(R u124 Z3297 124)⟩,⟨⟨Z247,Z5449,Z247,Z247⟩,⟨Z1415,(R Z6538 u104 104),Z1415,Z1415⟩,(R u113 Z2515 113),Z3651⟩,⟨⟨(R Z537 u12 12),Z5691,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u80 Z1648 80),(R Z6747 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u124 Z2674 124),Z4266⟩,⟨⟨Z933,Z6046,Z933,Z933⟩,⟨Z1847,(R Z7523 u104 104),Z1847,Z1847⟩,(R u124 Z2976 124),Z5086⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),(R Z6376 u108 108),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2266 u12 12) u60 60),Z7835,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3339⟩,⟨⟨Z300,Z5497,Z300,Z300⟩,⟨(R u93 Z1493 93),(R Z6576 u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),Z3797⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5745,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1737,(R Z6855 u64 64),Z1737,Z1737⟩,(R u120 Z2773 120),Z4334⟩,⟨⟨Z985,Z6082,Z985,Z985⟩,⟨Z1936,(R (R Z7587 u64 64) u92 92),Z1936,Z1936⟩,(R u124 Z3026 124),Z5108⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5363,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),(R Z6418 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u46 (R u45 Z2333 45) 46),Z3465⟩,⟨⟨(R u8 Z366 8),Z5546,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1531 93),(R Z6616 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2588 49),Z3857⟩,⟨⟨(R u80 Z755 80),Z5868,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1786 u39 39),(R Z7087 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u120 (R u103 Z2821 103) 120),Z4462⟩,⟨⟨Z1003,(R Z6140 u104 104),Z1003,Z1003⟩,⟨(R u103 Z2022 103),(R (R Z7696 u64 64) u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 (R Z3099 u108 108) 124),Z5152⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5410,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1368,(R (R Z6502 u92 92) u104 104),Z1368,Z1368⟩,(R u80 Z2471 80),Z3595⟩,⟨⟨(R u76 Z489 76),Z5608,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1569 29),Z6664,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2650 u56 56) u60 60),Z4130⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6002 u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1823,Z7353,Z1823,Z1823⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120),Z4602⟩,⟨⟨(R u29 Z1044 29),(R Z6202 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2150,Z7737,Z2150,Z2150⟩,Z3206,Z5208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5217,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1083 93),Z6216,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2171,(R (R Z7747 u64 64) u104 104),Z2171,Z2171⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u76 Z175 76),Z5422,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1383,(R Z6512 u92 92),Z1383,Z1383⟩,(R u49 Z2495 49),Z3620⟩,⟨⟨(R u76 Z499 76),Z5624,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1590 93),Z6680,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 (R u120 Z2659 120) 124),Z4170⟩,⟨⟨Z907,Z6012,Z907,Z907⟩,⟨Z1828,(R (R Z7376 u64 64) u104 104),Z1828,Z1828⟩,(R u113 Z2928 113),Z4676⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5305,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1153 24),Z6284,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2235,(R Z7790 u64 64),Z2235,Z2235⟩,(R u124 Z3303 124)⟩,⟨⟨Z283,Z5462,Z283,Z283⟩,⟨(R (R Z1438 u12 12) u60 60),Z6548,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,(R u49 Z2524 49),Z3730⟩,⟨⟨(R u76 Z544 76),Z5712,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6812,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2734,Z4288⟩,⟨⟨Z958,(R Z6060 u92 92),Z958,Z958⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7538 u64 64),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u124 Z2985 124),Z5093⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5338,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z6386,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,(R u109 Z2320 109),Z3359⟩,⟨⟨Z343,Z5516,Z343,Z343⟩,⟨(R u93 Z1498 93),Z6588,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2556 113),Z3817⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5777,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1753,(R (R Z6868 u64 64) u108 108),Z1753,Z1753⟩,Z2778,Z4362⟩,⟨⟨Z991,Z6102,Z991,Z991⟩,⟨Z1969,(R Z7597 u104 104),Z1969,Z1969⟩,(R u124 Z3032 124),Z5116⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5376,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1323,Z6428,Z1323,Z1323⟩,(R u46 (R u45 Z2339 45) 46),Z3496⟩,⟨⟨(R u65 Z434 65),Z5570,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1536 93),(R Z6630 u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2603 113),Z3874⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5974,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u103 Z1798 103),(R Z7207 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u103 Z2830 103),Z4506⟩,⟨⟨(R u24 Z1008 24),Z6152,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7706 u92 92) u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124),Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5230,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1108 24),Z6240,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z7753 u64 64) u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3259⟩,⟨⟨Z183,Z5433,Z183,Z183⟩,⟨Z1406,(R Z6520 u92 92),Z1406,Z1406⟩,(R u113 Z2506 113),Z3637⟩,⟨⟨Z503,Z5661,Z503,Z503⟩,⟨(R u93 Z1594 93),Z6696,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 Z2663 124),Z4234⟩,⟨⟨Z923,Z6024,Z923,Z923⟩,⟨Z1832,(R Z7493 u104 104),Z1832,Z1832⟩,Z2942,Z4708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5315,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R Z6360 u92 92),Z1161,Z1161⟩,⟨(R Z2239 u108 108),(R (R Z7799 u104 104) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3318⟩,⟨⟨Z293,Z5475,Z293,Z293⟩,⟨(R u93 Z1486 93),Z6556,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2528 49),Z3763⟩,⟨⟨(R u76 Z548 76),Z5720,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1723,Z6839,Z1723,Z1723⟩,(R u120 Z2762 120),Z4310⟩,⟨⟨Z967,Z6068,Z967,Z967⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7542 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2989,Z5100⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5345,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z6400 u64 64),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R u109 Z2324 109),Z3422⟩,⟨⟨(R Z347 u72 72),Z5526,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1504 29),(R (R Z6602 u104 104) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2575,Z3843⟩,⟨⟨(R u80 Z708 80),Z5801,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1758,(R Z6951 u104 104),Z1758,Z1758⟩,(R (R Z2810 u39 39) u56 56),Z4384⟩,⟨⟨(R u24 Z996 24),(R Z6126 u92 92),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1975 u110 110),(R (R Z7611 u64 64) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3038,Z5138⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5383,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1355 u92 92),Z6440,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 (R u103 Z2419 103) 109),Z3506⟩,⟨⟨Z455,Z5580,Z455,Z455⟩,⟨(R u29 Z1555 29),(R Z6644 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113),Z3881⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5988 u92 92),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u103 Z1810 103),(R Z7256 u64 64),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u120 Z2868 120),Z4536⟩,⟨⟨Z1031,Z6180,Z1031,Z1031⟩,⟨(R u109 Z2110 109),(R Z7725 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3151 93) 109),Z5181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5253,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z6252 u92 92),Z1141,Z1141⟩,⟨Z2197,(R Z7770 u104 104),Z2197,Z2197⟩,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z221 65),Z5441,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1410 u92 92),(R (R Z6532 u64 64) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2511 113),Z3644⟩,⟨⟨Z512,Z5675,Z512,Z512⟩,⟨(R u24 Z1611 24),(R Z6723 u104 104),(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u124 (R u120 Z2671 120) 124),Z4254⟩,⟨⟨Z927,Z6034,Z927,Z927⟩,⟨Z1836,(R Z7516 u92 92),Z1836,Z1836⟩,(R Z2970 u60 60),Z5079⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5320,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1195 u88 88),Z6368,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2244,(R Z7825 u108 108),Z2244,Z2244⟩,Z3324⟩,⟨⟨(R Z297 u72 72),Z5489,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1490 93),(R Z6570 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2532 49),Z3774⟩,⟨⟨Z556,Z5736,Z556,Z556⟩,⟨Z1734,(R Z6847 u64 64),Z1734,Z1734⟩,Z2770,Z4322⟩,⟨⟨Z980,(R Z6076 u108 108),Z980,Z980⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7551 u64 64) u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3015,Z5104⟩⟩,⟨⟨⟨Z88,Z5353,Z88,Z88⟩,⟨(R u93 Z1286 93),Z6412,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u46 (R u45 Z2330 45) 46),Z3460⟩,⟨⟨(R u8 Z360 8),Z5536,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1528 93),(R Z6610 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2579 49),Z3854⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5816,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1762,(R (R Z7015 u64 64) u104 104),Z1762,Z1762⟩,(R u120 Z2818 120),Z4418⟩,⟨⟨(R u24 Z1000 24),Z6134,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z2019 103),(R (R Z7689 u92 92) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z3080 124),Z5143⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5397,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R Z6496 u92 92),Z1360,Z1360⟩,(R u109 (R u103 Z2423 103) 109),Z3585⟩,⟨⟨(R Z483 u12 12),Z5592,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1566 29),Z6654,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2617 113),Z3886⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5996,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,Z7285,Z1820,Z1820⟩,(R u120 (R Z2888 u88 88) 120),Z4568⟩,⟨⟨(R Z1039 u92 92),(R Z6192 u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2122 109),(R Z7733 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3180 u61 61) u64 64),Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5278,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R Z6268 u108 108),Z1146,Z1146⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z7776 u108 108),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u8 Z262 8),Z5452,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1418,(R Z6540 u104 104),Z1418,Z1418⟩,(R u113 Z2519 113),Z3719⟩,⟨⟨(R u76 Z539 76),Z5700,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6795 u92 92),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2681,Z4267⟩,⟨⟨Z934,Z6048,Z934,Z934⟩,⟨Z1848,(R Z7524 u108 108),Z1848,Z1848⟩,Z2978,Z5088⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5329,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),Z6378,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2267 u12 12) u60 60),Z7844,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3351⟩,⟨⟨(R u8 Z308 8),Z5501,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1494 93),Z6578,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2552 113),Z3799⟩,⟨⟨(R u76 Z593 76),Z5746,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1749,(R (R Z6856 u104 104) u108 108),Z1749,Z1749⟩,(R u120 Z2774 120),Z4336⟩,⟨⟨Z986,Z6084,Z986,Z986⟩,⟨Z1937,Z7588,Z1937,Z1937⟩,(R u124 Z3028 124),Z5109⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5368,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R Z6420 u104 104),Z1304,Z1304⟩,(R u46 (R u45 Z2335 45) 46),Z3488⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5553,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1532 93),(R Z6620 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2589 49),Z3861⟩,⟨⟨(R u80 Z757 80),Z5954,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1788 u39 39),(R Z7144 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 Z2822 120),Z4470⟩,⟨⟨Z1004,(R Z6142 u108 108),Z1004,Z1004⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7697 u92 92) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u124 (R Z3100 u92 92) 124),Z5155⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5411,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R (R Z6504 u92 92) u104 104),Z1369,Z1369⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3596⟩,⟨⟨Z492,Z5610,Z492,Z492⟩,⟨(R u93 Z1580 93),Z6668,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2651 u56 56),Z4134⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6004 u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,(R Z7354 u104 104),Z1824,Z1824⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120),Z4604⟩,⟨⟨(R u93 Z1070 93),(R Z6204 u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2151,(R Z7740 u64 64),Z2151,Z2151⟩,(R Z3207 u110 110),Z5209⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21661 ok21661)
