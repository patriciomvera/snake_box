import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s15797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 137999850307622) (lf 57349) (lf 57349)) (lf 1071961176664227982) (lf 106994141370981130044981282) (lf 13087244384)) (node (node (lf 900812294115631238) (lf 8707754993589701623822) (lf 900812294115631238) (lf 900812294115631238)) (lf 1126004373065187498) (lf 7986896979) (lf 918829992770109486)) (node (lf 5704687637) (lf 114912455614661) (lf 3522881) (lf 963865984212058158)) (node (lf 125905692598437) (lf 64327135158341) (lf 3441023) (lf 16845275163))) (node (node (node (lf 1089541) (lf 138004682096696) (lf 1089541) (lf 1089541)) (lf 31339638464533) (lf 15906676933) (lf 783705506442493968)) (node (node (lf 112709673787531) (lf 107759119401016) (lf 112709673787531) (lf 112709673787531)) (lf 8523341871) (lf 2056427) (lf 918844286421270600)) (node (lf 12282159239) (lf 59928820162629) (lf 3424597) (lf 100063880151094)) (node (lf 88859811120685952352403462) (lf 12618104422856248672278) (lf 112161460944931) (lf 1130534357481406472))) (node (node (node (lf 13221798021) (lf 138001997807686) (lf 13221798021) (lf 13221798021)) (lf 65424767508519) (lf 197919140266084) (lf 79173159485456)) (node (node (lf 3154255887) (lf 129750291873900) (lf 3154255887) (lf 3154255887)) (lf 46734412128261) (lf 3547567) (lf 11275321468)) (node (lf 103914386137229) (lf 8707854109071898132620) (lf 3309923) (lf 112158508154944)) (node (lf 1400875) (lf 1810643) (lf 98962489499700) (lf 137998239203342))) (node (node (node (lf 11208351879) (lf 138004682162286) (lf 11208351879) (lf 11208351879)) (lf 1405158271937331252) (lf 15906480301) (lf 954848888547180572)) (node (lf 79724190736521) (lf 127008023044231) (lf 3506477) (lf 810743594733699118)) (node (lf 794641) (lf 5436448785) (lf 3162487) (lf 7896161338824648720460)) (node (lf 1062944631225090188) (lf 8389369885) (lf 13087244352) (lf 137998776008726)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138001997414448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737416622097) (lf 1892547) (lf 702640713149677584)) (node (node (lf 13624254603) (lf 1062930883839623188) (lf 13624254603) (lf 13624254603)) (lf 8389140541) (lf 13724936101522781798484) (lf 900818892795478068)) (node (lf 99516339626117) (lf 114912455614601) (lf 3162439) (lf 918833285130879028)) (node (lf 99517413499013) (lf 12544308438262509879364) (lf 79169334018064) (lf 1130484879457419272))) (node (node (node (lf 4630618117) (lf 1130512371275055172) (lf 4630618117) (lf 4630618117)) (lf 93091568025198314593337364) (lf 7449944167) (lf 819734303461523472)) (node (node (lf 112709673787525) (lf 129750291808312) (lf 112709673787525) (lf 112709673787525)) (lf 4362543153) (lf 14020088513050138345532) (lf 109962438082632)) (node (lf 188437) (lf 59928551661581) (lf 3490135) (lf 954863183003811894)) (node (lf 100616656707719) (lf 14967038103) (lf 13087604832) (lf 1130485979237498892))) (node (node (node (lf 2617319431) (lf 138002668879952) (lf 2617319431) (lf 2617319431)) (lf 93694038668630720082395158) (lf 197919140249672) (lf 918826693429919772)) (node (lf 11745239183) (lf 117111747322053) (lf 3326217) (lf 810742497369554988)) (node (lf 120958896808084) (lf 6376005703) (lf 3228009) (lf 116556554731584)) (node (lf 11745452171) (lf 1827019) (lf 107214598307894) (lf 137998239596558))) (node (node (node (lf 13356032135) (lf 882780298319167496) (lf 13356032135) (lf 13356032135)) (lf 417819) (lf 7449960495) (lf 85770363207708)) (node (lf 79724123619464) (lf 1035945575395639430) (lf 3244337) (lf 7896026214343152943150)) (node (lf 352291) (lf 14027432137) (lf 3187075) (lf 112158508318796)) (node (lf 26941189316623) (lf 121510263619740) (lf 918844288233209928) (lf 137998776467478)))) (node (node (node (node (lf 1597573) (lf 138004547862576) (lf 1597573) (lf 1597573)) (lf 1369129474381414416) (lf 1876069) (lf 900812294115098640)) (node (node (lf 1155085) (lf 1062940779444273190) (lf 1155085) (lf 1155085)) (lf 12685058221) (lf 65428660084791) (lf 963870387090407478)) (node (lf 954848892909928580) (lf 14027399305) (lf 3440973) (lf 900818887963639860)) (node (lf 8412490009117514285188) (lf 14295802005) (lf 85766403784732) (lf 137997836550152))) (node (node (node (lf 9463472261) (lf 1130534361507938372) (lf 9463472261) (lf 9463472261)) (lf 846776247694688404) (lf 7449927719) (lf 963849490866372624)) (node (node (lf 95118293049477) (lf 936856481612562500) (lf 95118293049477) (lf 95118293049477)) (lf 614467) (lf 14093884496544902529118) (lf 112161461338188)) (node (lf 172041) (lf 114912724082885) (lf 3318163) (lf 918844280247222336)) (node (lf 8486285992611741450374) (lf 1761493) (lf 107213926957100) (lf 1130512367516958732))) (node (node (node (lf 2617434119) (lf 16845275240) (lf 2617434119) (lf 2617434119)) (lf 855784546461073558) (lf 1941613) (lf 783712101364776988)) (node (lf 1187857) (lf 8412670170696942895236) (lf 3391773) (lf 94564442964012)) (node (lf 14899396750) (lf 7449698375) (lf 3195245) (lf 117656200593472)) (node (lf 26941055082509) (lf 1126021967398977738) (lf 116553870237760) (lf 1130494775867523092))) (node (node (node (lf 92918464454791) (lf 7305793433487435923464) (lf 92918464454791) (lf 92918464454791)) (lf 1548459) (lf 16040911023) (lf 954848889352650780)) (node (lf 114358941237384) (lf 40136939708425) (lf 3359031) (lf 954858784151830574)) (node (lf 1400995) (lf 5839167571) (lf 3416479) (lf 116556689047636)) (node (lf 91277957943850287122169870) (lf 8523620447) (lf 112156629106755) (lf 137999849750566)))) (node (node (node (node (lf 1204363) (lf 138001997414456) (lf 1204363) (lf 1204363)) (lf 16308936883) (lf 7047258149) (lf 92368641441808)) (node (node (lf 42334217805837) (lf 1062957271447273520) (lf 42334217805837) (lf 42334217805837)) (lf 4362592303) (lf 2056315) (lf 112161460944960)) (node (lf 1237015) (lf 13758980235) (lf 3408207) (lf 98964503003188)) (node (lf 10846928735012479320070) (lf 65427317907527) (lf 94569274638371) (lf 1130512367248523272))) (node (node (node (lf 11074117765) (lf 138001997692998) (lf 11074117765) (lf 11074117765)) (lf 846776247694688404) (lf 16040911047) (lf 900799096754339856)) (node (node (lf 7526974222789667537028) (lf 1062958371630317638) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1663171) (lf 3187075) (lf 117659019247702)) (node (lf 237595) (lf 130305886822541) (lf 3490145) (lf 109959619084352)) (node (lf 11342758052) (lf 778323) (lf 107214061174830) (lf 1130534357749841932))) (node (node (node (lf 10134560903) (lf 129750291808283) (lf 10134560903) (lf 10134560903)) (lf 35737953558581) (lf 13429788191944845590604) (lf 819740898383806492)) (node (lf 26939175837705) (lf 6912925767) (lf 3260711) (lf 954857685445673004)) (node (lf 237585) (lf 12322920488879004368910) (lf 3285391) (lf 954873078608461896)) (node (lf 95119232770189) (lf 8389402717) (lf 6442975267) (lf 1130533258775068692))) (node (node (node (lf 756683911430455428) (lf 891787499989942280) (lf 756683911430455428) (lf 756683911430455428)) (lf 2056383) (lf 1958097) (lf 918828893258481708)) (node (lf 945853788350218387) (lf 57729796874309) (lf 3359035) (lf 95665967857710)) (node (lf 10773348923200854310916) (lf 16309199059) (lf 3539325) (lf 137997836312584)) (node (lf 855780147877691534) (lf 1827031) (lf 117654187327555) (lf 1130517866820010022))))) (node (node (node (node (node (lf 286725) (lf 137999850324006) (lf 286725) (lf 286725)) (lf 8781505959233624260750) (lf 1892581) (lf 8456503363)) (node (node (lf 900812294115631236) (lf 1062927585304739854) (lf 900812294115631236) (lf 900812294115631236)) (lf 1548349) (lf 137455262646450) (lf 963865989043896366)) (node (lf 99516339626131) (lf 13490512069) (lf 3195205) (lf 95665833902126)) (node (lf 99517145063557) (lf 46734814781461) (lf 3473791) (lf 16845291547))) (node (node (node (lf 872488965) (lf 16845275192) (lf 872488965) (lf 872488965)) (lf 64325255864357) (lf 15906676901) (lf 810727102059282448)) (node (node (lf 95118293049483) (lf 1062957271447273528) (lf 95118293049483) (lf 95118293049483)) (lf 12819292335) (lf 68727329366109) (lf 954873083440300104)) (node (lf 14429642887) (lf 44535388872717) (lf 3359063) (lf 100064014368822)) (node (lf 100617059377319) (lf 12618104419007622332438) (lf 112163273637964) (lf 137997837041672))) (node (node (node (lf 1105927) (lf 138002668781648) (lf 1105927) (lf 1105927)) (lf 65424767508503) (lf 1621353597059760200) (lf 79173293703184)) (node (lf 9961448974183116652550) (lf 97926681115943860034904130) (lf 3178761) (lf 783720897457799212)) (node (lf 121506572181645) (lf 8707854107422429315212) (lf 3342691) (lf 112158642372672)) (node (lf 3154485291) (lf 1810635) (lf 107214464090164) (lf 1130511268139532302))) (node (node (node (lf 13355835527) (lf 882780298319101960) (lf 13355835527) (lf 13355835527)) (lf 516147) (lf 1067481769849749676) (lf 963856087936139292)) (node (lf 114908697059469) (lf 963880284776317062) (lf 3359023) (lf 810743596881182766)) (node (lf 794689) (lf 6510223433) (lf 3252619) (lf 954875277631717452)) (node (lf 1062952877763674252) (lf 14832804045) (lf 8456241187) (lf 137998776074262)))) (node (node (node (node (lf 1106053) (lf 138002668585008) (lf 1106053) (lf 1106053)) (lf 35737416605713) (lf 1925315) (lf 783718703803252752)) (node (node (lf 11476787339) (lf 1062931983351250966) (lf 11476787339) (lf 11476787339)) (lf 8389107765) (lf 13724936101522781798452) (lf 918833291304992820)) (node (lf 117108525670533) (lf 13490512009) (lf 3211591) (lf 98962489475124)) (node (lf 125906229502117) (lf 12544200348022960848916) (lf 107212047908880) (lf 1130485978969063432))) (node (node (node (lf 2483200005) (lf 1130517868833275972) (lf 2483200005) (lf 2483200005)) (lf 93091568025198314593222676) (lf 7986815079) (lf 900799095143661584)) (node (node (lf 95118293082253) (lf 7674737355146901635140) (lf 95118293082253) (lf 95118293082253)) (lf 11806208975238779568176) (lf 114852565098911132447113276) (lf 109962438099016)) (node (lf 188425) (lf 100344827939109294114947140) (lf 3359067) (lf 963870382258569270)) (node (lf 127005875314855) (lf 14430036119) (lf 11275304995) (lf 1130494775330652172))) (node (node (node (lf 4764803079) (lf 138002668896336) (lf 4764803079) (lf 4764803079)) (lf 93696104730989123407855638) (lf 7449976939) (lf 92369446502428)) (node (lf 11745222795) (lf 117111747289221) (lf 3195149) (lf 819749694476828716)) (node (lf 120958896808076) (lf 7449747527) (lf 3260777) (lf 116556688949312)) (node (lf 15772016811) (lf 2056415) (lf 109964249595968) (lf 1062927584632987662))) (node (node (node (lf 1122313) (lf 891787497708126216) (lf 1122313) (lf 1122313)) (lf 94905178124558540946620442) (lf 8523735087) (lf 900805693824106524)) (node (lf 936828446616682632) (lf 1646665) (lf 3375413) (lf 819750796135940142)) (node (lf 417827) (lf 114912724066449) (lf 3219847) (lf 112158642536524)) (node (lf 61026184060967) (lf 1826911) (lf 109957605818435) (lf 1130533258909286422)))) (node (node (node (node (lf 1138823) (lf 138004682096688) (lf 1138823) (lf 1138823)) (lf 3691421747) (lf 7315726437) (lf 918826692624613392)) (node (node (lf 42333143932939) (lf 130849266139184) (lf 42333143932939) (lf 42333143932939)) (lf 12685058205) (lf 69826975031351) (lf 100066833203254)) (node (lf 954862087519248530) (lf 936859236700815496) (lf 3457357) (lf 918833286473154612)) (node (lf 8412526037914533249156) (lf 990909030104334484) (lf 107212853215260) (lf 882780298318929928))) (node (node (node (lf 10000343173) (lf 138001863573572) (lf 10000343173) (lf 10000343173)) (lf 103366241173668) (lf 7986798663) (lf 79171280175120)) (node (node (lf 112710479093893) (lf 1062957271447568452) (lf 112710479093893) (lf 112710479093893)) (lf 680003) (lf 14093884496544902398014) (lf 112161461354572)) (node (lf 466965) (lf 121510062301381) (lf 3375457) (lf 954873077803057216)) (node (lf 8486322021408760414342) (lf 1761481) (lf 94568939520044) (lf 1130517865075179532))) (node (node (node (lf 4764917767) (lf 16845291624) (lf 4764917767) (lf 4764917767)) (lf 104465887019174) (lf 68726792478797) (lf 783712103512260636)) (node (lf 26939175854093) (lf 8412670172895966150788) (lf 3195173) (lf 94566456229932)) (node (lf 14899724438) (lf 7449665551) (lf 3244397) (lf 8322285632)) (node (lf 59926672416781) (lf 1810525) (lf 116561319460928) (lf 1130512368053829652))) (node (node (node (lf 110510650499207) (lf 7674728314962298044424) (lf 110510650499207) (lf 110510650499207)) (lf 2056381) (lf 131407344877742) (lf 963856088607408156)) (node (lf 114358941221000) (lf 57729796874311) (lf 3424567) (lf 963865983540789294)) (node (lf 1466531) (lf 7718232147) (lf 3441021) (lf 117656066457686)) (node (lf 91277957943849737030778894) (lf 778327) (lf 112163273048140) (lf 137999849816102)))) (node (node (node (node (lf 1597579) (lf 138002668585016) (lf 1597579) (lf 1597579)) (lf 12282388627) (lf 7852630117) (lf 774698305040252944)) (node (node (lf 80999653353768227677749252) (lf 108858631045168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 8523358271) (lf 1024123) (lf 116559507521600)) (node (lf 5838921751) (lf 1053954476615417994) (lf 3457359) (lf 900819985864589366)) (node (lf 10847144912193109418018) (lf 65426780905495) (lf 11275624512) (lf 1130517864806744072))) (node (node (node (lf 13221601413) (lf 1130533262130511942) (lf 13221601413) (lf 13221601413)) (lf 103366241058964) (lf 16040911015) (lf 918813495263854608)) (node (node (lf 7527046280383705464964) (lf 1062963869188456528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1728707) (lf 3293443) (lf 117659019477078)) (node (lf 221195) (lf 8707854109071898132676) (lf 3514795) (lf 954875276826345536)) (node (lf 92919873962120) (lf 680011) (lf 95663954616366) (lf 137998105477132))) (node (node (node (lf 11208302727) (lf 129750627434604) (lf 11208302727) (lf 11208302727)) (lf 3825655861) (lf 13429720636300764741676) (lf 819740900531290140)) (node (lf 44531361882121) (lf 5839052807) (lf 3309863) (lf 963864884700430380)) (node (lf 532509) (lf 1712209) (lf 3482023) (lf 963880277863219272)) (node (lf 130303739076749) (lf 6241820749) (lf 6442999872) (lf 137998642348052))) (node (node (node (lf 900799099506311300) (lf 936823496263729160) (lf 900799099506311300) (lf 900799099506311300)) (lf 1466539) (lf 1941713) (lf 94569275064364)) (node (lf 1220629) (lf 44535120437257) (lf 3350935) (lf 900815589428756526)) (node (lf 10773348927598900822020) (lf 14295916691) (lf 3359103) (lf 138001863180315)) (node (lf 1071961176664260774) (lf 1585320401457348688) (lf 117660831187030) (lf 137999850209318))))) (node (node (node (node (node (lf 90119) (lf 16844783664) (lf 90119) (lf 90119)) (lf 35737416622125) (lf 1876163) (lf 13087260768)) (node (node (lf 1006739467) (lf 1062930883168043028) (lf 1006739467) (lf 1006739467)) (lf 4362575925) (lf 68727329415253) (lf 95668786692142)) (node (lf 117108525670547) (lf 110514274869385) (lf 3227973) (lf 95665968119854)) (node (lf 125906229469349) (lf 51132995510293) (lf 3506559) (lf 1130480481410842632))) (node (node (node (lf 4630585349) (lf 16845291576) (lf 4630585349) (lf 4630585349)) (lf 64325255864341) (lf 15369543845) (lf 810727104206766096)) (node (node (lf 112710479093899) (lf 108858631045176) (lf 112710479093899) (lf 112710479093899)) (lf 1564855) (lf 68727329366077) (lf 963880282695057480)) (node (lf 14429905047) (lf 59928820162573) (lf 3408215) (lf 900819987475267638)) (node (lf 96218610196615) (lf 12618104422856248573974) (lf 11275075619) (lf 137997837058056))) (node (node (node (lf 1006706695) (lf 1130533262801600592) (lf 1006706695) (lf 1006706695)) (lf 65424633258007) (lf 1621353597059760200) (lf 92369446240284)) (node (lf 9731956875) (lf 97926681079912863791333380) (lf 3211529) (lf 783720899605282860)) (node (lf 103364630315148) (lf 8707854109071898083468) (lf 3178857) (lf 963886874261880896)) (node (lf 11745468587) (lf 2056413) (lf 100060054945846) (lf 1130512367651176462))) (node (node (node (lf 11208417415) (lf 891787497708060680) (lf 11208417415) (lf 11208417415)) (lf 516123) (lf 1957999) (lf 85768349941788)) (node (lf 114908697059465) (lf 1035937878814244998) (lf 3457327) (lf 819750793988456494)) (node (lf 303139) (lf 6510223377) (lf 3277175) (lf 954875279510765644)) (node (lf 1062952877763625100) (lf 14832803997) (lf 8456265792) (lf 1130511268676403222)))) (node (node (node (node (lf 1138821) (lf 16845176880) (lf 1138821) (lf 1138821)) (lf 1369121227842879504) (lf 1990851) (lf 819747500822282256)) (node (node (lf 13624270987) (lf 1071946878650089508) (lf 13624270987) (lf 13624270987)) (lf 8389107757) (lf 13724904574675183108148) (lf 98967321575476)) (node (lf 117110136348821) (lf 14027399365) (lf 3293511) (lf 98964368523316)) (node (lf 6641602578041397330052) (lf 12544308438262509879316) (lf 79171280199696) (lf 1130494775062216712))) (node (node (node (lf 4630683653) (lf 138001863475268) (lf 4630683653) (lf 4630683653)) (lf 99517816152213) (lf 7047274567) (lf 918813493921579024)) (node (node (lf 112710479126669) (lf 891820485338775620) (lf 112710479126669) (lf 112710479126669)) (lf 565315) (lf 69826975227999) (lf 954875282463555660)) (node (lf 466967) (lf 100344827939109294114947084) (lf 3391835) (lf 100063880413238)) (node (lf 100617059360903) (lf 999917328870719638) (lf 11275321379) (lf 137998104920076))) (node (node (node (lf 2617368583) (lf 138004547862632) (lf 2617368583) (lf 2617368583)) (lf 93696104703966975552176150) (lf 16040960235) (lf 774704902110019612)) (node (lf 11745222791) (lf 7822338331541218279556) (lf 3244301) (lf 819749696624312364)) (node (lf 990895282651824268) (lf 5436399631) (lf 3309929) (lf 117654187327552)) (node (lf 8633859947400709554314) (lf 2056403) (lf 112155286855744) (lf 1130533258372415502))) (node (node (node (lf 4899086345) (lf 74773770469384) (lf 4899086345) (lf 4899086345)) (lf 1564861) (lf 13503584176538450182190) (lf 900805695837372444)) (node (lf 936828446616682632) (lf 44535120453701) (lf 3391797) (lf 819750798149206062)) (node (lf 1351843) (lf 14027432081) (lf 3375485) (lf 963886874932985940)) (node (lf 61026184060943) (lf 6510338135) (lf 109964249792584) (lf 1130534358420930582)))) (node (node (node (node (lf 1204359) (lf 16845291568) (lf 1204359) (lf 1204359)) (lf 12282405043) (lf 7852597349) (lf 92368641196048)) (node (node (lf 42334217707533) (lf 891820483057057840) (lf 42334217707533) (lf 42334217707533)) (lf 12684992669) (lf 65427854778423) (lf 100066833432630)) (node (lf 954862087049461892) (lf 1663051) (lf 3490125) (lf 963869282746941492)) (node (lf 8412526040113556504708) (lf 1761367) (lf 85768349966364) (lf 1130511267736879112))) (node (node (node (lf 11074084997) (lf 138001863589956) (lf 11074084997) (lf 11074084997)) (lf 103366241173652) (lf 7986798631) (lf 79173159223312)) (node (node (lf 112711552835717) (lf 1062957272118689860) (lf 112711552835717) (lf 112711552835717)) (lf 1614019) (lf 14093884496544365527102) (lf 116559507619924)) (node (lf 3825377289) (lf 130306155323589) (lf 3408225) (lf 109957605818432)) (node (lf 8486322024707295297670) (lf 1745097) (lf 94564442988588) (lf 137998105378828))) (node (node (node (lf 4765048839) (lf 1130534364192292972) (lf 4765048839) (lf 4765048839)) (lf 104465887019158) (lf 68726792478765) (lf 810733699129049116)) (node (lf 26939175854089) (lf 1630279) (lf 3162407) (lf 900814489917128748)) (node (lf 14899724430) (lf 12322920488879407054918) (lf 3309933) (lf 8456503360)) (node (lf 90673421238059478307651620) (lf 6510321749) (lf 117653516083264) (lf 1130517865612050452))) (node (node (node (lf 92918464454789) (lf 882780300735184904) (lf 92918464454789) (lf 92918464454789)) (lf 1564851) (lf 1958125) (lf 85770229252124)) (node (lf 10134659219) (lf 44535120453641) (lf 3506487) (lf 95663954591790)) (node (lf 1351717) (lf 5839151123) (lf 3473789) (lf 117656200675414)) (node (lf 131403384971407) (lf 8523604055) (lf 116554675683395) (lf 1130511269750145062)))) (node (node (node (node (lf 1597587) (lf 16845176888) (lf 1597587) (lf 1597587)) (lf 16308953267) (lf 7315693637) (lf 774698307187736592)) (node (node (lf 81000834017446539126980612) (lf 129750291808304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4228309039) (lf 1040507) (lf 11275075648)) (node (lf 12282159251) (lf 1679437) (lf 3375445) (lf 918834384642506806)) (node (lf 10847144907794593103878) (lf 12618104422856248672326) (lf 13087604800) (lf 137997836943368))) (node (node (node (lf 11074183301) (lf 1130534361642156102) (lf 11074183301) (lf 11074183301)) (lf 1499191) (lf 15503777959) (lf 954842292282884112)) (node (node (lf 7527046286980775231620) (lf 129750291808360) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1613893) (lf 3449251) (lf 11275305056)) (node (lf 1286173) (lf 8117504253868195217548) (lf 3162467) (lf 963882476215304256)) (node (lf 11342758024) (lf 104576584825608356753915930) (lf 107214061436974) (lf 137998105493516))) (node (node (node (lf 13355786375) (lf 138004547944556) (lf 13355786375) (lf 13355786375)) (lf 4362543159) (lf 15906726061) (lf 900805692213428252)) (node (lf 3288473609) (lf 98531217821732469624815622) (lf 3326247) (lf 94566322274348)) (node (lf 794653) (lf 5436448841) (lf 3178869) (lf 109959485063240)) (node (lf 846771849111306380) (lf 8389369941) (lf 13087014976) (lf 137998642364436))) (node (node (node (lf 7379454313395251101828) (lf 1062924286769856520) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 2056371) (lf 15973843152) (lf 819750800967778350)) (node (lf 3557007381) (lf 57729259970569) (lf 3375425) (lf 918829987938271278)) (node (lf 99517413531813) (lf 14430134419) (lf 3383707) (lf 138002668584987)) (node (lf 1071952929991475342) (lf 843877) (lf 117660831432790) (lf 1130533259983028262))))) (node (node (node (node (node (lf 548871) (lf 138001863180336) (lf 548871) (lf 548871)) (lf 26941189365777) (lf 1925351) (lf 702640711002193936)) (node (node (lf 9597722763) (lf 1062930883705405460) (lf 9597722763) (lf 9597722763)) (lf 4362575917) (lf 68727329169461) (lf 95668786937902)) (node (lf 117110136283283) (lf 14027399367) (lf 3293509) (lf 819754094670823476)) (node (lf 125905424130181) (lf 64327135043605) (lf 3539327) (lf 1130481580922486792))) (node (node (node (lf 2483134469) (lf 891820483057057819) (lf 2483134469) (lf 2483134469)) (lf 93089501971846011145191444) (lf 1892455) (lf 819734301314039824)) (node (node (lf 86321394720901) (lf 130849266532408) (lf 86321394720901) (lf 86321394720901)) (lf 1564847) (lf 14020088513050675216444) (lf 109962437853256)) (node (lf 963870385950048390) (lf 59929625468997) (lf 3424599) (lf 918834385984782390)) (node (lf 127005338443943) (lf 14430134423) (lf 11275624544) (lf 1130481581190922252))) (node (node (node (lf 1543577607) (lf 1130534362313244752) (lf 1543577607) (lf 1543577607)) (lf 65424633159703) (lf 197919140266056) (lf 900812294920405020)) (node (lf 9731956871) (lf 97926681115941660810297348) (lf 3293449) (lf 7527082324569524437036)) (node (lf 120956816359564) (lf 5436432455) (lf 3211625) (lf 116554675683392)) (node (lf 11611234443) (lf 1827027) (lf 100062001127478) (lf 1130517865209397262))) (node (node (node (lf 13355901063) (lf 74773770403848) (lf 13355901063) (lf 13355901063)) (lf 417835) (lf 8523735147) (lf 85770228989980)) (node (lf 114908697043081) (lf 8486466154191170060422) (lf 3178801) (lf 7379517380278345973806)) (node (lf 319523) (lf 53331750395977) (lf 3449251) (lf 963882476886474828)) (node (lf 1433647) (lf 14832738461) (lf 13087260736) (lf 1130512368188047382)))) (node (node (node (node (lf 1204357) (lf 129749620228123) (lf 1204357) (lf 1204357)) (lf 1369129474381430800) (lf 8929278100447367282850) (lf 92368640933904)) (node (node (lf 909820592747806859) (lf 1062939679932645412) (lf 909820592747806859) (lf 909820592747806859)) (lf 8389107741) (lf 69826975260759) (lf 900819992307105846)) (node (lf 117110136283269) (lf 13490495625) (lf 3391821) (lf 98964502741044)) (node (lf 8412526040113757855906) (lf 12544308438262509764628) (lf 107212048171024) (lf 137997836484616))) (node (node (node (lf 4630814725) (lf 1130533261996294212) (lf 4630814725) (lf 4630814725)) (lf 103915996881045) (lf 7047274535) (lf 954842291477413904)) (node (node (lf 112711552868493) (lf 8707755023276515573828) (lf 112711552868493) (lf 112711552868493)) (lf 581699) (lf 69826975227967) (lf 112161461108812)) (node (lf 3825393673) (lf 100344827939107644646129676) (lf 3440987) (lf 100064014630966)) (node (lf 127005875364007) (lf 14430150857) (lf 94562496806956) (lf 137998104985612))) (node (node (node (lf 4764852231) (lf 138004682096744) (lf 4764852231) (lf 4764852231)) (lf 93696104730989123407757334) (lf 16040943787) (lf 774704904257503260)) (node (lf 783705509597364358) (lf 8412634141899923931268) (lf 3244303) (lf 963864884029161516)) (node (lf 12751913102) (lf 7449747471) (lf 3342697) (lf 117656066375744)) (node (lf 1417261) (lf 2056395) (lf 112163272884288) (lf 1130534357884059662))) (node (node (node (lf 9740205138888510980100) (lf 74774575775752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1548467) (lf 16040943791) (lf 918820092333621276)) (node (lf 114358941237388) (lf 57729259987013) (lf 3424565) (lf 900815587818078254)) (node (lf 1368227) (lf 14027399313) (lf 3391869) (lf 116556554829908)) (node (lf 61026049777679) (lf 794719) (lf 112161125564492) (lf 137998776582166)))) (node (node (node (node (lf 1597575) (lf 138001863180344) (lf 1597575) (lf 1597575)) (lf 12148170899) (lf 7047258181) (lf 92368641425424)) (node (node (lf 42333143932933) (lf 107759119401008) (lf 42333143932933) (lf 42333143932933)) (lf 4362592311) (lf 13798700558169410289718) (lf 109962437656640)) (node (lf 954862087519248516) (lf 630859) (lf 3359055) (lf 98964368785460)) (node (lf 1368103) (lf 65426781003847) (lf 107212853477404) (lf 891787497707888648))) (node (node (node (lf 13221568645) (lf 1130517868967493702) (lf 13221568645) (lf 13221568645)) (lf 99517749035156) (lf 6912794663) (lf 79173293441040)) (node (node (lf 112711552966797) (lf 936857581124190278) (lf 112711552966797) (lf 112711552966797)) (lf 1630403) (lf 115457101795695841518534718) (lf 116559507849300)) (node (lf 466953) (lf 114912724033677) (lf 3440993) (lf 109959484866624)) (node (lf 92919941079177) (lf 14363033800) (lf 107213927219244) (lf 1130533258238197772))) (node (node (node (lf 9597689991) (lf 138004547928172) (lf 9597689991) (lf 9597689991)) (lf 855784546461073558) (lf 68726792233005) (lf 810733701276532764)) (node (lf 3288473615) (lf 5839069255) (lf 3227943) (lf 918828888426643500)) (node (lf 122058542596238) (lf 12322920488879407054862) (lf 3162479) (lf 8456732736)) (node (lf 90673421238059478307651596) (lf 6510321741) (lf 117660831105088) (lf 137998642249748))) (node (node (node (lf 110512261177481) (lf 7674737322161552801800) (lf 110512261177481) (lf 110512261177481)) (lf 1564843) (lf 16040960209) (lf 85770363469852)) (node (lf 12013723795) (lf 57729259986953) (lf 3277113) (lf 95665833639982)) (node (lf 10773348927599370608674) (lf 14430150867) (lf 3506557) (lf 8456732768)) (node (lf 131403384938639) (lf 1040479) (lf 116561319559252) (lf 1130512369261789222)))) (node (node (node (node (lf 7158066364012550996100) (lf 138004547862584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1482805) (lf 7852564549) (lf 783705504295010320)) (node (node (lf 86321394720907) (lf 891820483057057848) (lf 86321394720907) (lf 86321394720907)) (lf 8523341879) (lf 2056435) (lf 11275305024)) (node (lf 14429642899) (lf 59928551710789) (lf 3391829) (lf 100062001102902)) (node (lf 10847144912192639614982) (lf 12617996332616565440534) (lf 109962437656611) (lf 1130533257969762312))) (node (node (node (lf 13221666949) (lf 138001997791302) (lf 13221666949) (lf 13221666949)) (lf 31339772698647) (lf 1621353597059760200) (lf 963849491537641488)) (node (node (lf 1171471) (lf 1071986461606002796) (lf 1171471) (lf 1171471)) (lf 46734412161093) (lf 3482023) (lf 11275321440)) (node (lf 85837127663780156267462668) (lf 8707800064226900869260) (lf 3195235) (lf 112156629106752)) (node (lf 11342741640) (lf 1827037) (lf 98960543318068) (lf 1130494775464869902))) (node (node (node (lf 10134610055) (lf 138004682145902) (lf 10134610055) (lf 10134610055)) (lf 4362543157) (lf 15906676909) (lf 918820090991345692)) (node (lf 44533509398537) (lf 127008023060679) (lf 3457325) (lf 94566456492076)) (node (lf 532497) (lf 6510223437) (lf 3195253) (lf 109959619280968)) (node (lf 1062952877763674276) (lf 8389369933) (lf 8322048064) (lf 1130494776001740822))) (node (node (node (lf 900812293645844612) (lf 1062926485793112076) (lf 900812293645844612) (lf 900812293645844612)) (lf 2056363) (lf 7986913395) (lf 900815594260594734)) (node (lf 5704491029) (lf 57729796874249) (lf 3408193) (lf 954858784957300782)) (node (lf 95119098552453) (lf 1744981) (lf 3408255) (lf 16845176859)) (node (lf 1071961176664260750) (lf 942187) (lf 8322285635) (lf 1130534359494672422))))))
set_option maxRecDepth 524288 in
private def p15797 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x103a4c2c3210441260e138814a91db23b42b8498180a225924bbc547087d25762a683fc92b308f40934955820e03e22b8c0290ae1250e20f897c92770e441684449842e03e2223c21b01f10ff622483fd088d24ae02e8904925315f420b802d0a8e23d44be48e3809a25da46cc42f033915f620b84428ae30c8c110456b882a11222b3c09f003d159621d81b08ab7105c4a2455988261102173c43d05cd030e02680c2870710bc1c14385885e0e122a1c42f13010cde15a83368a8301544aa453b855e24ea08bc49b022d12ae1f388e282ef126c255416582ca05da0bdc16502f504fe09c813e85870ab416141a182ce06820ccc16703310b7615782dc833b059c0ce419b82ce066a29cc2a711b112de24e84b68967127425944b1893a12c2253c49b094d12a624d84a8896b127425a45318a7614e228ac53b0a29002629880088a1b14c428645138ab6144a277c56709dd12ee2b884ba8a1f15c4287452b8afa14aa278c57d09e114be2ac8564899715ac26544018a861002296c54108010ef629783bc8a5714ac1de44bb8a5a0ef2004c4bb0011243e02a895884770adc11d490b82da250a1bcc49f06f10b8e03382e29213019c48441cd82e207320d8c16f03610c6e15c831a832b05b40ca419382da064a0c7c16d031d06460b68190859b0ad416642d3856a0b4a173c2b705cd06360b6818c91970a3c46542cf856a0b3a47bc06911ed15a615a890a866f0cdc16741e5818a007a0cfc42f02ce249c0cf41e183c209c40f245098872240a26ac42d09aa243c4a244fb8842257226ec4fb09b913560b382af09aa14240cf82dd047a0e540934503854e05521c2c167122a07ac494438382ce07ac49542c7882a10fa162c02d055e151c2a2856b0ad2140c28482c5058e0b741c2838307e60c5c293c3bd0a4e0e824c0c935124f249c22241b582de06d40a7494b87ce252a4bfc47f092e15942ac854b0881147e2b8851e899f10bc267497d855a0b1a4bdc167033d25960b3842f12c925460b3895092f30ef4293c5270ace14ba4bbc42f12ad25d604483d092e7105c4b8c429088525be06c806e92db10544a2493f91d62512264c93f099125ae26e840109f6150a2a8c56b0aa1074e0e9841d0652258a273c4e70419083e0b3820e89f300cc03f426b8afa13e4135495782ce255a4b4c03300f523ce0b788f285a30ad4168496787ca051a107c19d041e139e27384d492cb08fc0cf495d856a00ec4ae493582ce24d24b1c44b08b5258604380d1019d257e0f380ce92ab0abc123893b12b22554286495d86720b3a29fc56b0a7e10020d9c16f036515862b48560926b10d449a495b855a009416344c5898a140a4acc167086e067a4abc1e90339153e2a784dc92ab14c426d43a9882611121d3c3a9074e0f424a9c445123615124a8c1eb0339253e034890085cb091c172454f89f6153c220493b88660e6c16e44c78a62131a2b1c05900fd135e01880e1127500ae0b2802a85cb059c17244cf82ce09040cf8927088d030e0b381e9033a030c26b8563099d0b962178051033d08ee03182e4821f060c0878237847609bc11b48f380d223ca4a6c16d007206324a5c019014a23324a4c57509bf156c26f4947828e03d44664945885a11120f8c1c303e1250e2128194836b0a9415381b492830a8c12845198a1e15c428c48c783e21274463493f89f6153a49ec0f5022924ee04380ba89070414241493984961604279c56709e5120e1f281488227058408940b9810e02e21bcc3790905157e2b5855e926f05c40e3801e926b09040cf4933855e015416e4931842a0a02497c16f0876103a261c53d098513162b584c4925b1524274c56309d124ae2218929833a249e29e854489cf15a4273492585fe0bcc3cc43898712248e2b985218ace1482490c2b5061e00dc168491f85320aaa48ec2ad0589246e2b4850882f305940bc491980b201ea110c2ad082e0be4162402b84421064015817a82b303d40884117851a115c254411382b2057c33240838226003c08b40818106002c04049178af614ca484c2b712112456214844692270f8c1a04911842a094a487c5690a89243607a812689ef156427b42e3856e0b8a2abc5690aad242e2128041059d141e298850689a715ac26942e387560c1c171490987560c1c173490786521a82482c2b705c5240e15b82e492030adc48048c988ca07fa28dc8c90a35240621e82e491ff05bc0da48fd8632023a47dc10b020a007a47cc1c503fd0ba615b82e891ef05bc21e81b4899b158c26645178afa145a2a9c5630aa523d62b5850291e710f40d945238afa148a25fc4bf0a3523c62b785348a5314ec29444bd897a149a477c5290a7613d205bc3e7016d001e0038001082e0b14476c44511d7140c2b5854691d313bc2b3857291cf15ec2b648e5819603d4066801e91c702cc0a548e182e205cc14048df838a078a465c49b119513462b884d091bb233c15548db82fa0a440ee48d9819a0552276c57109d9235e15c82bb07a123561b8838c91a70dc41d048d1838a0a4414048cf8ade13fa466c14b028e0a4c08a48cb87c2129a29ec56909a914062c382ab0983130428044b9897214f420048c7918e12d2464c55b0b05231e2c184e58ab61392271c57d09c515be2b8856e8af715f42bd48c5880215142b4853c816f02dc461c2950295) (q (ReplayFast.packedGroup 6 0x65c0fe49e382fa07824f0c46103c1277e0c1823091770fdc45d417382e6145249dc3bf127527760be81b8939b085c46849c3819a270a444c96911122732458c109116126361b4898c93b7062405c49d182aa021c4e849d98206042400f42c985920cfa4e6c3df08ae27324ebc29104f608b40ee41cb84f609c40e549d584f609c411949c38196007a2d9c5b30b6e103a28ac217003d13864e38746812b081c0e1828d07be115c04a89c309c214544ae41a5834a03340fe410d87ce0a4c08684ab029214e44a589d38206007a0e5c8e103960a02105c20904161b1210cc219050127460a9815500be033a169c03b05a5134e00c812682cb151c2698164939f082434249c187ca27024e6c09512bb0d844ae49c388ae270a4e5c2a50501272626f8200938f0a4c08649c5890a14fa4e1c09503ad262610a898892af0a4c0a4418b8522062c0e281de88df11bc238840e929700344a54445882a11120bbc28b02ed248e1fb8922809b01344ab4891853e2242493c05d124d250e1ee89428a9f00b42a74883852a220a086c3e5021910c601f84308a77014c29d496580822592173c06905cd242e020890a938305240a5808711f526fe085814c9283068c4a0489187ea2242480c27704da077a43fc2a310fd22a6148817d115224024dec27704da11840f149bb87ce052a131c0ab052a05f446d81bf04f601c403a8231020624da127c17d037d09361278263049911b6225846c91b3012446c4927861226ca486c05912190676493819c833f08fc0cf49b980920e0a4dbc31d066b105c48e430186020cd2478c8f109510cd619a8568936b00e421181db032126ce073803100f926c61f0828f095100de034803689cf07ac27381b4935f09ac29949ad85de156a0bbc10102ed23b621682f311d926ae02a83829353012c16e444d889a24ba222c42b0889269e210830d066a0b3a42dc2f911d9034e2038462813b0c1c2844085810a034c04e45558096104c17b885a8a0f1554283891c934b13a44d1c2a9042126860f680d30419267e03b8312811b0f94046808707a209cc0a54997823e048c00f4923838603044914125854a0fe40928152932b0fb41f887509247081c463c2a108d6231a45bc2a50242053a458c0b3029921ee458887b05e222da0bbc3dd090e05dc49188d484030a1c102899483fb080413b81fc822f0f5c2bb8116932b070c0eb4991815a051a4a8c9510ae5263e2118190831f108c0c7496987be045a4afc4871171257618b832c92a314841c64949835a250222ec45f08ba103a259c29b096525162c2853106be0fea4a1c28b090e129a1d0c88b074124fe10a823492770f241a041a983520942495c2ab119e12a2490c3170952222419548b9851622e4253490586f603e2480c17d046523a605581448aef15dc29883fa9183118405781e283ab25240ea48bf87ee0c5c45a48bd82ea077245dc46b096922e64748228916b12d428d8356915309ec0ef410d821a052244ec2d70749224624984b2911f00d403f488b8a521612444c5150aed220e055814a831b00f40c6487f834607e243ec0671209217601a819083ef01840fb485b80de131c2a6894490b3018c284456587660ba22a7c38712851356030856485a3109416844c387560ba2227c4c700dd10c6181893a877b008c1994345884a01041694337860e240a199c33100dd073622781cc8663131c4ae42d180820b42111c3010445009e013887d026e22a2162c425061a088e01d8336841f0e5417441b5886225420d8c21504a905e6261819c806f10f40d840279152009c45e402f80a208fc4bd4027913a009c448842f005e22e402e830b02f211042a2853d006e0144445817b875624aa0bcc415118100de217819d03d62642017c027112210bc02a802f116a0c3c4608415006e0bcc45d81790a9e0d120bcc89d01a2083a01bc8c1082a009c4488055033e08fc445805909aa03d40998888805f009c4488055085e216442d841705de25140cf823f11160b1402c84d501ea2222013c8bd004e0bac1858311061e22e445d88b5127e21fc216805b06960d3445f888302f215940db888e804f00bc0db888f004e088c460402b8a420ef2013c8bd005e06dc447841900b600ac0138888805700bc0db888f117a106402d802b09a6151c01b8441085a265201bc427088100be45e805b09f2222401b802f00fd00de11288c0805f00dc01a88b5111e105c02d802f12be05ea013c02702f7240445c402780b6223c45e895f12d200cc42e802f116a0e4449082cd0806009c17988bb01ca0cc419983b7074e06d2013c9450a8e134c0bd8027131e21fa017c02f05de265c0bd495f85d60c2c18788b9116a2514017895f0a8d24b6106892d07f92676201890293370a4446f420f81ca220c154820e931f0384073898f11052666284847c932f134c2a38944841f01340f4842f041d265648188b8932710940c94965884a06421a2c34512ca016444549918a1222fa4c7c34d1175257e269817a89af151c2204345806e01ea0bcc02f0832110c2a388f509a624740bc831d039e135a19fc33f07860d124acc53d12be243c00c895892bf10dc02a853d12be06724c6c46108f924fe20b893f0ae107de0fb898b887623fa0f2c0f503c915960fb856493130a9412a49878a8e23d41b0822091db105c47641cb8396) (ReplayFast.packedGroup 6 0x214a028c81d006a09e413e825300a102ee072815480a31fec41c890f09b213dc40682a904c204cc10f87d7121a03d41d88114809f1fa4096881c809b20340db87fb005e0bac0bd804d03d607a442788590f9101363fd881d0fd208fc13e827904a20bac13f804f10b207ec026404f8ff620743f4823f04fa09e4128827f03f20136406881d05521b92017c04f005e014441c402f809e083c29e881d036e1fec406802f0fd2015421b890f009a076a028c1b7009e2034107853d103a1fec017817b0fd100be2508051005e08fc0da8427033214bc427404f809e01ee1e5827902a5013e0db83fd0a8e23d40278427085e01ec518404f836e083c21a853d009e02ec471897b03b708f4107891b04e60f140ed88250f8205ec40c8507072a124c4868149114201dc39c815b0cd9076e107853d123624d40bd88410a0e0e5448681330fb902ee02781b7041e246c13c827d02f61fdc16e839504a606dc48687d10fe60ff42a3855f11ea00d44018013044a01dc18783110fea1fe40168571130a0cd43d587fd063a076c05d4225844a1fd42a78800844b0b441bf8801082a11fc112848c8a830eac43e407b84fa09e40db8253060a1fd4400854f0fa20eac486404f836e083c21a853d006a05b40bd807b0a821fdc02787be8a83238c02a87c480f7150403d81e70dce01540cd824110811b9e03d854104fa09e412981330fa2243406483b3123101ee2a0827d04f2094c15486e700b204cc3e8890d0e36172c03d80c5132d1c6e1e58279078a01dc1d789d1128e0562373c0551082090438d81330fa60ecc4864541903201543f9450d887211ca21ac53d0fe220144c087e1102a0904487880902f70c2c0bd420f8a8a083c1fe880c841f15140db827904fa0ff440e87fb041e20e402a84350a8224d412987e909b614342838395121a1f5c099881c886b15141fe8852860b128424f816d056a1094207420f90a606dc182882d055a0adc3fd881d0942127c13c827d02da10d412082530dce103c2088423109a214423f8a1b109e083c297c1e708e5083e3fd8241086a01740cd84d90a5e083c24b4a1b83d6112c50d46e78ff6090413f8279087207ec42781eb06161b9a182c2b70ff62074250827f093e09e413e816d084a0c14207885304a610e412081fb109e07ac373456b856e128424f816d0ad6103c21384390afa24544184a3390aa25cc417456b88460b1c217856b10010b1e1d482c710ad28c6216842f0fed1f3e51887c50f7e26ac3e74a318a7a238c3ff83530fed0bc641c882d05e21e72517c417082a20ca0cec42f03392396153815311ca05524d9c3111365285e02c84f893d702b419f4959804625ba499c04900dd141e21b893283a70ca4014850703a525461098a169177096415548979286121c4a84895912e0bf417b8894914b0a8445d48a180be25620f2c05f03c90d9e2e785e106ce16c244dc26d04a9182e1c889ea867310f420742d386720b4a06ac0d503da182a435c86905de21aa44bc89705e2226a433c8a105e22292432c16102c6183a431c86710c60bbc4324a2d8092133a2c5c16102c6162a4edc29103be276c0f1421786f6085a515c9d9029128a6211846292ab0fc408b42cd80760b323a4c3d907aa1d2201dc293021200ec0a24173852605cc11a823302da2762054c0a9003d085e10b895490bb108c42e40d38806034a210c07701e10b4e21082d280fb017401a807c944f058c089815d0c0d27d602f806113e90d9e1b3811691c30f641eb87408a2b0a4c47085150501289605689ba8ecb15bc4b44555804603642aa460d87b20f5c1ea876489a7097430640138026134a4a6c3e51105063e4b2818f129a0cfa511c94d031a0512510c6930d1a096434e4a1f806a01e21abc3f701820d5a280c5011121233e467891e917311ac45c49bf87ca0a5405889be88b70a7c22d4a1d807a07724a0c21b1281286e0b3896b0335280e14484a886af11ac1ab4939801a006408a424b84b6092a45cc29f08b6124c08d89388aa7121c1ee81011171116e1fa8a02871f0afc1c743618aa6116a0b7c16d02de06e21abc31706c20d5a50cc17f016a078250bc11b1421285610d825494270a5c14d872e83eb21fc13d8940839b07d40e64a11853e124c49c889085930da416449938082264a507c00f002a01e2506c03d02b1075e14381d69417056411a4a09846a00f411949e793ce1a7247ec1c9014a23f2444c8890e7d281e03281fc82e305c40b781fa940b069c0fe4a03892612da500c35b08f927fe090811d003d06ce0d9806503f1086624f8218836707fc0fc843b0365073604581cc91630f9c14988b093bf0a4c08489de93a7271c14983e70956252c4e989568bdf17bc2f9801e93fb0fd44fdc49311220dc408d83a093970a4c0848237007205120d4c2a50351082e10a89ca8413082c10486f493f30eec19549f7837206fc02d88fe8413082410386d093d70f8c19d48b587ee22d22a9c5530a91273e4e7869c83130a440c489ea90ef0bbc43b49f5842a09424f9c15300be05524f8c291021202c40a249ef8ada15ec448422d845a0a024f6c059024d0936279824c9317016c0d948d180b6262a0d4c1210351117e15388d08317117c0c549eb81620772192c3df064a12a24f4c11b09260932091c12302a1279e12e86928463085c07a823093cb))) (q (q (ReplayFast.packedGroup 6 0x203413f82790f9207fc06a42038d560dbc188861901ba1e720b5c169082e10cc1578043005e15f42a385450a9a246c263853b02d61f8c0da8791009600944d4806f02c21afc247847b08f2207c41085a5089614fa0b5c043005e05ac355836f0c32058435f416b8866010c2be8545123614ec0b584ad048e0d6c157847b026e080a123c02f079609e411fc1b502a5080e021857d0a8e105c01784990ef21e7c04e87a282d700bc23c87ed036a04dc3d04169905a1dec219835b055e010c017849908f611e4417883108260ea42a38545123614ec3f281b50f2a26a41cc8833013b112c23f853f02d205ac2d685a50b5612bc04e41db80aa150a0dac0350622158a04ec4a3094a26bc1fd4063805e0f3c1e2833d136a0cea021c09d00c6010c17582f10f3a0b441c881310fad06860178273079609e41e2816d032a052405b814b095602945118191020610144f9801e832b044c513863302b6182204ec04300c6249404e82f705de1e540ed879a813b010c0318925013a1e6205dc05902ad018e031805900ae09e41e5815680c70bac208404385d6010c031802f0671010e02180bb105a03d60b6842503021fec017819512c902ee02182eb05fe03d416a802f02da06844b2842513260c142b482d1039e060410f842708720c741bf80bb036a211c430885f08fe12342ae853d03df0b9417187ec836b0c142138441009215a418e802f12ca073c2a385450aa214f44b182d5036a0c0401382e505c61faa05dc0bb0ffe112c1b08558834300bc415883303421fd4479806905ce08f42848395106220d4214897e834310bc02484410a8a14f44bd82e30fca091c41a40f585aa08fc51740638f3a018c20a87a280c7010c3ca87a50f3a0bac168837f060a109c0178993043e1e8c23f848d0abe135a021c2b7094209fc24f827904fa05b415680f5082e0bf42008181081e109c21c84310086019c031805d05c21e2c12b82030f0e1e343d287a1048e07bc0b386e90dda0684233848f12d510c607a82fd02da10040c082eb05f210443c6849f09420adc20784390f4a1e6c017827904fa0b8c3c58257048e05ee3d0878d04fe09e40fd817b0f1d1046017888e880303d417e82eb0477108c2018417055a08ec4ce804300ce01a402e878b0f1a1e7c3d18787085e083c3d0844b03de1e940b3847f048e100426e81a086a700bc03f40f5805e03d43ce82eb06730174447433784fe0f3c13e83cd01ca039c047801f09f2158c07c40f585f603d4421417b83d619f207ac2e306a6207203dc25511e500be0bd807b05d6253c03d80f5005e1e6441c82ff013b0bf441b81db105101ee07a809d00f604dc40c42c5934a152203dc17b087a01a4261807a835723ac2a74187804a26120c0c4a1093e0adc19c409d81ea05ec01784a1079e127c1e2816d0f3a1e443cc82b7087a01a4182840f0f2a10442118181030a0ab43cf87a307fa151c47a855f030e1e8404e879b067626141908003058606ac0d3826188561e920d5c3ff0356122c12f87408357121c22a86c6834f15444e28458830f119419b847c81eb10c401782c50f3a10b42648795082e254c0b6849f094203d4017817b058a1e7421884c90f2a1e940c381a7081e26b42a584f70f1e1e4415485e10bae172c2f383b5072e124c2ee85d304c20f6424441a78f2a26b42a28417085a1e3c3c882af034e06ac21d87a1055211a2244c133112d11a624484d90bc61c8c37c849108d212e226cc49308d61b92244c75108d61bca0c3c78f0f22128424f8187081e069c154892f0f420ecc377846b0e71061e3c7879105520ecc2e540f5805e0b143ce84c90f2a105c218842d055e108c0c381850f3e1e8c163854701ea1e2c29d87a481eb23d42a787890abe03d43d2811508fe0dfc24482c312fa114c001853e899305ec01782c50942127c15a8425125e1e840ed834b0f35076e139827d061a076a167c2cf05a110c601782c50f3a0b54139827d05d60bbc49287950f36076e0ed82d0859f0e4411a41db872208d40ed42c5858a0b3a1a9c12f0fd10b3e09b881c858b04dc0bd82cf0942127c21282b5125e010440288210696206c16289a70f5e155440f42cf86a6208c1a982f7085a126421880250f0204d44d685470a8a23d448d82cf066a26a41ed8371071a0c5c1f9802a886f26b421ac8eb059d10c6419835386a604dc40b435385ee012c012896d0a9a131c037813701ba2012167c41705fa256a0dac80b11c606d416741db83b6242a167c847106e21643e341db808209fc13981da847f104c20a885710920c0441f422589421432111c443099224ca107c4a104fe09e421c885903f211ca0edc2c5134e078a0ccc7fb0092203413f827903f6213c0da835309b61f24263805f12b201bc4b087b4832b073c18284250092203421c884f032a1ed4111884301be139a0cac3050872213c0e78049101a0364273417b805e06f2096c329123902ee3fc87f50fee0c043fe40518092150a027c049056e128424f816d060a103c208804f10a6067c3f7404f90a60bf441a404d884a10c2017c07b005e0bac2a0802f009a0bac01a805105a224641c8804e80a30bac05d8051123102ee05d82f305f220a205dc83705de20aa028c3cb04f202ea027c2eb006a09fc139827d084a0b3c11a88c1032901360db881d0ff6013402780510482) (ReplayFast.packedGroup 6 0x127c0b682b7005a20b442689b508461ed40c0840f101a00a43fd84270872213c0f580b90f3a00d402e8309066e01f205cc0d9009205e4499402d805a021e1838083929e083a016c087005a02e4408808311d6008205cc043005e02e442a89b510ba01cc3dc87a106d20db406c86108173010c01789730a8e23d401080b9004a00a43cf89270f6d02e60108417008600bc4be80b90322100c1838909103e08ec09787ea8173010c0178273078a00f401c87d9029a0c1c07f86468043010c017898f00e600844db4087808600bc13f827902da20bc4188807084606043fa81fb03d60e1433f804906121e52016c04302da00b45198423030215aa041c417008625c4409402d805a11ec408402d8a8a14f40b6802d10aa108c0c087ff03de2182016c5450a7a00b4029c307129d00b6017827f04e611ec0f187fd124e07ac46c879e800f00ac021802f04fe127c13c816d106e20ac15b8843005a001c422842308ba0604405842708721fe40fd884b108e07ac4b986870cfe151416f853d0d06124c0cd400788a211f4016802b106e10e442181cf008600bc1fe85451016001c21787f9006e13540f387c701ae24b2003c81b108621244158417055a212c23f805311e61fe40b38543048212e400384530d29014e13c827d04a6095403484c2805b210c0318043005e014c3d98073108a2124415841706520ab401686b080e712845144053805620dc421802f109226d4422882b082e0ab43be80630086126440d802d0d521b04358830b076a0c7c19383b30f361af435b86bb07e204bc1c08979073d00b6425844508fe10ac2a2802d0cf2166422984b8805b115422b85a1097100ae043802b1056014c41784750059014e0158835005620b4209842d0086021c41584430a8a018c017807300a61fd426a834d0f8501ce48d853d055e059c48785070922124c25c86c108a61aca029c82b005b0d2c418402b80a600ac01680fb010e018c021802f078a0f341c98083085a01cc4c288eb0ab5020e421885106420e1c35640538056021c0218053108610b4039c929070e2122029c02b010e018c02980730106213404ec02f136a1ed2041c0fb005e09cc1e280910646053435680ff0c9101ce015804311da26b40d580ce80a7021c0318043005e020c017804306be0ed4353402b810e018c021802f0056014c0398323010501ce029802f013a00ac0438063008602e4067837f01760ed403940bb81761e7c21b884c8177010c01789b50f0a02ec3da40cf805e215c4da87ba81730c840414053810e210c04e808700a600aa041c3b50d41014e1bf8053108a10b40178849083e00f402183cb04f2110c2a388f512b6020c3cd87b3017203840aa40539092010c029879b017710d44b6402b810e010c01580bb0f36012c01280cf0f66210c4d6854d098e25bc40540cf805e021c424841f00c6010c4da884505aa0abc4218313085a1a8c2cf86a90d42110c2428453118902ee015809d010e202c043806300a600bc01e80431086206c422842d058e152427480b901a20aa434f869908ae084205cc3cb04f202ea041c0290259014e0178849083e217440581cf1036210c0298475108d014e216804308861524274802f13561fe402d8a1f01a2268a015c09d00560c8c190802f0086014c35182c100e6020c3da8785009626b42a68987089d020e01789b5103e04dc3cf4073805e0f2c13c8a1702a5014e1908323005e00f404382d500860c4c041807302b2044450780cf0f5e1eec3da87a9083e014c0cf834b01721eac26a87b8819f00bc4da80e1069a1f32039c02f007a0f2c13c8073017701e402b80ba81730d343d34073805e00f41e28073080a220c0c84083807a00bc1e2818d010604544418a0e8057021c031802f0d5a02740438063005e1ac402186a1007a0b5401584870d161abc0ae864906261abc2d1807306ca184a039c273078a01cc0b9809f029500ae017808700c61ac41ee804309321e04428842d0056215c4da885b0f7500ae20b842d0886151c2a288f5123626140008349068e0b741b8802b11a9027604e83c5079a0e4a04ec08700c61f5404e808705aa010c017827304fa1f6c11a80b9032600d4189409d805e09cc1e2827d079a108c11a87d90fb60e4c19086ad0d62121c345408782920c4404e80d5082a021c02184990f0620d441287a5135a151c2a288f51236033a0a4c08706b6010c01786a90d561a9c1ec83f107f614cc2bd84b30d2d03560438852813b21445178087008600bc24c83cb04f202742a3854511ea246c41187811066033c11f87a2819f10b4012895b025e26a448e837107e60c5c1ed8526813b10b404e40b98d521a8c2438688813b010c21f408782d2010c017816d02d6203405c81b50f3a027423d8479010e21344278039083a074c3da409d88f205ac0178169017206d43ce8043079e0f140b6809d007211ec3da8343120e213204ec84f101a11ec4268203095a02e440e877f06b6126404386a90d4e0f641fd8533013a12b41cb83510a55027635486a707b20fec29a851f0b3e112c20e8433055e26a428588f50a7e02744ad8481026a0e3205cc81d05aa0f2c13c827d079a1fa41d682550736090c348408786de203423d884d109e10740e987b506d2035405c8087004a09cc1e583c503320194067814911ca21942d440d5909e)) (q (ReplayFast.packedGroup 6 0x161b7800480570a2c46e89428053180422b85b6804f0fbc1af8116804b245c1fd40238b9e0afc2e9402185fa21da003c40b0812101420685b313c6170a002c2b7056a267a001c89510c500060178001132609cc13e8003061a0b3a001c0031086000c42484150006206c0008305005e264c4b2804304e609f411a804d072220dc1688345000a211c21d87f903b6212a002c4651319000e0018001061e00042b48003005e259413f827311820202001c00500020c14212802f04f209f40b680030f321e440c084390f1a094c3d2824102f5000e002802f000225940e78305084a0ad402184a1093e00a4001843d125e20e44048819107a0b1448a4003800a000400180f51071000e01480050006010c0178007136a008440c87f70092133c4204021805200041828427005e25940e78041008609e413e816d0872094c0108023004a2014410802d0fe5009615a80250fe21ffc1fe892d0a9207b427487bf042204bc09a84d30fbe07943e840258092133c40a84e710c1001e017800112ca073c182883b10221ff421c804909ce2152002c0250052012c000800709420ad424f8425125e000c021802f000a0d2c42a89b5077a1ee2012c4a100020ad424f8425004a001e0008027000600bc4b2884d08c2001c2b44029800600bc06f80db102226d43d64027800600bc02180290096009c3fe87f1136a037c0118332804f012c0018043004e00ac40a84cf100900ae02180df005624ca013c043005e008c4da8027099e207a015c0430661008e0218023004100a6021878d0f4a01542678790804b24bc1a587a080431ed43d587bd145a1eba001c001000611441ad802f12ca0f3c1e283b5068a0d0405781a0800f0ed41a240058696213a001c00104e60b44017899304fa0f3c228835b0ad2182c11a40018006000421e80690aca253a000c0070006000400280430042104c01288070fea012401b838303ce08944184025800a001c0218001000600840c388f50a8e15aa010c82d101a1fec012841d0642037c010891c800f00040028043005620bc4268025082e001c3fe8811085e037c11140078056001c42a8857000220bc012884d000a010c01784d510221f3406f804500de131c2a68028800f001c015c02b00060adc000800506b6018c021802f093e05b44da842300e611740c08439008e0c8c3da87b90f5a1eac20b89b8808f05b4001842303020004021882d00a2201c3fa8049070900ae001800506b6018c017827f04f205b4015882f00a2108c2328181100e07ec02387f48057000c15b8001000a0d6c0318043093e05b4012802b109a108c039845d013a0604406842708721fec427802d83d602e2015c001004a000c0028043082e088447a8547005625c4029402b8086215c014c445004d00060008003805600bc0028829107200a441d880906420d6c0318003103100a60158829082e00141ad8063008600bc4da80730f6220240e78029064615c428288f5099a151c04287c5005a13544b8883c805b28c442d4001800a00bc000804f005a1e7c3ca89b500a61e14214885a80a70adc002802f0942127c0b689b50846103c213843910b61ee2028c2b70942127c0b6882f1062108c21c840e809f000415b800506b6018c01784a104fe127c13c816d109a20b44da84230f6a0604207880d06461fec21c884f03f6011e0f5868080030004016c035005e0174185807e80070aa434c4001805a0014021802f0f3a1e843ca8413055a0c843d180470752151c2a288f50ac2261416180030002069c1ff804f0f1a06740f38224809f10e44798069047a0ba41ca84970f49011e130879c805b1144003c46514020016002802b1072001c002880d005a213c021802f04fe09e402987fb03f607ac183867e805b021c0034005805a001c002802b008e091c3cc4047808e021c3d04005805a001c002802b08f220f201bc049033900160168007000a104c1838083060e010c017827904fa208401b890900f609443f687ff0d1e090c0274037887a1ffc0288860805b001c0028413008600bc2258429005a00dc03c88070f1e2014156807d025e1f8418383ab0d56167c352853f091e205203ec4290826010c4bb40798056202201bc02b008e2022016c007005a00dc023c03500ba0c241a94037800e00b421480050826010c01b87950886151429e804700a61fd2023c1eb11b100de00380050086104c0e9802d006e1e143d7812f05c61ea201bc04312e615142ab8007005a10a4002802f04fe09e4023803708da0c1c03e403783ce07ac01b878c808f00bc0218007000a25cc2a484e90a8e23d4012833508ca00b42a684c7008e037403c407d88ca11ac4a781fb0cfd01e630b861908ae11ac106404784fe09e406880e3126601bc0ff8045006e1efa016c00508ca104c01580431052074c3d889730a8a1534263802d0f32009402380d101c601bc02287c4808f00bc40c82a901ba183a016c0050826010c01789b300ae016c3e74005805600b4414883b005e26d43d88839101211dc41e80050f3221740e78035008625cc2a484e913421f1402b80e500f1001601789b50f6220e4404804301b200144b98477107900862628932800b105c01789b50f6200a402185470a9a23d426584c7004225f403781cf06fe0014023809b0fce04f407f8a0d0fa500b6021802f0942) (ReplayFast.packedGroup 6 0x1ae06781a700d60e541bf806d030e0f742ff406d855a0abc413879306160eda035c1a700da0f6c035406d87ea0ab415982af025604c40c9839e80d7033c03585950be206ac036858d015a04ba0d5c0cf0be216542f583690342163451289eb0526170422881770bfd06860af85da819f069c1bf8395055a0abc0d081ab104e0edc18580cf0f2506ae1bf8395076e069c0d082af0352033e1ea82ad05660abc09581310326033a0d4c303061e1e5a0d0c3d5030f0fd424e82ad056606740c3851d0341069e30181630bc90686094838a833f0d941af8589005e17320cec2b3056212741fa852a830f0acc157818683370314039802e83330ab41598943090e0e220c3c1870a4a0e7a0c9c5250a3e0e2a0c8c21513be06a400f418d838a09bc10d81df11be00e400f418785620acc25d4181808a260c047417b8142054a0bcc21312bd05be06481fc82d705bc0b5404582de0112023c16f008d00160b78004815305bc05440a182de028204ec16f0139026e0b7809a810f05bc043408382de020a03ec16f00f901ee0b7807a80f305bc03c407382de01ca037c16f00dd007e0b7801e82e70efc0a9416f82de166c0b185a682e30a4c512416d851a25a422b81d480870f64021416b819a032c00f80a1128100d60de8035037103560a8814f077e03520b4c00f0016049a0b3c1e102b3264c19f414d86da27aa010c2f90041052612d8950802b003c00a408584ee0212002c2930009050e4e382cc810b09fc042413d815e2782028c29500a104de1098552826b03240fc412f86da03ca096c205005300a448f411189260436109824a81eb07fc0b8808681bf08544a440dd836e262a06dc49b07ba12ea06cc2a70192053a02ec205123d006602e8942802b006400a80ba808307140fc88df00820772014c02909f9035e0aa80d584da052a067c37107da0e7a002c005145502ee00281728173001428a40a9800a2762050c00513fd027600289d2813700140864087800a270a042c0050395020e00289c081030014131407d800a117203dc00508dd01e6002899680e7001447d406f800a0792034c005126d007e002801e80c7240c203831a80bb00a42b6404f88321102023c005014202a2022c005014e159a020c00508461132003c5210a21001600280070b1500a62bd88a48047032415388f8802f0fe400e4007802e0014014800705d60114023860d009e174c2f385cf00460fc41fd83670a6a0a5405580410a1e147c0a280fb07160eec195845111521672027c163000900a600383b1002e2534002804f008a058c1b3401780520012003c005005201741f78017000e018c1df83d3003a00940b185e7114a16e2031c029110600a400b800707de058c2e785b1022e178200bc36b002d01760b185ca800f058c00340558122014e147813e80a302ac0ee404f87e20fb42fe404d854211ac06088b480970bcc17f887080930f741b88101112d00a60b180288047008c2e5404786be0d8c2f440438aee250a01bc3f1096100a60ae8592803b0324281401785720ad400b401b800209fc13981de802f0f9c021401185ee21ca003c35f0b9d00162ee80490022007400d80170096170c149815f0b1e28942f78601138e17dc1ee8289000e00dc25385730a42001402340078c02012c2e1840b080a007400b8011056a006c00382a902be056c2c785970526271c51285f70bde00142f682bf076e049402684630052228a026c04b0b860a4c2048017110602ac1e2814513ae117c47f89dd0b51001e144804b0b860adc00b8011056a057c0ad858f0b2e0a4c4e385f707ba2894026804f00a2073c02985ed076e04942e4829704ba0aac27f856f09521144003807f0005014e0af858f000b00142d440518022007400d801702be163c0ad85970096170c1498a250bde271c2fb83dd093600dc2058405056a16dc231802912d215b42b985750a42144c02885ed101e226418b83810a560fcc1d985fa80a30adc15a82bf11660e2c45782f313f1013e008801d0036005c2f78037081610140a180ab08c600a4442404d8022007400d801702be163c0ad85970096170c1498a250bde0a24441814b0b6e00a4302809112d20a6c2ba857909be13040eb8201055607042de825d0b52032443f85c880970124300821f006e102c202801d002e004400d804b009a17dc2438115008200bc23185ef0052221a026c04b129a16dc1f2825f0c0a0a6c02683eb07f217ec4a885c9054a013c0a5827100a2229425a85bd01922322028c04b0c0215fc2b78969008a17ca027c5b70c02102c20282b7003a005c008801b012202b42f7846307be0c5c01489690ada15d42bd8513114a12d419685bd06960d3c0648880809b0f94302894d0b6e102c20488d704f2055406485bd08e611ac10288128097057c2c7404982b6165a023c38f0bd900b6016886710d9010600e8011052a0102022c2b9056a0f9c1b68043815a0cf2020c0ab129a04540a24037808200dc2c740418b5203ec02185c301fa04042cb80410bed010e2ee804300ee17b407d815b0b2e0a4c02285f3138e17dc15f81450be6102c20282b50156118c01481331145010e021859702b61772022c3e7015a0532021c2b5008617dc098813310d20e1c437404381f6010615a82bb07ca0e4a01bc15f0bb900be1f38990805b21ac17b82fd113d)))) (q (q (q (ReplayFast.packedGroup 6 0xa544f888c3028a00ec1e2810300d2082a0abc27b04e208d20a1c1570415009e0d089888037009c00d811582c218da00dc161003500d60d1803502d621fc0ab81f48037009c00d81ad035d006e0588027132a006c0c3407d927a285408a401b8162066c0b086350036188c07a81430c3d006e1eb81490516189c0d681430c3e006c1fd845111e1006e0e282a5052a237c00d80a300fa0a040fc80cd0319061e0138a26807b124c1d040378192038a013c0b1006e00f40c38757004e1b4c14a80ab129a220c0a281d3077e07dc4f881030255061e3ab803b004e1b4c14a80ab129a038c0a2874b018a02a40c3870e807b02c401b81eb132a0f5c01e80c9003a038c1df888306be0fec29985350af615bc44881da807b02c401b81eb132a00f40f782950156220c0a283bf03ee031c06280a902861b940a486e083ef054448680e8807b00dc058899503de038c062803b054a0a54055894d110605141df80a902a624f408e8033007a11ec07941ef82861bdc01386c281c70a940aa814f077e038a0f5c9950ea2050c379801d077e220c36780270e9d00de058899502ba0f5c334866306be050c1fd80370ca1050e1eb814281c700ec05c811d008a23340748033028d00de29985350ade00dc32689690ccd00de28b857b01920a9c24e83d711f2119418b835f096a00dc1aa8265072e14aa03dc21900f502c60b180b101c6058400b862c81630d7c0b081eb016107b60c181be83d70fe400e80e283cf0dbc03b80f283cb11c450241e3854624c20d6c3650359059e14a8166836b08bc0da4111853e04420f0c1c510fd044608d811081c7058c07183b306be0d8c39841df82ba19720edc72112d21b2a0ebc22700a305d4028413180f2054a071c16302610176143805c811b0fe41bb810b011a031c071806c83030a240c041d38e46075c3ab413183be23840e983b103b604c2085c3e507f2042c05380d683b70fc404f81e303b607820f1c3f1004a1bda0f0c6f100861b82098c161024a18dc3918757013e1c3c09b83b10e95027e1fc81770262029c04f812b00f20542098c3f902ee075409880790256023a0efc8e102ba19a432881db87de009601288a483af1d2c09b870e83ab0a4c084814483a705840e981630359074e0b080b1816206be0b1862d0c6a18dc4aa861a835b0d7c316408f82aa09dc04780d680fb07140d68281043a06bc03e41d187d20e9a0e5c34513a9059e24181aa80c307dc0de405780c2015c0de40b5816a28640b3403d83c6078401e8068836b0004116401190f6008400888aa811f0f0c04741ab814606aa0ccc3f9054e05540a9811f010d061e1f7819881630fe45138295030e0a9c0e2815502a6032c03c80b1143a05120c3c161144e058c0da80bf0c3e0494313829d016e061a0dac1250c4e0fe40aa8151036a09dc31781cb00f227c431a81370c45072e051808f0786230a09bc25b026d06d64df810a830f187c31b81870c5903de07b81f8835702c400f41a9849a1602004c3dd07be1d82003c009000d069e28c895c800f001c2964009800e00220d0c1c70141066e0c9819b02be1d320c4c461059103d60e28295054e062c10c818900f607fc07a80cd019627341e28004833f02cc036419d86ae146c452419b82c2064a0ccc35f008501f603e818c832718fc0b18630830f11ac1af88be8287251445240f781ee01940934007800e05740a14157839202820a1c5db02b6001a096c3f900f2055a085c3f906ee0f940a8815501ae01e413c8974800f001c0a1812d0216061a097c29511d1042e0cc819b0216058c0b085bf0b120fe41498177144a1734097814b028a0f0c0848192825f0f6404880ab025e16ba0cdc19b02c617420cdc3b10333058c2ea4187825a058c2ef412d834e050c00385f90bb617fc0af81870b1a0fe400e85bb025a16d414a894d0156220c2fa81450786042c2e0810313e2064e095813102aa01e413b808e825b0a24096418784ba04942e3418192d20814467417786fa047c0818448828716440b18594826304ac06a412f855a0ac422b832f0a2615d44b4412b818e031400f4117854e021c0a7410b87ba0662067c0bf06b102e601d82a507ca053c0aa811d079201140c0806c8077031c45b4007800e16440b1803a800f00ec1f680b9000e046c0b181190ba21714152814f0bbe05842c4894d018e031403585af00e617340cf81168173001c01d80b9055e0acc1f6839f097a14dc292856f02c2058c1f685d10bbe16244e383d9129a16fc1fd85af05160d6c4b484a90b9a114451280ad00d609b449d81548173058c2c8403b800e16542fa803b0c0501b60398966807717fc4e385c107ca00ec0a485c7054a06842c6802f02160414035814f02aa22dc05083c9030101ae063819a807717c401d83df138e170414583f5055a0acc15782b1129a16d422b85db0536097c4b4856d0ae615d42bc8523033a13bc28984c1073e09a419782ab025207441134007834e033c2ca806b000e00ee0d0858c800f01b42f885ff07ba001c1df83c5007606642e0403b86fe0d1415682b3052600ec0a1812b0a3a0e2c07d8239028a09d413d809f13e602e2095c3f505660abc291819d073e04ac0d4400787ba0ab415982b1110616d422b81770b820a4c4ab814b01f602441c58007065d01b62ff81a10b1a289414980490b81) (ReplayFast.packedGroup 6 0x1436f4163800a1d7a0b0c0050c7105760028710827b001437d412d800a1b52020c3f3096e16042c184bd097e01041ce4115834e0d5a085c0050d690416002864a819700143464095800a1b443a9873f012a1bd205cc0050da222243a940b5816a001410440b5800a18cc30e82050c4101a614a806903560772056c0050c4a18cc3148259007d01be00286bc80bf001434e4043800a185201fc0050c4a1904314814f0c7900f6232805e8067001434986bf012e1aba017c0050c6618ec049861c804b00142704023800a1d5401189230da1008e00280b7033a1cfa00dc693000b058c002401986da02bc23089bd01de02d40628130800b05740028a270032194400b80230cc500660178005144e00cc32a866907b2008c33181250cb204dc33083af00de077a002c019005e006c0b080b70196001405c8623004a066c09283f9033204f429c819e804b006c05b800502c2006405c8623022a06143074019805e00f4012801b007e008c1b6806b008602b409b80190dca049437940ad80461d141b183b30e65010e00d836d00d6008c1f7802f00860db4512826d015a252c3a2869b03de04c201fc0250036034401e802f02f21d4408581250e9604dc3914025807a00bc0128161020a066c0928627026e00fa082c161005e012401fc3630311009608a83f1007e00bc1ec8024805f058433386350036008c1b68a25015a00bc3a7826d0216252c0964033806604120c5c46513c9032e06588fc831318bc1da862a830b052401a862680d7042c03541798046058c31b415982160db4035413d8c5e04dc313412d83ea04c206ec26f113501061dd83548067006c02080048047006c019803d0046001405c816302ba1952019c12d00920e540b18033003602b41ec836d017201ac3a586f100de1ccc0f3869a80d72894136802f015a01aa019c15d02c604b402483d901ba19a4330865100de00ca096c01b02c604f4056812d0eae1bdc0a4872100e61d24037873703ce1a7a09ec15d02c6199a096c01b017203760ae8163003619a4064814903461962011c0c9054e0db401181c5015e04f409681e108e203740fc40b98192078a019c3b503bd00b601980b901e5000e01682a9000504b6230813d025a02bc4cd41078926041a0abc3e30341053e1ee8178819b0a14066412d82b2063a087c03d0dc5041610f803c819b0a5c45d409b842609645084085824a066a002c0850036289c4e3821f007a026c002810507d6033445b819b02c6058431b862713f618ba042c01b043e00f400b80d901920db4078805901de00c408783b5010a01fa087c171043e00f400b80d906da03240d180f1121a0a9c08780770259043e10f803d01b20324078805901de00c4153807f01db055c07641078352224202fc05f140d03b60fc81b7046d00161f3894b0009021606481e5006a0a9c00980f7010a07e40328127020e271c0878237036e02f2042c27106f2021206ec0dd01d904b60d982710259053603a81ec80f70a9c0e2818b052201ec011408584f60614042412d82d2282c07bc27b01ed010606482a7038a0a4401180af04320102082c2a702ee22c404388fd025902a6054814481d702bc0c440d7840e07c2037c3f106c6009201ec06f007a058c370801b02e20574328406f807a058c01fc1610c3d00f60e9803d02c6006c01f870e80d701cc0358105029e27b4075403f86da22942bf856f02ba1954512802f015a0f9c13682830e1a0f6425484511276053406b8153007e01ba0e9c163007a05843114185830a08ca01ec16302ba07f400d81710cce0f6400d81710cd20fc4100803d0cc222942c2853107f60d8c1da865c807b05c4331866907e20dc401e8659114a161429883fb03a6009c32641d386c61974452858309ca11ac15081c30c8a01dc0e981f30379080600d81710cd205c41ec83f1114a161429883fb06c60ecc32e41fd82ba058c08a83f103fa08041d8874902c222942c2853107f60d8c1d9862a84030fc400d819b02c2271c04e862f06e200f431381fb854a07ea0fec1610c0d07ee4fa88b683e702fc0cb81f283eb00cc07941ef80ea03ca0f5c11d042d05661b680af08c2056409e40bd81e203a41b680bc83c70db405680ee831f0db40c7410b80d6042a0bdc2a502f5076e041888b08b5020e1fa808283930dbc07841bb8cde0d7433541a386da06d201cc2050d09007e0d180c90076036443f811d0392007c03a80e9007206ea0d0c047034106d6152803b029e06d407741d386d610820dac11d008d06be1b5833e83430cfc1a082cb0632007a0c3c29b0a0104fe0e18205118d024e22b809312d1025e4f78968812727242ba4007827e025c0498325000e0d52098c3f9026105ae1498957020602c6022814a814f027c0b5400785b20b6c003403d9122046c01e401b82c6006c3a18187003602c41f881a102c2271c39e862d0e76029c4fd871c835b160425e88d2814f085401d80a68343006c05881610e7a1c240a4871d0e8218b402480730e75061e0b1801b02ba197a05cc36f076d029e1498a09002a02ec022812b02960efc04740838236124c4694073807602e4062808300da01cc13780a7008a0284482416b852a02ac0b58186804f0a441528215127e282411980270369006e0b1801a831b07240f1418793e2220c0a283bf020604ac0fb416b8156)) (q (ReplayFast.packedGroup 6 0x9ac0cb813b02de030c23a87ca80b3016402dc15b001b0874120800d034101660f281f303e20a0c04d824680af00dc172403181920a9c07680d900b2005c03f836f00620a4c172403f842a03da018c0c9054e055407880ef077e0f2c018805902d6050c0648169002601ec05e856302320b041718241034209cc083819702de11941da81da80230c4c0088122805f057c0d44015857e048a000c1d300ae084400a803f042a065414989cb046605d400082b5016a070c017816d012226ec151402f807e00540ca802f03f60272000c015007e06541498215046600040c680bb0242037a02bc03f054a005401f8215032a27c414989110362019402b80010502071c0ec80a880af0a4c118806880870e941dc83a2807f00fc0c48195002a271c13181d305520adc01280b50086015c0cc82df0325015e0ea8183006206fa01fc18903a60aa415b8015032a009412e80f5026a05f415d89f104c62774127819700b6020c03481770335005611182a9002a098c080825f03a600fc0248084802b065400a83b103260b2c1f280431186059c02b88b6802b01740568193002a0b2a056c2230762098c08081250159017610882b50552088c12f805d09fa15ec4528188825306cc0f881bb03e9048e117812302c6069c094813304f609740ad81ef002e027c09e815d114a04dc2c382650982253402e812c82670494094c24b02b607bc094827b00e60eda094c493023605240d6815d138e0992091c15f02c1012e02f825f0195005601a80428013009405380e9138e05c404f800904e609f4107825905720b0c1ef845706e212a44958573058204cc290838b029a0afc00a827b02560722004c025014e03a44e38171013e0024025825d0223095c4fe81a081d30a2414682068097009404f8171014e271c004804b046a061c0cf404b804a027c0b880a7138e012c00440218382099c0e1818504920a9c010404b8142012c10340a187be0b0c495818708ae05e2004c24104860934004828904ba0b0c22b892a804b009415b818905520a5c12e8289030e0aac0cd84fd09fe0fe42bd856f114a0ad415381990a72055405082a307be25a4495821108a227c40e289da814302740ca4025832a02840af8273011600944ab8109033204440d040a1832a0aec074815f04e600940d080a1022327f40cd40e98592057c10381a912460682060c0c10351033611b801902be074a041c08311de27a2047c0b307f2054408f8045011e03a403a8078818f0fe447b83ac81670fe406381228033063c1378237003208fc08d8149092606b410d8253138e0b6200cc26f046e097414b80b302220b6404f801704360ac4109846b114a01bc2c085870982033402e820d003202ac15781e7034e0d742798317049207a445a411184ba091416a811907ee0fe404f801704360ac40a98151050a229413b80bf0afe04fc09484ed03ae0832059c3f707f2097414b84b30afe16042c384ed09e613040ad82ad013e005c10d82b1050a084c086805d023204a41068153044e0a540558277117900360a4827280170aa4089800b006a017a005c21d00160a84139824102360684088849309ea14a41da824107e62274117400b85520664006800b054201b44df80b30171022e154811307ce0f9415481a10116028611a80b9024a0a8407a819d0351022e1f2825707ce0f141df8237048227f40248273043a0a4c05c82a5041627c40aa815301160282173c25d04be09fa150c21d046e095c09b827285370a6c0d482a103410a6e14d829903090b36166825485c3127424d818e8577271c0ca41358576010a025c097034100860cb813480230b8400880210095076e13981a103b6095a172c05f05c7056c08242e180220b8417d82ed10f10b8643a82f511590b7e249811b03590b76249804085b708b40bc824d0292083a16cc23705ab056c156401d803a0efc44142cf82b6081a0d6c3f5035a12ca166c2b1052204dc08742cb856e088c0a48188859302dc0ca41c980ee072214ec2891255059612582bf0539013e20c820502ca013a163c0bf03770fdc09f4005800a06ea01cc00500710b160028a208587001450942c1800a279a15dc005139d0ae6002872a856f001431442b5800a1882159c0050d890ac60028702855f00143b442ad800a19d2154c0050c650a8e002863a853b00143b64291800a1baa141c0050cb509fe002870684fb0014393427b800a1c92139c0050e3d09be002872c84d300143974265800a1d62131c0050c790986002876284b300143944257800a1d1a12ac0050dfd094e002876e84a300143b8424d800a1b6a125c0050eb5091e0028672848700143b34241800a1d3211fc0050ee508ee0028774847300142ec4237800a1d4a11ac0050e7d08be0028734845b00143644225800a1c4a111c0050c4908860028714843b0014385421b800a1c5a10cc0050e310846002861c841f0014366420d800a1b72104c0050dad081e00286d08407001436c4201800a1ae20fec0050d0907e6002867a83eb001432741f3800a19920f8c0050ced07be002866a83db001433741e5800a195a0f0c0050ce1077e00286be83bb001435741d3800a19020dbc0050df906ce00286528357001438041a9800a1bd20d3c0050eb906860028754833f00143b5418f800a1dda0c4c0050c850616002870482f3) (ReplayFast.packedGroup 6 0x1c00680d1004e0db4026835b001e008c00a820702f2083c10182b302b6097409b81f50052027c00c4015804225a400a801e8047067c0db8209046a09f4102825d0051003e068800d004e0a6c1b6804d06b6003c0118021033e090c13089fd04f900861ef84570041008e0bc820f056600cc126400f81a20034013829b06da01341ad8023001e001c015824304fa00ce235803e8057059400a8203012e096200fc8e7003d009e01580cc804303a4490400d801a002600482e4801b00cc07280e700ea003414a8081129a008449e80d4801b00cc07380e5000e009c002815b07f2055413b88db0019009e026835b00060a6c01a8005004e056c0d082410026015c020403581ce039414a888300420efc0fb4033849e01340198007001b0a841d8800c8067056c00280ab052a25344418145076e0f040de81bf02fe001c001893d018d009e002815b0006068423581a8804b0b341508289140615b42b9857b09de007c01284870455009645282188047094400a819e8043039c0a2400f836e005412a4007804600140ca82d907c20a3c1708003027200841d8802d034208e40d4824107ea11ac452857f0b0613442b784bf1362232c228841b001e08d422b831708a6081c25d802706e60dd410e80fd000d003e1f0803b00420db40d18157018a003c0f5817b043a24ec07e8054804700840398009000200d4017802100e600040af802100e6008c0004021804200940198257043a01240928240806700cc0164021804a00cc00280210036000c09289890232056c00d8257034206a412083f701fe0dc409c88a50afe1604268851f0ade036c25e8053071626c418b839f01220af42288235035e004a019c2a50012006c071803b018a00cc0b58191023a05ca019c01b007604940048033023a01140f383b68067006c01d82a502a60f1c1df8033028e111c0224033854a00cc007807c8067006c1528153077e00ec02280dd029500b60ad8004804b00b4000802b004a0b62016c0d1003500ae000820d05b2000c158818f01c60b1c11b402581c603140558883025e0efc016401f806e094200dc001003601940348257003e04940cd8049046d007e03480cd0516006c033800104ae06841398487053e084c080822909d6138c28b800b03520304235835701ae08d41648206803706540008009052601a412b81a1046e022c02c83dd029604240818091003602dc0be80f5014608d40d48191003e066c098807b1201007e08882728037002403480590206042411b801b004a02d408b8199024e066c0d2846503b5006e000800900b2040c08482930116052c0c8807f014a025200cc10f040a08b2004c01900be020c0018009052600ac00f8159003500ae0018073003f0a6c00f81df006601bc085804b005500ce087821b009600a200dc003058a00ca004c1df0106006402f800303f2002416080e3058e07f2004ca250006006c02781f902d60f4c1e2829b003e002406682b101c6082c0e6846b112500260018009053a038c22b80bf037606da027c04b006500e61f28483016100ce0ee81f900de06040fe401b944a000c00f803b01660334004803305b50066041894d025e220c05580fb077e029c0258939005a0064065801b029e042a016c125005a05ea014c2890051001601c81f5009e001401381e4800b013c0ca8003036607c44528583097e15fc2b7846b07ee0ab401c81f5128607841d88247000a02bc075846106da244c0da8013062a033a002c247076a07b418b8013000a0d52027c1f1032a000c0d9846b03e60ab414188a5020a021c042857f0ade00e40fa804f03ca250c0f081490762091a027c21f02fa27744fb81bf11a2109c453804f1119021e12e81f2810b065400181b303e222942c384c103e60a64156828904ba0aaa01cc19503e20ab401c8283039e07cc0018129036602fc45281a30afe1d940f6403983e609740f981130002000c0d98205052e0a1c155803909f9020e000815f00bd01fe1528087022e05541e5814280d3057c000406785ce09cc12d821c809b0da41b7800106b6019c0af8069046a02e418b80f5009a06a2034c36906de01a203dc451022901a6000815f06b6002c000815f046a00040af81a9062e013602681a080cf0dbc0ca406582be087202cc00102be0654045895680af06842498272807f004c16e40338066080201ec8a5034100e62bd88a503e100de45282548063026422b832c80430f741f081e0803f00e40fc401d85a2004200bc37b0725004e16b81228007007403d80170192036400f801302d20084018801f054e032406c8017003a00fc0aa83cb077e05c41498957138e05ac140890d0396019c078836f0006048a018c01f003a0a9c0648155077e005c06c82410062271c0b5803d03b500c6064801f002e03640b48013003a01ec010c0bd121a00c200fc01f00ad007600e801f00be007400f803705c5007600b800d05ce033414480c901b2046400b805903c6007416d80210192005c00e82db03c60b9c06682c3054e05541f580d90232019413f827d057201244b482590ada15ec00d84b508ca06940ff812704e2120a032c05d048608844b482130ada15ec27884b50316092202ec149012e0892010c0c90586033417080d90232005c0688219047609a40cf82130142115c4b4856d09e204340108249092a))) (q (q (ReplayFast.packedGroup 4 0x5400382170232056c007c241001e015c0098581097a010a008c009001600040068007000603cc078801f002200741da84fb0031007e47b81bc803b002c000800d01e203cc004800700220b4c00cc06108f90056004800b00020034003800307620ecc00a81bd037e23dc00e401587660ec4005800101660fe4004800d000e033403a8015018a04ac098807906fa09b41d6899908a200645128005003726c42b6857b02b6003a00cc3b30016000400680b3000600241fc807507620054062807902560df41d6899908a2240c098827501f203ec13b826d01c2001c0668019013e052c03383d301a601440124019801600041d88015018a04c413c812b06fa01e41d980b307f20fa41e8806307590056005800101660fe4004800d01de05440aa808f023e01e413c804701120742007c00b0002000c01e81a88017001c007815f04e6002c10e400f81a20aec00d400b847a019c068801b0426057c00581a1005e22e41d8819a801b003400380cc801b003c0068015000e006416d82cf011a001200cc015001a003c10389c700590056001836d002a08d40d489690ada15ec01e40158006003c1b6800d002a001c01180070302024c04c8005138e019a00ac00706b606dc148831707be25a42ba8513006200144e3808d035601740c2400f8006) (ReplayFast.packedGroup 2 0x2c00081b9002201dc038800d002603bc0078019000a0f940f18039008a15a40a08016801f271c0028015000e056c13982410236002c0008009002201dc00a8007001d004e00580010012004403880c501c201b4002801300330054003805a8027002c00080c50012004403880e100da001403a812b00ee)) (q (ReplayFast.packedGroup 1 0x540088077076e003c005800100120044038800d000e000c47f88d108fa004c002806b129a034a009c00b0002003423e8451000e006c066400f8012) (ReplayFast.packedGroup 0 0x4800b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15797 : (runProg 6 (evenMask 217) (s15797,get4 s15797 0) p15797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h79 h80 h88 h103 h108 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s15797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6440 u122 122),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1199 u88 88),(R u49 Z2505 49),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R Z192 u76 76),Z7140,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u93 (R Z1499 u77 77) 93),(R u49 Z2907 49),(R Z5331 u20 20)⟩,⟨(R u12 Z475 12),Z1845,Z3619,(R Z5572 u112 112)⟩,⟨Z922,Z2144,Z3883,(R Z5942 u122 122)⟩⟩,⟨⟨⟨Z35,(R Z6520 u92 92),Z35,Z35⟩,Z1321,(R u113 Z2554 113),(R Z4821 u112 112)⟩,⟨⟨Z277,(R (R Z7691 u92 92) u116 116),Z277,Z277⟩,(R u29 Z1568 29),(R u109 (R u93 Z3151 93) 109),(R Z5373 u20 20)⟩,⟨(R u79 Z555 79),Z1936,Z3710,(R (R Z5661 u96 96) u126 126)⟩,⟨Z962,(R Z2212 u44 44),(R Z4277 u20 20),Z6016⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6596 u123 123),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1369,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4896 u112 112) u126 126)⟩,⟨⟨(R u39 Z310 39),(R (R Z7846 u122 122) u123 123),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1730,Z3339,(R (R (R Z5417 u20 20) u126 126) u127 127)⟩,⟨Z714,Z1974,Z3773,(R (R Z5723 u96 96) u126 126)⟩,⟨Z1042,(R u109 Z2314 109),(R Z4451 u112 112),(R Z6128 u92 92)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6696 u123 123),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1435 u20 20) u60 60),(R u120 Z2776 120),(R Z5141 u96 96)⟩,⟨Z380,Z1811,Z3533,(R Z5510 u96 96)⟩,⟨(R u16 (R u12 Z795 12) 16),(R u39 Z2034 39),Z3850,Z5796⟩,⟨(R Z1144 u88 88),(R u45 Z2339 45),(R (R Z4548 u96 96) u126 126),(R Z6248 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6460 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1209,(R u113 Z2513 113),(R Z4763 u112 112)⟩,⟨⟨(R u65 Z227 65),(R Z7285 u123 123),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1504 29),(R Z2967 u60 60),(R Z5342 u20 20)⟩,⟨Z502,Z1851,Z3642,(R Z5599 u96 96)⟩,⟨Z926,(R Z2157 u44 44),(R Z4007 u96 96),Z5964⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6536,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1330,(R u49 Z2576 49),(R Z4844 u112 112)⟩,⟨⟨Z286,(R (R Z7725 u92 92) u123 123),Z286,Z286⟩,(R u16 Z1623 16),(R Z3182 u64 64),(R (R Z5380 u20 20) u126 126)⟩,⟨(R u16 (R u12 Z566 12) 16),Z1943,Z3722,(R Z5688 u112 112)⟩,⟨Z970,(R u108 Z2222 108),(R (R Z4296 u20 20) u112 112),Z6040⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6620 u122 122),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1381,(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z5079 u20 20)⟩,⟨(R u79 Z334 79),Z1749,Z3359,(R Z5438 u112 112)⟩,⟨(R (R Z720 u77 77) u80 80),(R u39 Z1982 39),Z3795,(R (R Z5736 u96 96) u126 126)⟩,⟨(R u93 Z1082 93),(R u109 Z2319 109),(R Z4496 u112 112),(R Z6148 u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6829 u92 92),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1478 29),(R u39 Z2803 39),(R (R Z5147 u96 96) u127 127)⟩,⟨(R (R Z400 u80 80) u88 88),(R Z1817 u103 103),Z3547,Z5526⟩,⟨(R u49 (R u1 Z849 1) 49),(R u120 Z2068 120),Z3866,(R (R Z5809 u112 112) u126 126)⟩,⟨Z1154,(R (R Z2381 u112 112) u126 126),Z4556,(R Z6272 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6476 u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1227 u20 20) u56 56),Z2522,(R Z4789 u20 20)⟩,⟨⟨Z247,(R Z7625 u123 123),Z247,Z247⟩,(R u93 Z1531 93),Z3015,(R Z5357 u20 20)⟩,⟨(R Z507 u76 76),(R u108 Z1862 108),Z3674,(R Z5612 u112 112)⟩,⟨Z932,(R u108 Z2177 108),(R Z4147 u96 96),(R Z5988 u92 92)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6556,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1354 u92 92),(R u49 Z2588 49),(R Z4853 u96 96)⟩,⟨⟨Z290,(R Z7742 u116 116),Z290,Z290⟩,(R u49 (R u1 Z1678 1) 49),(R Z3232 u64 64),(R (R Z5388 u20 20) u126 126)⟩,⟨(R u16 (R u12 Z576 12) 16),Z1951,Z3756,(R Z5708 u96 96)⟩,⟨Z985,(R u124 (R u108 Z2271 108) 124),(R Z4328 u96 96),Z6068⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6664 u116 116) u122 122),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1407 u92 92),Z2734,(R Z5104 u96 96)⟩,⟨Z353,Z1762,Z3452,(R (R Z5459 u96 96) u112 112)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R u39 Z1989 39),Z3811,(R (R Z5742 u96 96) u127 127)⟩,⟨Z1107,(R u109 (R Z2328 u77 77) 109),(R Z4527 u96 96),Z6184⟩⟩,⟨⟨⟨Z173,Z6839,Z173,Z173⟩,(R u93 Z1486 93),(R u120 Z2820 120),(R Z5173 u112 112)⟩,⟨(R (R Z404 u80 80) u88 88),Z1822,Z3572,(R Z5535 u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2084 45),Z3875,(R (R Z5846 u112 112) u127 127)⟩,⟨Z1172,(R u45 Z2385 45),(R Z4603 u112 112),(R Z6404 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6500 u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1287 93),(R u49 Z2526 49),(R (R Z4798 u20 20) u127 127)⟩,⟨⟨Z267,(R Z7647 u88 88),Z267,Z267⟩,(R u29 Z1555 29),Z3105,(R (R Z5364 u20 20) u96 96)⟩,⟨Z512,(R u109 Z1906 109),Z3682,(R (R Z5646 u112 112) u127 127)⟩,⟨(R Z957 u20 20),Z2206,(R Z4253 u20 20),Z5996⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6580 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1358 u122 122),(R u113 Z2613 113),(R Z4863 u112 112)⟩,⟨⟨Z295,(R Z7789 u123 123),Z295,Z295⟩,(R u113 (R u65 Z1704 65) 113),Z3318,(R (R Z5403 u20 20) u112 112)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1969,Z3762,(R (R Z5716 u96 96) u127 127)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R u45 Z2302 45),(R Z4380 u96 96),Z6088⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6681 u123 123),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1414,(R Z2755 u56 56),(R Z5127 u96 96)⟩,⟨Z365,(R u39 Z1782 39),Z3503,(R Z5489 u112 112)⟩,⟨(R u16 (R u12 Z788 12) 16),(R u39 Z2003 39),Z3823,(R Z5769 u112 112)⟩,⟨Z1127,(R u45 Z2332 45),(R (R Z4533 u96 96) u112 112),Z6216⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6850 u116 116),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u93 Z1492 93),(R u128 (R u120 Z2874 120) 128),(R Z5318 u20 20)⟩,⟨(R Z455 u77 77),Z1830,Z3589,(R (R Z5541 u96 96) u127 127)⟩,⟨(R Z906 u20 20),(R u109 Z2115 109),Z3879,Z5874⟩,⟨(R Z1195 u88 88),(R u109 (R u79 Z2421 79) 109),(R Z4675 u112 112),Z6420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6444 u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1200,(R u113 Z2506 113),(R (R Z4707 u112 112) u127 127)⟩,⟨⟨(R Z193 u76 76),(R Z7165 u123 123),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1500,(R (R Z2942 u122 122) u123 123),(R Z5334 u20 20)⟩,⟨Z491,(R u108 Z1846 108),Z3633,(R (R Z5579 u112 112) u126 126)⟩,⟨Z923,Z2145,Z3884,(R Z5946 u123 123)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6524 u92 92) u122 122),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1322,(R u113 Z2555 113),(R Z4827 u96 96)⟩,⟨⟨Z281,(R Z7692 u92 92),Z281,Z281⟩,(R u93 Z1590 93),Z3175,(R Z5375 u20 20)⟩,⟨(R u79 Z556 79),Z1937,Z3716,(R (R Z5662 u96 96) u127 127)⟩,⟨Z967,(R Z2213 u44 44),(R Z4280 u20 20),(R Z6020 u122 122)⟩⟩,⟨⟨⟨Z88,(R Z6608 u116 116),Z88,Z88⟩,Z1370,(R (R Z2651 u20 20) u56 56),(R (R Z4897 u112 112) u127 127)⟩,⟨(R Z321 u15 15),Z1733,Z3351,(R Z5420 u96 96)⟩,⟨Z715,Z1975,Z3774,(R (R Z5724 u96 96) u127 127)⟩,⟨(R u29 Z1044 29),(R u109 Z2315 109),(R Z4452 u112 112),Z6132⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6819 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1473 29),(R Z2785 u126 126),(R Z5142 u96 96)⟩,⟨Z383,(R Z1813 u103 103),Z3536,(R Z5516 u112 112)⟩,⟨(R u16 (R u12 Z796 12) 16),(R u39 Z2035 39),Z3854,(R Z5797 u112 112)⟩,⟨(R Z1145 u88 88),(R u109 Z2360 109),(R (R Z4549 u96 96) u127 127),(R Z6252 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6464 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1215,(R u113 Z2516 113),(R Z4785 u20 20)⟩,⟨⟨(R u65 Z232 65),(R Z7390 u123 123),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1507 29),(R Z2968 u60 60),(R Z5343 u20 20)⟩,⟨Z503,(R u108 Z1853 108),Z3644,(R (R Z5603 u96 96) u112 112)⟩,⟨Z927,(R Z2158 u44 44),(R Z4008 u96 96),Z5968⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6540,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1333,(R u49 Z2577 49),(R Z4849 u96 96)⟩,⟨⟨Z287,Z7733,Z287,Z287⟩,(R Z1628 u64 64),Z3183,(R (R Z5381 u20 20) u127 127)⟩,⟨(R u16 (R u12 Z570 12) 16),Z1945,Z3733,(R Z5693 u112 112)⟩,⟨Z971,(R u108 Z2224 108),(R (R Z4305 u20 20) u126 126),Z6052⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6624 u123 123),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1383,(R u49 Z2682 49),(R (R Z5083 u20 20) u112 112)⟩,⟨(R u79 Z340 79),Z1756,Z3373,(R Z5443 u96 96)⟩,⟨(R (R Z721 u77 77) u80 80),(R u39 Z1983 39),Z3797,(R (R Z5737 u96 96) u127 127)⟩,⟨(R u93 Z1083 93),(R u109 Z2320 109),(R Z4516 u96 96),Z6149⟩⟩,⟨⟨⟨Z141,(R Z6830 u92 92),Z141,Z141⟩,(R u29 Z1483 29),(R u39 Z2807 39),(R Z5152 u112 112)⟩,⟨(R Z401 u80 80),Z1818,Z3563,(R Z5527 u112 112)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2069,Z3868,(R (R Z5810 u112 112) u127 127)⟩,⟨Z1155,Z2382,(R Z4571 u112 112),Z6276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6480 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1255 29),(R u49 Z2523 49),(R Z4790 u20 20)⟩,⟨⟨Z256,(R (R Z7639 u88 88) u92 92),Z256,Z256⟩,(R u93 Z1532 93),Z3018,(R (R Z5358 u20 20) u112 112)⟩,⟨(R Z508 u76 76),(R Z1867 u116 116),Z3675,(R Z5620 u112 112)⟩,⟨Z933,(R Z2187 u122 122),(R Z4148 u96 96),Z5989⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6560 u122 122),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1355 u92 92) u122 122),(R u49 Z2589 49),(R (R Z4854 u96 96) u112 112)⟩,⟨⟨Z291,(R Z7754 u116 116),Z291,Z291⟩,(R u49 (R u1 Z1679 1) 49),(R Z3234 u64 64),(R (R Z5389 u20 20) u127 127)⟩,⟨(R u16 (R u12 Z577 12) 16),Z1961,Z3758,(R Z5710 u96 96)⟩,⟨Z986,(R u124 (R u108 Z2276 108) 124),(R Z4350 u112 112),Z6072⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6668 u116 116) u123 123),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1408 u92 92) u123 123),Z2742,(R Z5110 u112 112)⟩,⟨Z356,Z1763,Z3489,(R (R Z5463 u96 96) u127 127)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R u39 Z1996 39),Z3813,(R (R (R Z5745 u96 96) u112 112) u126 126)⟩,⟨Z1111,Z2329,(R Z4528 u96 96),Z6200⟩⟩,⟨⟨⟨Z174,Z6840,Z174,Z174⟩,(R u93 Z1488 93),(R (R Z2839 u103 103) u127 127),(R Z5178 u112 112)⟩,⟨(R (R Z405 u80 80) u88 88),Z1824,Z3575,(R Z5536 u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2095 45),Z3876,(R (R Z5855 u112 112) u126 126)⟩,⟨Z1174,(R u45 (R u39 Z2393 39) 45),(R Z4604 u112 112),(R Z6408 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6504 u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1292 93),(R u49 Z2527 49),(R Z4802 u96 96)⟩,⟨⟨Z268,(R (R Z7654 u88 88) u116 116),Z268,Z268⟩,(R u29 Z1557 29),(R u45 (R u29 Z3115 29) 45),(R (R Z5366 u20 20) u96 96)⟩,⟨(R u12 Z522 12),(R Z1920 u103 103),Z3684,(R Z5653 u96 96)⟩,⟨(R Z958 u20 20),Z2209,(R (R Z4270 u20 20) u96 96),Z6000⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6584,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1359 u92 92) u122 122),(R u113 Z2614 113),(R Z4871 u112 112)⟩,⟨⟨Z296,(R Z7810 u123 123),Z296,Z296⟩,(R u113 (R u65 Z1705 65) 113),Z3325,(R (R Z5406 u20 20) u126 126)⟩,⟨(R u45 (R u29 Z638 29) 45),Z1971,Z3763,(R Z5718 u96 96)⟩,⟨(R (R Z1038 u88 88) u116 116),(R u45 Z2306 45),(R Z4403 u112 112),(R Z6092 u122 122)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6683 u123 123),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u12 Z1416 12),(R Z2757 u56 56),(R Z5133 u112 112)⟩,⟨Z366,(R u39 Z1783 39),Z3505,(R Z5494 u112 112)⟩,⟨(R u16 (R u12 Z789 12) 16),Z2030,Z3830,(R Z5774 u112 112)⟩,⟨Z1140,(R u45 Z2334 45),(R (R Z4535 u96 96) u112 112),(R Z6224 u122 122)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6857 u116 116),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u93 Z1493 93),(R u128 (R u120 Z2880 120) 128),(R (R Z5322 u20 20) u112 112)⟩,⟨Z459,Z1831,Z3613,(R Z5546 u112 112)⟩,⟨(R Z907 u20 20),(R u109 Z2116 109),Z3880,Z5914⟩,⟨(R Z1196 u88 88),(R (R Z2456 u44 44) u64 64),(R Z4676 u112 112),(R Z6428 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6452 u88 88) u92 92),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1203,(R u113 Z2509 113),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R u1 Z195 1),(R Z7233 u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1501 29),Z2952,(R (R Z5335 u20 20) u112 112)⟩,⟨Z492,Z1848,Z3635,(R (R Z5580 u112 112) u127 127)⟩,⟨Z924,Z2154,Z3885,Z5956⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6528 u92 92) u123 123),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1323,(R u113 Z2558 113),(R Z4833 u112 112)⟩,⟨⟨Z282,(R (R Z7699 u92 92) u116 116),Z282,Z282⟩,(R u93 (R u79 Z1591 79) 93),Z3176,(R Z5376 u20 20)⟩,⟨(R u79 Z557 79),Z1940,Z3718,(R Z5667 u112 112)⟩,⟨Z968,(R Z2214 u44 44),(R (R Z4293 u20 20) u112 112),(R Z6024 u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6612,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1376,(R (R Z2652 u20 20) u60 60),(R (R Z5077 u20 20) u96 96)⟩,⟨(R u79 Z328 79),Z1735,Z3352,(R Z5426 u112 112)⟩,⟨(R (R Z718 u77 77) u80 80),Z1976,Z3793,(R Z5732 u96 96)⟩,⟨(R u93 Z1070 93),(R u109 Z2316 109),(R Z4471 u96 96),Z6136⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6820 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1475 29),Z2787,(R (R Z5143 u96 96) u112 112)⟩,⟨Z386,(R Z1814 u103 103),Z3540,(R Z5521 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u39 Z2039 39),Z3855,(R Z5800 u126 126)⟩,⟨(R Z1147 u88 88),(R u109 Z2362 109),(R (R Z4551 u96 96) u127 127),Z6256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6472 u88 88) u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1224 u20 20) u56 56),(R u113 Z2518 113),(R Z4787 u20 20)⟩,⟨⟨(R u65 Z233 65),(R Z7518 u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1509 29),(R Z2970 u60 60),(R (R Z5347 u20 20) u112 112)⟩,⟨Z504,(R u108 Z1855 108),Z3649,(R (R Z5606 u96 96) u126 126)⟩,⟨Z930,(R Z2159 u44 44),(R Z4031 u112 112),Z5980⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6548 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1341,(R u49 Z2578 49),(R Z4850 u96 96)⟩,⟨⟨Z288,(R Z7735 u116 116),Z288,Z288⟩,(R u49 (R u1 Z1669 1) 49),Z3228,(R Z5383 u20 20)⟩,⟨(R u16 (R u12 Z571 12) 16),Z1948,Z3735,(R (R Z5700 u112 112) u126 126)⟩,⟨Z979,(R Z2241 u123 123),(R (R Z4309 u20 20) u127 127),(R Z6056 u88 88)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6656 u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1384,(R u113 Z2708 113),(R Z5091 u96 96)⟩,⟨(R u79 Z343 79),Z1760,Z3375,(R Z5449 u112 112)⟩,⟨(R Z722 u77 77),(R u39 Z1984 39),Z3799,(R (R Z5738 u96 96) u112 112)⟩,⟨Z1091,(R u109 Z2323 109),(R Z4519 u96 96),Z6152⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z6833 u92 92) u116 116),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u93 Z1484 93),(R Z2809 u56 56),(R Z5156 u127 127)⟩,⟨(R Z402 u88 88),Z1819,Z3564,(R Z5531 u127 127)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u120 Z2072 120),Z3873,(R Z5838 u112 112)⟩,⟨Z1158,(R u45 Z2383 45),(R Z4572 u112 112),Z6280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6488 u88 88) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1281 93),(R u49 Z2524 49),(R (R Z4794 u20 20) u112 112)⟩,⟨⟨Z263,(R Z7643 u88 88),Z263,Z263⟩,(R u93 Z1534 93),Z3019,(R (R Z5361 u20 20) u126 126)⟩,⟨(R Z509 u76 76),Z1871,Z3677,(R Z5638 u112 112)⟩,⟨Z934,Z2189,(R Z4171 u112 112),Z5992⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6564 u123 123),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1356 u92 92) u122 122),(R u49 Z2590 49),(R (R Z4857 u96 96) u126 126)⟩,⟨⟨Z292,(R Z7761 u123 123),Z292,Z292⟩,(R u113 (R u65 Z1695 65) 113),(R Z3235 u64 64),(R (R Z5398 u20 20) u112 112)⟩,⟨(R u12 Z579 12),Z1962,Z3759,(R (R Z5712 u96 96) u112 112)⟩,⟨Z988,(R u124 (R u108 Z2282 108) 124),(R Z4351 u112 112),(R Z6080 u116 116)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6676,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1409 u92 92) u123 123),Z2743,(R Z5116 u96 96)⟩,⟨Z359,Z1765,Z3498,(R Z5468 u112 112)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R u39 Z1998 39),Z3816,(R (R (R Z5746 u96 96) u112 112) u127 127)⟩,⟨Z1117,(R u45 Z2330 45),(R Z4531 u96 96),Z6204⟩⟩,⟨⟨⟨Z179,(R Z6842 u116 116),Z179,Z179⟩,(R u93 Z1489 93),(R u128 (R u120 Z2868 120) 128),(R (R Z5185 u112 112) u126 126)⟩,⟨(R u65 Z434 65),Z1825,Z3578,(R (R Z5537 u96 96) u112 112)⟩,⟨Z883,(R u45 Z2096 45),Z3877,(R (R Z5856 u112 112) u127 127)⟩,⟨Z1190,(R u45 Z2394 45),(R Z4655 u112 112),Z6412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6512 u92 92) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1293 93),(R u49 Z2528 49),(R Z4808 u112 112)⟩,⟨⟨Z270,(R (R Z7680 u88 88) u123 123),Z270,Z270⟩,(R u29 Z1564 29),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5368 u20 20) u96 96) u112 112)⟩,⟨(R u79 Z550 79),Z1924,Z3707,(R Z5654 u96 96)⟩,⟨(R Z959 u20 20),(R Z2210 u44 44),(R (R Z4272 u20 20) u96 96),(R Z6008 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6588,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1360,(R u113 Z2617 113),(R Z4884 u112 112)⟩,⟨⟨Z298,(R (R Z7835 u116 116) u123 123),Z298,Z298⟩,Z1712,Z3333,(R (R (R Z5410 u20 20) u112 112) u126 126)⟩,⟨Z671,Z1972,Z3765,(R Z5719 u96 96)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R u45 Z2312 45),(R Z4404 u112 112),(R Z6096 u123 123)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6684 u123 123),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u12 Z1419 12),(R u120 Z2764 120),(R Z5138 u96 96)⟩,⟨(R u16 Z370 16),Z1789,Z3506,(R (R Z5501 u112 112) u126 126)⟩,⟨(R u16 (R u12 Z790 12) 16),(R u39 Z2031 39),Z3842,(R (R Z5781 u112 112) u126 126)⟩,⟨(R Z1142 u88 88),(R u45 Z2335 45),(R (R Z4536 u96 96) u112 112),(R Z6228 u123 123)⟩⟩,⟨⟨⟨Z190,(R Z6876 u123 123),Z190,Z190⟩,(R u93 Z1495 93),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z5328 u20 20)⟩,⟨(R u12 Z471 12),Z1834,Z3614,(R Z5554 u112 112)⟩,⟨Z920,(R u109 Z2122 109),Z3881,Z5922⟩,⟨(R Z1197 u88 88),(R u49 Z2490 49),(R Z4692 u127 127),Z6432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6456 u88 88),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1204,(R u113 Z2511 113),(R Z4757 u96 96)⟩,⟨⟨(R u65 Z221 65),(R Z7284 u122 122),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1502 29),Z2965,(R (R Z5339 u20 20) u127 127)⟩,⟨Z495,(R u108 Z1849 108),Z3639,(R Z5593 u112 112)⟩,⟨Z925,Z2156,Z3886,Z5960⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6533,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1328,Z2575,(R Z4838 u96 96)⟩,⟨⟨Z284,(R (R Z7719 u92 92) u116 116),Z284,Z284⟩,(R u93 (R u79 Z1593 79) 93),(R Z3181 u64 64),(R (R Z5377 u20 20) u112 112)⟩,⟨(R Z562 u76 76),Z1941,Z3719,(R Z5675 u112 112)⟩,⟨Z969,(R u108 Z2219 108),(R (R Z4294 u20 20) u112 112),Z6032⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6616,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1380,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z5078 u20 20)⟩,⟨(R u79 Z331 79),Z1736,Z3357,Z5434⟩,⟨(R (R Z719 u77 77) u80 80),(R u39 Z1978 39),Z3794,(R (R Z5733 u96 96) u112 112)⟩,⟨(R u93 Z1076 93),(R u109 Z2318 109),(R Z4495 u112 112),Z6140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6823 u88 88) u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1477 29),(R u39 Z2801 39),(R (R Z5146 u96 96) u126 126)⟩,⟨Z392,Z1815,Z3545,Z5522⟩,⟨(R u49 (R u1 Z846 1) 49),Z2041,Z3861,(R Z5802 u112 112)⟩,⟨Z1148,(R u109 Z2364 109),(R (R Z4552 u96 96) u127 127),Z6260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6473 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1226 u20 20) u56 56),(R u113 Z2521 113),(R (R Z4788 u20 20) u96 96)⟩,⟨⟨(R Z244 u77 77),(R Z7559 u123 123),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1510 29),Z3011,(R Z5353 u20 20)⟩,⟨Z505,(R u108 Z1859 108),Z3672,(R (R Z5607 u96 96) u127 127)⟩,⟨Z931,(R Z2162 u44 44),(R Z4032 u112 112),(R Z5984 u88 88)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6552,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1350,(R u49 Z2579 49),(R Z4852 u96 96)⟩,⟨⟨Z289,Z7736,Z289,Z289⟩,(R u49 (R u1 Z1675 1) 49),Z3229,(R (R Z5385 u20 20) u112 112)⟩,⟨(R u12 Z573 12),Z1949,Z3737,(R (R Z5701 u112 112) u127 127)⟩,⟨Z980,(R u108 Z2270 108),(R Z4327 u96 96),(R Z6060 u92 92)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6660 u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1385,(R u113 Z2720 113),(R Z5097 u112 112)⟩,⟨(R Z349 u103 103),Z1761,Z3385,(R Z5458 u96 96)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R u39 Z1987 39),Z3800,(R (R Z5741 u96 96) u126 126)⟩,⟨Z1095,(R u109 Z2325 109),(R Z4520 u96 96),Z6156⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6836 u92 92) u122 122),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u93 Z1485 93),(R u120 Z2817 120),(R Z5160 u112 112)⟩,⟨(R (R Z403 u80 80) u88 88),Z1821,Z3566,(R Z5532 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u120 Z2075 120),Z3874,(R (R Z5845 u112 112) u126 126)⟩,⟨Z1167,(R u45 (R u39 Z2384 39) 45),(R Z4602 u112 112),(R Z6288 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6496 u92 92),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1286 93),(R u49 Z2525 49),(R (R Z4797 u20 20) u126 126)⟩,⟨⟨Z265,(R (R Z7646 u88 88) u116 116),Z265,Z265⟩,(R u29 Z1554 29),(R Z3023 u60 60),(R (R Z5363 u20 20) u96 96)⟩,⟨(R Z511 u76 76),(R u45 (R u39 Z1873 39) 45),Z3680,(R (R Z5645 u112 112) u126 126)⟩,⟨Z936,Z2203,(R Z4172 u112 112),Z5993⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6572,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1357 u92 92) u122 122),(R u49 Z2591 49),(R (R Z4858 u96 96) u127 127)⟩,⟨⟨Z293,(R Z7770 u116 116),Z293,Z293⟩,(R u113 (R u65 Z1701 65) 113),Z3237,(R (R Z5401 u20 20) u126 126)⟩,⟨(R u16 (R u12 Z582 12) 16),Z1963,Z3760,(R (R Z5715 u96 96) u126 126)⟩,⟨Z1018,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R Z4352 u112 112),Z6084⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6680 u122 122),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1412 u123 123),Z2754,(R Z5122 u112 112)⟩,⟨(R u16 Z361 16),(R u39 Z1770 39),Z3501,(R Z5476 u112 112)⟩,⟨(R u79 (R Z776 u77 77) 79),(R u39 Z2001 39),Z3818,(R (R (R Z5752 u96 96) u126 126) u127 127)⟩,⟨Z1119,(R u45 Z2331 45),(R Z4532 u96 96),(R Z6212 u116 116)⟩⟩,⟨⟨⟨Z186,Z6848,Z186,Z186⟩,(R u93 Z1490 93),(R u120 Z2869 120),(R (R Z5186 u112 112) u127 127)⟩,⟨(R u65 Z446 65),Z1828,Z3585,(R (R Z5540 u96 96) u126 126)⟩,⟨(R Z905 u20 20),(R u109 Z2110 109),Z3878,(R (R (R Z5868 u112 112) u126 126) u127 127)⟩,⟨Z1193,(R u45 (R u39 Z2396 39) 45),(R Z4656 u112 112),Z6416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6516 u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1307,(R u49 Z2530 49),(R Z4815 u96 96)⟩,⟨⟨Z275,(R Z7688 u92 92),Z275,Z275⟩,(R u29 Z1566 29),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5371 u20 20) u96 96) u126 126)⟩,⟨(R u79 Z551 79),Z1930,Z3708,(R (R Z5658 u96 96) u112 112)⟩,⟨(R Z960 u20 20),(R Z2211 u44 44),(R Z4273 u20 20),Z6012⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6592 u122 122),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1368,(R (R Z2649 u56 56) u60 60),(R Z4889 u112 112)⟩,⟨⟨Z300,(R Z7844 u123 123),Z300,Z300⟩,Z1723,Z3335,(R (R (R Z5411 u20 20) u112 112) u127 127)⟩,⟨Z696,Z1973,Z3767,(R (R Z5720 u96 96) u112 112)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R u109 Z2313 109),(R Z4427 u96 96),Z6120⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6692 u122 122),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u12 Z1425 12),(R u120 Z2773 120),(R Z5139 u96 96)⟩,⟨Z372,Z1799,Z3531,(R (R Z5502 u112 112) u127 127)⟩,⟨(R u16 (R u12 Z794 12) 16),(R u39 Z2032 39),Z3843,(R (R Z5782 u112 112) u127 127)⟩,⟨(R Z1143 u88 88),(R u45 Z2337 45),(R (R Z4547 u96 96) u126 126),Z6244⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z7029 u123 123),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u93 Z1497 93),(R u49 Z2895 49),(R Z5330 u20 20)⟩,⟨(R u12 Z472 12),Z1837,Z3615,(R Z5567 u112 112)⟩,⟨Z921,Z2136,Z3882,(R Z5930 u116 116)⟩,⟨(R Z1198 u88 88),(R u49 Z2499 49),(R (R Z4703 u112 112) u126 126),Z6436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15797 ok15797)
