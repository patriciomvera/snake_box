import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s36865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 127554691580040) (lf 7527172396562072010796) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972369429) (lf 108862053597232) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104396091565) (lf 7305649325995941199894) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 954857689941966892) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 116560447045710) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 1130538760896692312) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880243) (lf 9076861023945032040484) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 85221278351368) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 140746615554056) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 140751984590928) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960965571011592206) (lf 963865989043896366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044953874296258696) (lf 891797948303196180) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986864231) (lf 738668409583337486) (lf 7986864231) (lf 7986864231)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 12215238702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771093) (lf 17181138992) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438291535) (lf 1107967979624726550) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11610988683) (lf 13690830915) (lf 11610988683) (lf 11610988683)) (node (lf 135802505322663) (lf 138552156323916) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647496) (lf 1130537662727225452) (lf 119311374647496) (lf 119311374647496)) (node (lf 1103514964915290292) (lf 972886377069330480) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087519248516) (lf 810742501530239006) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 14295867525) (lf 1130537656016338952) (lf 14295867525) (lf 14295867525)) (node (lf 1585320401457348696) (lf 8707908112678497615880) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002353) (lf 9076843038133824847960) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 417827) (lf 15033761888) (lf 417827) (lf 417827)) (node (lf 12249124504285601153036) (lf 1130512368188047382) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9076870068535266164902) (lf 972855590743834638) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994319) (lf 7896107279136445759534) (lf 34637904994319) (lf 34637904994319)) (node (lf 103366625961301253300994070) (lf 1098987171132375110) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374702) (lf 1153012775078117412) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1171471) (lf 963882476215304259) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 139652339056726) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 8707493781512778776584) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 1071984262045827120) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870385950048390) (lf 1144014371514466334) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023060679) (lf 85221547048972) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 738667310071709708) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1153052362329145452) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 1144030864859971668) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929465414) (lf 1130512369127571492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110232232) (lf 738671705970737172) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539277))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 16912908412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116066455) (lf 138004547862608) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577312605488242360368) (lf 1062939679261327396) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 96217938911371) (lf 810742501396021276) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548349) (lf 1080980466318344270) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 675614716265152520) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 8707836089169320017990) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 9298113863140357341214) (lf 1286299) (lf 1286299)) (node (lf 57730333810761) (lf 137998239137806) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 8707836057283482812428) (lf 7852564517) (lf 7852564517)) (lf 3244303)) (node (node (lf 127004935774343) (lf 1008905284121002028) (lf 127004935774343) (lf 127004935774343)) (node (lf 12396716465226540220488) (lf 1130512369261789222) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 68727060930637) (lf 1044916484390387732) (lf 68727060930637) (lf 68727060930637)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 7822338316140471222316) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632852) (lf 118757658394672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 130307497500845) (lf 1153011674626949142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 13422411848) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385289) (lf 140754334449752) (lf 5973385289) (lf 5973385289)) (node (lf 8389566565) (lf 7969885243834116915238) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516339626131) (lf 7822338307344378200092) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114325151) (lf 1130512367248523272) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 8707754990291166740488) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544365527102) (lf 1108013059601662032) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671546511) (lf 116560313516116) (lf 10671546511) (lf 10671546511)) (node (lf 15772262603) (lf 972858891627593748) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 8781388847497343172622) (lf 7986798631) (lf 7986798631)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 1080963977804906542) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406036) (lf 138001997496390) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110621361578709332567834670) (lf 8707908120375079010326) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112711552835723) (lf 14227767363) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220161190) (lf 15033172046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761939) (lf 1130537662861443182) (lf 761939) (lf 761939)) (node (lf 8523800663) (lf 118753162035248) (lf 8523800663) (lf 8523800663))) (node (node (lf 5838725143) (lf 9297933719155262193694) (lf 5838725143) (lf 5838725143)) (node (lf 125358017413252) (lf 140754333794312) (lf 125358017413252) (lf 125358017413252)) (node (lf 15101321433) (lf 9076861008551869251592) (lf 15101321433) (lf 15101321433)) (node (lf 1157564759124345056) (lf 1153051261475323992) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1466531) (lf 109962437705800) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 1130531059885998102) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 8707836058382994440206) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 12080930883) (lf 1543626759) (lf 1543626759)) (node (lf 91277957880799342247591950) (lf 8855401021365870575662) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311441748167) (lf 1107994368239648838) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946281) (lf 1044925280483147812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863536647) (lf 963886874261880899) (lf 43433863536647) (lf 43433863536647)) (node (lf 2056381) (lf 138554572243056) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 7969633025762309292040) (lf 1728667) (lf 1728667)) (node (lf 7986913369) (lf 140753326932016) (lf 7986913369) (lf 7986913369))) (node (node (lf 188437) (lf 116558836432926) (lf 188437) (lf 188437)) (node (lf 126458200129735) (lf 1062934733606715404) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990887) (lf 891789696731316236) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 1080987067146436704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644899552838074382) (lf 1044925283906158628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 109412288176133265261412394) (lf 8560027921910960783380) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 1376323) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 13423263816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 138005219033168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419347177) (lf 140748494864420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171597) (lf 95667980976156) (lf 1171597) (lf 1171597)) (node (lf 12685058221) (lf 1144046255204073550) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 738665111048454152) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 8781695123058330501190) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 98967590600748) (lf 1286173) (lf 1286173)) (node (lf 12101532535098593321030) (lf 137998239399950) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445)) (lf 3440925)) (node (node (lf 6715398561535624495238) (lf 12215222316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 1130522264866586662) (lf 1728595) (lf 1728595)) (node (lf 68726792233005) (lf 140747421122580) (lf 68726792233005) (lf 68726792233005)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 963864884029276204) (lf 15772016811) (lf 15772016811)) (node (lf 134704738771155) (lf 129752774836272) (lf 134704738771155) (lf 134704738771155)) (node (lf 8855504637150434525356) (lf 140747555078166) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 24740957888523) (lf 1491107) (lf 24740957888523) (lf 24740957888523)) (node (lf 1098981675319574676) (lf 131954818023496) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794713) (lf 1130534363923857512) (lf 794713) (lf 794713)) (node (lf 134706483601589) (lf 8560262118987189125158) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670533) (lf 963856087936253980) (lf 117108525670533) (lf 117108525670533)) (node (lf 680003) (lf 1130522262853320712) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 1044909887320621064) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887615) (lf 140753326932048) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15100797085) (lf 116560447733844) (lf 15100797085) (lf 15100797085)) (node (lf 1679437) (lf 1071941933398343700) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 7969741115451901263886) (lf 15638257863) (lf 15638257863)) (lf 3359023))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (node (lf 1062944631225090188) (lf 11677581358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1044943975603830854) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735783) (lf 1153051257046138902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11611119757) (lf 16107044931) (lf 11611119757) (lf 11611119757)) (node (lf 9076653868811560468630) (lf 117661971955796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 140754334629998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 135247849717808) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145171) (lf 9371729702649489375262) (lf 118209782145171) (lf 118209782145171)) (node (lf 47834058006599) (lf 698140415009931276) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248821465) (lf 1153056753664835592) (lf 17248821465) (lf 17248821465)) (node (lf 141304157569248) (lf 1153055659521900632) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1315106069256880132) (lf 1080976072030158924) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062970472097464460) (lf 1130537656955863062) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132506789388489) (lf 9076861011850404134926) (lf 132506789388489) (lf 132506789388489)) (lf 3342663))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 131953610621040) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 140754334302278) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856913457) (lf 8560181053094384680996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961593105863866925062) (lf 7526983236581629083676) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056383) (lf 1008916274136858696) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 666607514862911496) (lf 1810525) (lf 1810525)) (node (lf 974937) (lf 972886377069412422) (lf 974937) (lf 974937))) (node (node (lf 729111) (lf 138549069316126) (lf 729111) (lf 729111)) (node (lf 126458200121478) (lf 1107970729880502284) (lf 126458200121478) (lf 126458200121478)) (node (lf 1990819) (lf 891789697402585100) (lf 1990819) (lf 1990819)) (lf 3211529)) (node (node (lf 1324114368627269666) (lf 95669054717996) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 53331750412361) (lf 1071946881670430756) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 1098959680723877908) (lf 16040943819) (lf 16040943819)) (lf 3342673))) (node (node (node (lf 1188989884648439812) (lf 98967590559788) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 167133284016174) (lf 14362787926) (lf 167133284016174) (lf 167133284016174)) (node (lf 53332287348821) (lf 1044953869060997208) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753663541480) (lf 9002983975657512042532) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 1144013271868620828) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 698134917183275016) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 9076536749378697986056) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050138345532) (lf 1153052359779008582) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164998020038606860) (lf 94569274916908) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13490512009) (lf 1062934733740933134) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 9002677718788222386190) (lf 2007269) (lf 2007269)) (lf 3359007)) (node (node (lf 8486322024707295297670) (lf 112161729380396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150867) (lf 1130533259983028262) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873069) (lf 1153040261795479572) (lf 132507057873069) (lf 132507057873069)) (lf 3539291)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9371909854331165917228) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007239381) (lf 134150821412912) (lf 134705007239381) (lf 134705007239381)) (node (lf 1957999) (lf 972859988790345750) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 13422362659) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617327796375) (lf 116561923440716) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 140754334580840) (lf 123709622509769) (lf 123709622509769)) (node (lf 134705544077493) (lf 8707908129171172032550) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954848892909928580) (lf 9298122869240100470812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369674953) (lf 1130533257969762312) (lf 15369674953) (lf 15369674953)) (node (lf 17114587295) (lf 8560262102494514708488) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106302) (lf 140753998102608) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1335331) (lf 13691584588) (lf 1335331) (lf 1335331)) (node (lf 12249124504285802504266) (lf 738675561106538518) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040911015) (lf 891790796914212878) (lf 16040911015) (lf 16040911015)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 1130533262130511942) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203773452463) (lf 7305658340891777351716) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 109962102161480) (lf 112710479093893) (lf 112710479093893)) (node (lf 516139) (lf 139652204838996) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 140754334679156) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 1071975465952673840) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145159) (lf 1135006072748081182) (lf 118209782145159) (lf 118209782145159)) (node (lf 98530627489893313900199942) (lf 85221546786828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827459) (lf 6051207673089068548108) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 1153051262549065832) (lf 3219847) (lf 3219847))) (node (node (lf 99517145063557) (lf 138549740404814) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535523106831) (lf 140754333909014) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110461640) (lf 7969669061156398088212) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457353))) (node (node (node (lf 11208302727) (lf 963856087936163868) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 14228553812) (lf 131404458746023) (lf 131404458746023)) (node (lf 118211661586583) (lf 127553751547984) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129722499121) (lf 9076689887159191650340) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 11275567132) (lf 11745222795) (lf 11745222795)) (node (lf 1400987) (lf 7896161338824648720460) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 8781316786604770230280) (lf 6510321693) (lf 6510321693)) (node (lf 860249) (lf 1098987168514834502) (lf 860249) (lf 860249))) (node (node (lf 729097) (lf 963857187447881758) (lf 729097) (lf 729097)) (node (lf 44535120453641) (lf 738675560569667598) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 972854491232206860) (lf 7852597349) (lf 7852597349)) (lf 3178765)) (node (node (lf 96218610196615) (lf 12081004588) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843418185) (lf 140754334023716) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 8707754996888236507156) (lf 1941613) (lf 1941613)) (lf 3424597))) (node (node (node (lf 13490004101) (lf 11543273516) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 17047142526) (lf 16308936883) (lf 16308936883)) (node (lf 6510288983) (lf 1071975466825269336) (lf 6510288983) (lf 6510288983)) (node (lf 16577896691) (lf 8781695104366632828964) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 112160655638556) (lf 14161191059) (lf 14161191059)) (node (lf 4228243487) (lf 738675560167014408) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 1153012773199069192) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 1062968266563715152) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345229) (lf 100067236446254) (lf 14832345229) (lf 14832345229)) (node (lf 15638143177) (lf 140747891392526) (lf 15638143177) (lf 15638143177)) (node (lf 7449944167) (lf 1153003977508569102) (lf 7449944167) (lf 7449944167)) (lf 3490079)) (node (node (lf 128104447385737) (lf 123156845821996) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430134419) (lf 1107976778201088038) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091621) (lf 9076861015148939018260) (lf 139104396091621) (lf 139104396091621)) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3260771) (lf 90119) (lf 90119)) (node (lf 127554691563656) (lf 900814488709169196) (lf 127554691563656) (lf 127554691563656)) (node (lf 64327403610133) (lf 138001997414448) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057627309) (lf 738672807629848598) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 1080958479508570156) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 117659958689870) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 140751984590875) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 1153056755543883812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329107) (lf 131951865233436) (lf 1946329107) (lf 1946329107)) (node (lf 17114325175) (lf 137997836484616) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 891787498379329544) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 1062977062656868432) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399830) (lf 1080959579355742254) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663051) (lf 1130512368053829652) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 7969732108252646506510) (lf 7449927751) (lf 7449927751)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 900819992709759022) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443482325) (lf 17181925424) (lf 16443482325) (lf 16443482325)) (node (lf 69826438291503) (lf 140747555340310) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13758472331) (lf 1335374) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322647) (lf 139651667968076) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866687688) (lf 1108015261108060268) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041811574325428) (lf 1044943972181000240) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237015) (lf 94568603549726) (lf 1237015) (lf 1237015)) (node (lf 15369609349) (lf 1107970729612066824) (lf 15369609349) (lf 15369609349)) (node (lf 1585320401457348688) (lf 1153049057083326472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002337) (lf 1153049062452035672) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351843) (lf 16107503728) (lf 1351843) (lf 1351843)) (node (lf 12249124504285802504204) (lf 85222218137622) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1908841) (lf 1044913185855504398) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 918829986730311726) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215151126) (lf 1098987168984891462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341934) (lf 891802890870849572) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 25840603750411) (lf 117653516173347) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548467) (lf 131956428636256) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1152998479547695112) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 140753058463792) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 963870386419851398) (lf 109961766567966) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 118210990497927) (lf 972862741059141644) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 7969732107153134878732) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 9076897092324469669996) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 1008923975550238806) (lf 125905692565637) (lf 125905692565637)) (node (lf 100948774286038799349235726) (lf 972867689868099620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080992018976014504) (lf 7305649324896429572116) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 94569275613228) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 17047126142) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571270) (lf 130852286480464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107241) (lf 1071946878650286116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96217938911367) (lf 94568469331996) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094009373) (lf 1008923970718318670) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 7969669054559328321544) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 8781623065464292442182) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 9372026940224896368670) (lf 1302683) (lf 1302683)) (node (lf 48933703852041) (lf 891797947900542990) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 1153040261258608652) (lf 15906709733) (lf 15906709733)) (lf 3424537)) (node (node (lf 100617059360903) (lf 1080962878159061036) (lf 100617059360903) (lf 100617059360903)) (node (lf 12396716473473078771788) (lf 91269867634726) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 68727060930605) (lf 1071938082557263892) (lf 68727060930605) (lf 68727060930605)) (lf 3473751)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 8265060173910305767468) (lf 11611234443) (lf 11611234443)) (node (lf 12544308436063486623764) (lf 138003205521456) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104127393965) (lf 747680006884605974) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624500363) (lf 95668451000366) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 116561655005256) (lf 134702322458773) (lf 134702322458773)) (node (lf 729173) (lf 1062977065811017832) (lf 729173) (lf 729173)) (node (lf 8389566549) (lf 1153030367398641702) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670547) (lf 9298077833243826683932) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019320927797406) (lf 85221278613512) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6375989279) (lf 8781541966586139164680) (lf 6375989279) (lf 6375989279)) (node (lf 115457101795695841518534718) (lf 140753058463824) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966579351) (lf 138550546071676) (lf 14966579351) (lf 14966579351)) (node (lf 13758980235) (lf 1044920335634071572) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 9002749776382260445198) (lf 6912794663) (lf 6912794663)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1144014372588208174) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 972886381565771846) (lf 1761367) (lf 1761367)) (node (lf 110620845065368920025317422) (lf 1153049058022850582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537246853) (lf 14362001475) (lf 10537246853) (lf 10537246853)) (node (lf 1107989974220161174) (lf 16107044942) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 1108016360619688046) (lf 761931) (lf 761931)) (node (lf 7986798679) (lf 127550328799280) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659591) (lf 95668115193886) (lf 5838659591) (lf 5838659591)) (node (lf 125358554284164) (lf 698136016963354636) (lf 125358554284164) (lf 125358554284164)) (node (lf 17248821471) (lf 1153051256106614792) (lf 17248821471) (lf 17248821471)) (node (lf 141304291885296) (lf 9003083083436616695896) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1351717) (lf 963880282695057480) (lf 1351717) (lf 1351717)) (node (lf 15906611405) (lf 1062934734277804054) (lf 15906611405) (lf 15906611405)) (node (lf 132506789404873) (lf 8781623034677966864398) (lf 132506789404873) (lf 132506789404873)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 774708756574732316) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 9371909855430677545006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 1130538759688732742) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856946257) (lf 140748494602276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43433863667727) (lf 1144030862041055299) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564851) (lf 139654083887216) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 8707502788712033533960) (lf 2056395) (lf 2056395)) (node (lf 974965) (lf 1108016358136594480) (lf 974965) (lf 974965))) (node (node (lf 5972877333) (lf 117658348077086) (lf 5972877333) (lf 5972877333)) (node (lf 117661167575174) (lf 1071941932861472780) (lf 117661167575174) (lf 117661167575174)) (node (lf 1892515) (lf 76971183046668) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 1144046258022760560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535523156041) (lf 1044925281758674980) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960235) (lf 747678907372978196) (lf 16040960235) (lf 16040960235)) (lf 3211601))) (node (node (node (lf 1122313) (lf 109962438402120) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 13691699276) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061472918) (lf 17181139024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153054011731837160) (lf 8560262117887677497380) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171593) (lf 783712102304301084) (lf 1171593) (lf 1171593)) (node (lf 12685058205) (lf 8265105231896812109908) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 7969732104954111623176) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 1153049061244076102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 33537050976269) (lf 11544100908) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101532535098593320968) (lf 972862741193359374) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16443613413) (lf 6051198666989325418510) (lf 16443613413) (lf 16443613413)) (lf 3473693)) (node (node (lf 8486322024707362447522) (lf 100067101491244) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5839167571) (lf 1044926383417786406) (lf 5839167571) (lf 5839167571)) (node (lf 110016382146554406048989228) (lf 8560262109091584475156) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440987)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 1008900880974069804) (lf 15771984011) (lf 15771984011)) (node (lf 119311307530389) (lf 138004547862576) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368015970476) (lf 891795194960723990) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42333143932939) (lf 1491011) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098977826827436180) (lf 138551887888456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729161) (lf 1099005862830047336) (lf 729161) (lf 729161)) (node (lf 139104664461525) (lf 8707836071577133973542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136348821) (lf 1080949679992717340) (lf 117110136348821) (lf 117110136348821)) (node (lf 14295867593) (lf 1044920334828765192) (lf 14295867593) (lf 14295867593)) (node (lf 15101321375) (lf 1062924286098538504) (lf 15101321375) (lf 15101321375)) (node (lf 140204310388959) (lf 1108016358136594512) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1843359) (lf 117659959361622) (lf 1843359) (lf 1843359)) (node (lf 44535388921869) (lf 1130537656821645332) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257831) (lf 1153012773601722382) (lf 15638257831) (lf 15638257831)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674252) (lf 116559910174766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254295) (lf 1044943973456347206) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192058031) (lf 1153052356557783062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758603405) (lf 16912449603) (lf 13758603405) (lf 13758603405)) (node (lf 516157) (lf 123159530176596) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130538762775740532) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 17180524592) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615985488007) (lf 12080889886) (lf 100615985488007) (lf 100615985488007)) (node (lf 56630687948871) (lf 738675560435449868) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214564942040) (lf 1152999579327774732) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1153056759033544792) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 116559507521614) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535523139655) (lf 1107970730551590934) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388457) (lf 1153052356020912142) (lf 132506789388457) (lf 132506789388457)) (lf 3375433))) (node (node (node (lf 4765048839) (lf 900805692213190684) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 13423247432) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 118757658394704) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856716849) (lf 8707755005684329529380) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961593105864873598986) (lf 7822131141761518780444) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466539) (lf 8855446071655795523656) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 666607517010395144) (lf 6510321749) (lf 6510321749)) (node (lf 7852597337) (lf 1044943972181082182) (lf 7852597337) (lf 7852597337))) (node (node (lf 172041) (lf 139648580960286) (lf 172041) (lf 172041)) (node (lf 1646665) (lf 1130538755796418572) (lf 1646665) (lf 1646665)) (node (lf 1089999768121016482) (lf 7969885229540465754124) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3227913)) (node (node (lf 10847144907794593103878) (lf 7527055302971760164908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843434569) (lf 1098968479434702884) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943787) (lf 140747420860436) (lf 16040943787) (lf 16040943787)) (lf 3277139))) (node (node (node (lf 11342520455) (lf 98967589773356) (lf 11342520455) (lf 11342520455)) (node (lf 167133284016172) (lf 15033876576) (lf 167133284016172) (lf 167133284016172)) (node (lf 5973401685) (lf 1130531064315183192) (lf 5973401685) (lf 5973401685)) (node (lf 140753663525096) (lf 9076770951952484466724) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 12215091228) (lf 1543675923) (lf 1543675923)) (node (lf 16980091037) (lf 698136016694919176) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 747672310303211528) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 1153055658313941062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 1008900885806055468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128107668906183) (lf 1071941932995690510) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 1153002877996924942) (lf 16443547813) (lf 16443547813)) (lf 3408159)) (node (node (lf 92919941079177) (lf 11543363628) (lf 92919941079177) (lf 92919941079177)) (node (lf 16309199059) (lf 1071947981182058534) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639757) (lf 8707908119275567382548) (lf 139104127639757) (lf 139104127639757)) (lf 3318163)))) (node (node (node (node (lf 729663413244969092) (lf 3285391) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926672416805) (lf 9371954890327439704108) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237781) (lf 138005084799024) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826572574799) (lf 1044917583902015510) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797112474035109892) (lf 13423108168) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135801968418983) (lf 117661435084876) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493385) (lf 1071986464089030764) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513980628) (lf 9076861025044543668262) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087519248530) (lf 11275583518) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 14295834757) (lf 1071941932593037320) (lf 14295834757) (lf 14295834757)) (node (lf 1843297) (lf 8707836055084459556872) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 8707908156658962727000) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 1376334) (lf 303139) (lf 303139)) (node (lf 12249052440094493458444) (lf 747682760361295894) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781959) (lf 7969885230639977381902) (lf 16577781959) (lf 16577781959)) (lf 3211569))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (node (lf 26941189349391) (lf 138550143057966) (lf 26941189349391) (lf 26941189349391)) (node (lf 65427317907527) (lf 1071965573368102982) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144046262788374758) (lf 747687703466000420) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835717) (lf 963880277192015907) (lf 112711552835717) (lf 112711552835717)) (node (lf 516123) (lf 123159664394326) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 140754334695542) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 1098997064119550000) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 819742003734659206) (lf 12215107614) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 98531217785703672605851654) (lf 137998104920076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843843) (lf 675616915288408076) (lf 843843) (lf 843843)) (node (lf 3227907) (lf 1153052362060709992) (lf 3227907) (lf 3227907))) (node (node (lf 125906229469349) (lf 139649252048974) (lf 125906229469349) (lf 125906229469349)) (node (lf 61028331806735) (lf 747687708499165220) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461608) (lf 8707538824106122330132) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391821))) (node (node (node (lf 13355786375) (lf 1080949679992627228) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 14362771542) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 138004279394384) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129454063665) (lf 1153030367264423972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671480967) (lf 92369446354972) (lf 10671480967) (lf 10671480967)) (node (lf 2056363) (lf 9298113888429124780108) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1153002877594271752) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 1107994367903793222) (lf 1024123) (lf 1024123))) (node (node (lf 1261056275651919880) (lf 1080950779504345118) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 57730333745223) (lf 747682759824424974) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 1062926485121794060) (lf 7047258149) (lf 7047258149)) (lf 3195149)) (node (node (lf 127005338443943) (lf 918833291573428268) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192781) (lf 91269867372582) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478797) (lf 9002902902068126203924) (lf 68726792478797) (lf 68726792478797)) (lf 3539285))) (node (node (node (lf 13490266249) (lf 900814494413422636) (lf 13490266249) (lf 13490266249)) (node (lf 12282388627) (lf 109963377229896) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 1130534362850115672) (lf 5973401673) (lf 5973401673)) (node (lf 16443662547) (lf 9003056033251550101540) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 10469621788) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 1130493675550572552) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 74772159791112) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131196) (lf 1071975465952673872) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414155484147122316) (lf 11678318638) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564270217) (lf 140754333843470) (lf 14564270217) (lf 14564270217)) (node (lf 7986815079) (lf 6125057700878335901710) (lf 7986815079) (lf 7986815079)) (lf 3522847)) (node (node (lf 92919873962120) (lf 131952938975276) (lf 92919873962120) (lf 92919873962120)) (node (lf 16309182611) (lf 1130538757541249062) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823949) (lf 1153051256911921172) (lf 132507057823949) (lf 132507057823949)) (lf 3473761))))) (node (node (node (node (node (lf 548871) (lf 3309923) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 7822320301741961707564) (lf 1400875) (lf 1400875)) (node (lf 12544308438262711230546) (lf 10402529328) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104127590605) (lf 7969732112650693017622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624254603) (lf 11677319203) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 1080981570527821910) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 140751985139800) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 972868784883105830) (lf 2007157) (lf 2007157))) (node (node (lf 1946329093) (lf 138548935098396) (lf 1946329093) (lf 1946329093)) (node (lf 12819226783) (lf 891797947497889800) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 7969885227341442498568) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 1071984262045827152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777399822) (lf 1474728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 85222083919892) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 8560027918612425900046) (lf 7449927719) (lf 7449927719)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 100067235708974) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832803989) (lf 108862053679174) (lf 14832803989) (lf 14832803989)) (node (lf 61029808201775) (lf 8781623039076013375510) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 95118293049483) (lf 639043) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968320663) (lf 14227767374) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 140753327317100) (lf 123159866671304) (lf 123159866671304)) (node (lf 2023543) (lf 1062958370958917680) (lf 2023543) (lf 2023543))) (node (node (lf 2080563219) (lf 7527046288075924013086) (lf 2080563219) (lf 2080563219)) (node (lf 125358554317000) (lf 1130538755527983112) (lf 125358554317000) (lf 125358554317000)) (node (lf 1585320401457315920) (lf 8781713103371979554824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358904033) (lf 8781713147352444665944) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1368227) (lf 16912810108) (lf 1368227) (lf 1368227)) (node (lf 15906480331) (lf 1130522263792844822) (lf 15906480331) (lf 15906480331)) (node (lf 7584161893) (lf 140747018469390) (lf 7584161893) (lf 7584161893)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 963865983540903982) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511405016791359471638) (lf 1130537660177088582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144045712696983726) (lf 90165322580004) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43432789794827) (lf 117653516173379) (lf 43432789794827) (lf 43432789794827)) (node (lf 1548459) (lf 138553498501216) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 5460875831733246869512) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 1071986461069115440) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026205551422750854) (lf 112160789856286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 127007083520135) (lf 1044920335097200652) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876131) (lf 8560027917512914272268) (lf 1876131) (lf 1876131)) (lf 3449251)) (node (node (lf 125906229436549) (lf 1080981569588297814) (lf 125906229436549) (lf 125906229436549)) (node (lf 100949364644900102929465358) (lf 1130522264732368932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 738671708118220820) (lf 1925227) (lf 1925227)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 95668787241006) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 963882482523619404) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 138004682096720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363565) (lf 1098968476817162276) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 783713206178758790) (lf 7379472334386467536924) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107757) (lf 1080981565829988430) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 8707538817509052563464) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 9076770970644182138950) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 9372080983420424912926) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 1130512367651176462) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 127005875364007) (lf 1135006073687605292) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078771784) (lf 137999850012710) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722466349) (lf 1098959680724140052) (lf 62129722466349) (lf 62129722466349)) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 8855355984270085161004) (lf 15772000427) (lf 15772000427)) (node (lf 12544308438262711230484) (lf 127553751547952) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9298240007368016167116) (lf 82468741185558) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7453250302387237781643) (lf 1474723) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 117661166649416) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288969) (lf 1130533264412213352) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 972868784883367974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283283) (lf 9371864809538799108124) (lf 117110136283283) (lf 117110136283283)) (node (lf 581699) (lf 137997836746760) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 1153030365385375752) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953199) (lf 1071986461069115472) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8191210140077751713934) (lf 1491112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772246155) (lf 1130531059751780372) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 9076536752677232869390) (lf 16040927463) (lf 16040927463)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 109962840309806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254355) (lf 972886379418288198) (lf 65426915254355) (lf 65426915254355)) (node (lf 140203907735787) (lf 8781713111068560949270) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988677) (lf 15033720928) (lf 11610988677) (lf 11610988677)) (node (lf 1107986125593821334) (lf 16912449614) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778323) (lf 1130538762373087342) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 129749620490288) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488019) (lf 783713201815928862) (lf 100615985488019) (lf 100615985488019)) (node (lf 125358554316932) (lf 698139315498287116) (lf 125358554316932) (lf 125358554316932)) (node (lf 15101305049) (lf 1153052355618258952) (lf 15101305049) (lf 15101305049)) (node (lf 141304291885280) (lf 1153052360986968152) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1315075282931302404) (lf 1080973873006903368) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14832738445) (lf 1071941933532561430) (lf 14832738445) (lf 14832738445)) (node (lf 132506789404841) (lf 1153040261392826382) (lf 132506789404841) (lf 132506789404841)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 98966986522652) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 1491124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110881991) (lf 140750777180230) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946225) (lf 891802891542118436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961448981879698046982) (lf 810734804814512156) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564843) (lf 139654889193596) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1152999579059339272) (lf 1663131) (lf 1663131)) (node (lf 7986815065) (lf 140753461166128) (lf 7986815065) (lf 7986815065))) (node (node (lf 188425) (lf 123155906297886) (lf 188425) (lf 188425)) (node (lf 126457260597382) (lf 1130534357749841932) (lf 126457260597382) (lf 126457260597382)) (node (lf 1990891) (lf 972854491231944716) (lf 1990891) (lf 1990891)) (lf 3383707)) (node (node (lf 1368103) (lf 1144052855092527228) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 1130531060825522212) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726091) (lf 81369229557780) (lf 15906726091) (lf 15906726091)) (lf 3244369))) (node (node (node (lf 4899020807) (lf 11275624526) (lf 4899020807) (lf 4899020807)) (node (lf 1369155862660497452) (lf 1491022) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076798001593970114710) (lf 17181925456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507124990184) (lf 8707836070477622345764) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1155209) (lf 12080873500) (lf 1155209) (lf 1155209)) (node (lf 16980091061) (lf 9372026971011221946454) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 8560027915313891016712) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347516) (lf 9076861042636729712710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478164980977407000588) (lf 900814494748966956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14564270279) (lf 1044920335231418382) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 666610815545278478) (lf 1941733) (lf 1941733)) (lf 3490077)) (node (node (lf 8486285992611741450374) (lf 1008906383632629804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7718232147) (lf 1130531060959739942) (lf 7718232147) (lf 7718232147)) (node (lf 139104396091627) (lf 8781623037976501747732) (lf 139104396091627) (lf 139104396091627)) (lf 3473755)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1080958476085739564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443416787) (lf 130852286480432) (lf 16443416787) (lf 16443416787)) (node (lf 9298226494919463764140) (lf 7969885235038023893014) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957888517) (lf 12214452291) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002857884217955877012) (lf 139651399532616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 1108013062084804712) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461493) (lf 8781623047872106397734) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 8855392004271011168284) (lf 117110136283269) (lf 117110136283269)) (node (lf 15369609417) (lf 1130531058946473992) (lf 15369609417) (lf 15369609417)) (node (lf 17114587351) (lf 1071931485487497224) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388927) (lf 140753461166160) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1843357) (lf 131953610522736) (lf 1843357) (lf 1843357)) (node (lf 59928551710733) (lf 1130538756333289492) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 972855590743572494) (lf 16577847527) (lf 16577847527)) (lf 3506479))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426781003847) (lf 1130531063107223622) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203907735727) (lf 1153055655092715542) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758734477) (lf 17046986878) (lf 13758734477) (lf 13758734477)) (node (lf 499739) (lf 131955623329876) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 140753864188020) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 1044953867785797680) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118208171532423) (lf 98966650339358) (lf 118208171532423) (lf 118208171532423)) (node (lf 47834057990151) (lf 747682759690207244) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 666609716033650700) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 8781713156148537688168) (lf 3187075) (lf 3187075))) (node (node (lf 95119098552453) (lf 117659019165774) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535523139599) (lf 1130538756467507222) (lf 44535523139599) (lf 44535523139599)) (node (lf 128108474212521) (lf 675621311187435540) (lf 128108474212521) (lf 128108474212521)) (lf 3408201))) (node (node (node (lf 9597689991) (lf 85767142006812) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 13691682892) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 118755510911056) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722695761) (lf 8781541981979301953572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9961593105864873598982) (lf 9297870667660967264284) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1466523) (lf 1080976068271784012) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 7969660047360073564168) (lf 6510321741) (lf 6510321741)) (node (lf 958569) (lf 1062958370958999622) (lf 958569) (lf 958569))) (node (node (lf 5972860937) (lf 918821190637289502) (lf 5972860937) (lf 5972860937)) (node (lf 48933703852103) (lf 698140415144149006) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 8707754992490189996044) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 1324114368157466630) (lf 783720898397323308) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62128917192783) (lf 1107975678689460260) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 891794095449096212) (lf 15772246187) (lf 15772246187)) (lf 3375445))) (node (node (node (lf 13490004103) (lf 11543085091) (lf 13490004103) (lf 13490004103)) (node (lf 12282405043) (lf 16107618416) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 1062968269717995608) (lf 5973401685) (lf 5973401685)) (node (lf 1990771) (lf 1153040262869221412) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 100066027749404) (lf 10134659219) (lf 10134659219)) (node (lf 1135011022027194524) (lf 698139315229851656) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16980353229) (lf 7969741112153366380552) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 1153056757825585222) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312397) (lf 1080958479844114476) (lf 10537312397) (lf 10537312397)) (node (lf 119310502125705) (lf 1130534357884059662) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 6051207674188580175886) (lf 1876133) (lf 1876133)) (lf 3440927)) (node (node (lf 128104447402149) (lf 116559775957036) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916691) (lf 1130534359494672422) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 9003056024455457079316) (lf 139104127639725) (lf 139104127639725)) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 9298239971626505338924) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443449557) (lf 135250333057072) (lf 16443449557) (lf 16443449557)) (node (lf 69826572574767) (lf 1062931982679932950) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797121270128132100) (lf 13422362691) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968418967) (lf 123158993305676) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905638600) (lf 1130534364192292972) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041812513980596) (lf 1153052357631524902) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087049461892) (lf 900812295054622750) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15369576581) (lf 1130534357481406472) (lf 15369576581) (lf 15369576581)) (node (lf 12986944728738600517712) (lf 8781623031379431981064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 8781695132953935151192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 319523) (lf 14228455508) (lf 319523) (lf 319523)) (node (lf 12249124497688531386380) (lf 85222217875478) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577781927) (lf 8560181040999756775438) (lf 16577781927) (lf 16577781927)) (lf 3244337))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 139649654702126) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 1071965571220619334) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 7969741127546529169444) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552966797) (lf 1080973872671359048) (lf 112711552966797) (lf 112711552966797)) (node (lf 1007679) (lf 131955757547606) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 630578719991365640) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 140751984590896) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 963857191810515078) (lf 100066161967134) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 98531217821732469624815622) (lf 891797947766325260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 7969669056758351577100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 9076897090125446414440) (lf 3260675) (lf 3260675))) (node (node (lf 125905424130181) (lf 963886879764824148) (lf 125905424130181) (lf 125905424130181)) (node (lf 43435743043599) (lf 90170355744804) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855486620552901755048) (lf 1153003977911222292) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 774708756708950046) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 15033860192) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804653068487) (lf 129752774836304) (lf 135804653068487) (lf 135804653068487)) (node (lf 13577312605488510992464) (lf 972867685371740196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222791) (lf 963862689703706652) (lf 11745222791) (lf 11745222791)) (node (lf 2056347) (lf 9298122895628379537484) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 675614714117668872) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 140750776565830) (lf 1040507) (lf 1040507))) (node (node (lf 237595) (lf 1134993975838097438) (lf 237595) (lf 237595)) (node (lf 48933166964745) (lf 1130494775464869902) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 140746884251660) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 100616656707719) (lf 98967589863468) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192777) (lf 137999849750566) (lf 62128917192777) (lf 62128917192777)) (node (lf 68726792478765) (lf 1153030366190682132) (lf 68726792478765) (lf 68726792478765)) (lf 3359063))) (node (node (node (lf 900812293645844612) (lf 918828892922937388) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308953267) (lf 1080973873946427464) (lf 16308953267) (lf 16308953267)) (node (lf 5973401673) (lf 1098997064589541464) (lf 5973401673) (lf 5973401673)) (node (lf 16443662515) (lf 9076843009546522525732) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 8523341855) (lf 747682759421771784) (lf 8523341855) (lf 8523341855)) (node (lf 6510338127) (lf 972852292208689160) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513900345000124) (lf 1098997064119550032) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 900815594260594734) (lf 1302559) (lf 1302559)) (node (lf 15638012041) (lf 738675560972320788) (lf 15638012041) (lf 15638012041)) (node (lf 7047274567) (lf 738668407435853838) (lf 7047274567) (lf 7047274567)) (lf 3178789)) (node (node (lf 127554691580068) (lf 138550008840236) (lf 127554691580068) (lf 127554691580068)) (node (lf 1089988771796639890) (lf 140748629696550) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507057823917) (lf 6125057705276382412822) (lf 132507057823917) (lf 132507057823917)) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 8855337969871575646252) (lf 3154485291) (lf 3154485291)) (node (lf 12544200349672429731860) (lf 16844980272) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104127590573) (lf 8560027923010472411158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 112163608428616) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 140751984877656) (lf 5973385289) (lf 5973385289)) (node (lf 8389566579) (lf 140748628820006) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704491029) (lf 139648446742556) (lf 5704491029) (lf 5704491029)) (node (lf 17114325167) (lf 891787501265010696) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 8560181037701221892104) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902398014) (lf 1099005860212703312) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86441664369572064459407374) (lf 109963243749448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5167996939) (lf 972862741596012564) (lf 5167996939) (lf 5167996939)) (node (lf 7986798663) (lf 8707601871202370748430) (lf 7986798663) (lf 7986798663)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 963870387493060654) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443416725) (lf 108859906195526) (lf 16443416725) (lf 16443416725)) (node (lf 69826438094895) (lf 1153040261929697302) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112710479093899) (lf 14227767331) (lf 112710479093899) (lf 112710479093899)) (node (lf 855784546461073558) (lf 14362001486) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778333) (lf 1099009161364930670) (lf 778333) (lf 778333)) (node (lf 8523800691) (lf 140750776483888) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080563207) (lf 8264916051025648255006) (lf 2080563207) (lf 2080563207)) (node (lf 116561924391044) (lf 140747891343368) (lf 116561924391044) (lf 116561924391044)) (node (lf 1585320401323098192) (lf 9003074032256896827400) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224686305) (lf 9076861052532334362712) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1400995) (lf 17047027838) (lf 1400995) (lf 1400995)) (node (lf 13758980237) (lf 1044920335768289302) (lf 13758980237) (lf 13758980237)) (node (lf 7584161865) (lf 8560262105793049591822) (lf 7584161865) (lf 7584161865)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169894) (lf 1080959575597367342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215052822) (lf 1107994370387132486) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1974385) (lf 972867685371478052) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794823) (lf 139646433083459) (lf 43432789794823) (lf 43432789794823)) (node (lf 1548443) (lf 139653010145376) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 639585919246123016) (lf 2056403) (lf 2056403)) (node (lf 7986913385) (lf 1108015258624950320) (lf 7986913385) (lf 7986913385))) (node (node (lf 1543675913) (lf 10603839518) (lf 1543675913) (lf 1543675913)) (node (lf 127008023044231) (lf 1130531059214909452) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925351) (lf 1153011673955860492) (lf 1925351) (lf 1925351)) (lf 3482023)) (node (node (lf 8412490009117514285188) (lf 1144031964371599446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644900102929432590) (lf 1044925280483049499) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 7969732111551181389844) (lf 7449976939) (lf 7449976939)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 1376419) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 139650057355342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 138005084799056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363561) (lf 1107975676206120996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9597722761) (lf 7527046286976412385308) (lf 9597722761) (lf 9597722761)) (node (lf 8389107741) (lf 1144031961552699470) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 1153003977105915912) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 1153040265150922822) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 783720904437121068) (lf 1269899) (lf 1269899)) (node (lf 57730333745161) (lf 85221681266702) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908965) (lf 1153049057351761932) (lf 1908965) (lf 1908965)) (lf 3391773)) (node (node (lf 127005875298439) (lf 1144013272942362668) (lf 127005875298439) (lf 127005875298439)) (node (lf 12396716473473078755400) (lf 972868789379727398) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68726792429645) (lf 1107966880113098772) (lf 68726792429645) (lf 68726792429645)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 9371864818334892130348) (lf 11745452171) (lf 11745452171)) (node (lf 14564368595) (lf 138004279394352) (lf 14564368595) (lf 14564368595)) (node (lf 9298240007368016167084) (lf 972859988790083606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 1474627) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 123158724870216) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288969) (lf 1071984265065775208) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 140748629082150) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 954848888547295260) (lf 99516339626117) (lf 99516339626117)) (node (lf 614467) (lf 972862740790706184) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 972852292208951304) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953183) (lf 1108015258624950352) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1302685) (lf 109963377967176) (lf 1302685) (lf 1302685)) (node (lf 128656552321162) (lf 1062934734143586324) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577798375) (lf 1153011674090078222) (lf 16577798375) (lf 16577798375)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674276) (lf 112161863598126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254343) (lf 1130522267014070342) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192090799) (lf 9076861016248450646038) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758472325) (lf 15033172035) (lf 13758472325) (lf 13758472325)) (node (lf 1107989974220062870) (lf 17046683726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 140753461534830) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 130849266335792) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532435) (lf 8855220868584682405918) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630279) (lf 1130484879725854732) (lf 1630279) (lf 1630279)) (node (lf 17248821469) (lf 1153055654153191432) (lf 17248821469) (lf 17248821469)) (node (lf 141304291786976) (lf 9076897081329353392216) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10773348923200854310916) (lf 963882481718313036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906480269) (lf 1130534358420930582) (lf 15906480269) (lf 15906480269)) (node (lf 128108608430249) (lf 1153049057485979662) (lf 128108608430249) (lf 128108608430249)) (lf 3293511))) (node (node (node (lf 2617434119) (lf 100066027659292) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943849737030778894) (lf 12215287886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881943) (lf 140750776918086) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856913489) (lf 7969885242734605287460) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961593097067773902854) (lf 86871887822876) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564827) (lf 963880277192065096) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 5534689829625983565832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 974953) (lf 140753998102576) (lf 974953) (lf 974953))) (node (node (lf 5972877321) (lf 131951999451166) (lf 5972877321) (lf 5972877321)) (node (lf 1035945575462789254) (lf 1130537656284774412) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925283) (lf 140746883989516) (lf 1925283) (lf 1925283)) (lf 3178761)) (node (node (lf 1324083581831888902) (lf 810743601981407276) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 62127843434573) (lf 1062939682415673380) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726059) (lf 972858889278455828) (lf 15906726059) (lf 15906726059)) (lf 3293521))) (node (node (node (lf 4899020805) (lf 783720904101576748) (lf 4899020805) (lf 4899020805)) (node (lf 1369155862660497452) (lf 14228570196) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1777753) (lf 1044953871208480856) (lf 1777753) (lf 1777753)) (node (lf 140753663541484) (lf 8781623046772594769956) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9530605704) (lf 98966516121628) (lf 9530605704) (lf 9530605704)) (node (lf 12684992669) (lf 9372081014206750490710) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 8707601867903835865096) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675216444) (lf 1153051260267364422) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478164998020038606868) (lf 918828893258481708) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15638012103) (lf 1130531059349127182) (lf 15638012103) (lf 15638012103)) (node (lf 15906676901) (lf 8707529813608332689422) (lf 15906676901) (lf 15906676901)) (lf 3522845)) (node (node (lf 8486322021408760414342) (lf 109962706092076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438002440724053245970) (lf 1062940781927301158) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057873101) (lf 9002983966861419020308) (lf 132507057873101) (lf 132507057873101)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8855392013067104190508) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 138004682096688) (lf 14295916693) (lf 14295916693)) (node (lf 9298240007367613317292) (lf 1153030366324899862) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42333143932933) (lf 116560447045699) (lf 42333143932933) (lf 42333143932933)) (node (lf 1098981675319459988) (lf 13690847308) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311441764553) (lf 1130538761970434152) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664330421) (lf 1153040263003439142) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 810733704834072708) (lf 9298113862040845713436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13758963845) (lf 1062934733338279944) (lf 13758963845) (lf 13758963845)) (node (lf 14967038111) (lf 140746615816200) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106334) (lf 140753863868496) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15033680028) (lf 13423149128) (lf 15033680028) (lf 15033680028)) (node (lf 59928820162573) (lf 140754333892628) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 140747018207246) (lf 16040911047) (lf 16040911047)) (lf 3522863))) (node (node (node (lf 1155205) (lf 3473789) (lf 1155205) (lf 1155205)) (node (lf 1062952877763625100) (lf 123156980039726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 47834326425623) (lf 1062958374113345606) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773485231) (lf 1153056754604359702) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 17046683715) (lf 95118293049477) (lf 95118293049477)) (node (lf 1007677) (lf 138552693194836) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 140753863925876) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 1062968266563715120) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782210711) (lf 954862087652933662) (lf 118209782210711) (lf 118209782210711)) (node (lf 98531217821735768226848834) (lf 1130494775330652172) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876645) (lf 7969660049559096819724) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 9076861061328427384936) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 131952670539854) (lf 125905692598437) (lf 125905692598437)) (node (lf 61028331806791) (lf 140747891458070) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789159081) (lf 675621313334919188) (lf 132506789159081) (lf 132506789159081)) (lf 3424585))) (node (node (node (lf 10134560903) (lf 954848888547205148) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 1474638) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804116164807) (lf 138003205521488) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129722695729) (lf 9002902910864219226148) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480971) (lf 98967322066972) (lf 10671480971) (lf 10671480971)) (node (lf 2056371) (lf 1135019264605536332) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 8707529810309797806088) (lf 8389402717) (lf 8389402717)) (node (lf 958553) (lf 1071965570347958342) (lf 958553) (lf 958553))) (node (node (lf 729109) (lf 9298077834343338311710) (lf 729109) (lf 729109)) (node (lf 57729796874311) (lf 1130485979371716622) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 1153030365653811212) (lf 7315726437) (lf 7315726437)) (lf 3326217)) (node (node (lf 100617059377319) (lf 8264925065921484406828) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750395977) (lf 140748495478820) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 7969885233938512265236) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391829))) (node (node (node (lf 11342520453) (lf 11544059948) (lf 11342520453) (lf 11342520453)) (node (lf 12148170899) (lf 16912924796) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 1071975468972752984) (lf 6510288983) (lf 6510288983)) (node (lf 7852679251) (lf 8707908128071660404772) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 698140414741495816) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 8707610875103090622472) (lf 14832738461) (lf 14832738461)) (node (lf 141304224653533) (lf 1044953867785797712) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684861581) (lf 98967724818478) (lf 12684861581) (lf 12684861581)) (node (lf 128106595147913) (lf 1107970730014720014) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 675618014800035854) (lf 1892455) (lf 1892455)) (lf 3473695)) (node (node (lf 128104447402121) (lf 117659287601196) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309215443) (lf 1130537658029604902) (lf 16309215443) (lf 16309215443)) (node (lf 130307900154029) (lf 1153049057888632852) (lf 130307900154029) (lf 130307900154029)) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 12081020974) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564368533) (lf 138005219033136) (lf 14564368533) (lf 14564368533)) (node (lf 62129856700463) (lf 1071939182068891670) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10537246859) (lf 13690830883) (lf 10537246859) (lf 10537246859)) (node (lf 105015642742935) (lf 131955086458956) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687700) (lf 1099008061853302892) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041812513849524) (lf 108857020432432) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7822230220957683957892) (lf 963862689837924382) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15369674957) (lf 1098963530357309448) (lf 15369674957) (lf 15369674957)) (node (lf 12986944728738600517712) (lf 1153040260990173192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 9003056061838852423768) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 14362673238) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947084) (lf 891797948437413910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1153030365788028942) (lf 15503777959) (lf 15503777959)) (lf 3309873))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 900815588220796974) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151174) (lf 1130534361642156102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 8560036937906308562980) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7527046286980775231620) (lf 954875276826345539) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 94905178124558540946620442) (lf 138552827412566) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 7969624018563054534664) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 1062977062656868400) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870386419851410) (lf 1080963976731164702) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 98531217821735768159698950) (lf 1130512367516958732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 7305649320498383061004) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 9076870070726705397868) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 1080980470076670036) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028197523471) (lf 891802896575283236) (lf 61028197523471) (lf 61028197523471)) (node (lf 1049465172316979368) (lf 6125057704176870785044) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490125))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 16107602032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122609976533143) (lf 129750627352656) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312605488510795824) (lf 1044925280483409956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745353871) (lf 1144006674798854172) (lf 11745353871) (lf 11745353871)) (node (lf 9224227824150015983770) (lf 9298239989218691383372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 7305586267904576503816) (lf 6241820701) (lf 6241820701)) (node (lf 1007723) (lf 8560262136579375169606) (lf 1007723) (lf 1007723))) (node (node (lf 253979) (lf 1144001175227056158) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 85221681004558) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 8560262104693537964044) (lf 7315693605) (lf 7315693605)) (lf 3293453)) (node (node (lf 127005875314855) (lf 954862088592457772) (lf 127005875314855) (lf 127005875314855)) (node (lf 12396644407632502292552) (lf 891803996086911014) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129722662989) (lf 972858889278717972) (lf 62129722662989) (lf 62129722662989)) (lf 3408215))) (node (node (node (lf 1006739467) (lf 94568939372588) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 963882482657837132) (lf 16308920467) (lf 16308920467)) (node (lf 729175) (lf 1108004263844298840) (lf 729175) (lf 729175)) (node (lf 16577880275) (lf 1153049058962374692) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292335) (lf 1130494775062216712) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 1044909887320358920) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 1108004263508508752) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 34636696838159) (lf 95668786544686) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107668906121) (lf 85222083657748) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 7305649321597894688782) (lf 7047274535) (lf 7047274535)) (lf 3195173)) (node (node (lf 1044928033423917192) (lf 139649520484396) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1744981) (lf 140754334040102) (lf 1744981) (lf 1744981)) (node (lf 139104396091597) (lf 738672805482364950) (lf 139104396091597) (lf 139104396091597)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p36865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c435f82390e063914734870d1cc6171c32685830c51431e85f90c380e21d543f9878b217542fe00e8021218542de2c5819d008e42fc70190c5216e1d52862c071028e0074861cdc5083e159c860c379065542fe2c5819d008e07543c2882b0e9e01c40a9801d212237140ba841f202142f611e81d2a17706742c581d4a17308e407250b78fe61e2c0ea50b582ea00cc80850b3861a161c217833ca16314c425150af801215c4856c41d065542ae20f8118a147428c24f50a980ca429e0a68e02a14b1fcc3c550a38a6239a2227c54d0c89112e227844b099d428680f8806a13f08fc0e9509d8c1e153434d509b82b2397284cc6bd0c6e154a235c371205911a623484bd08d53ed60338fb4a12f0fc423350958cf215c42a950938ae2107481750918046007c6a0508f8b0e10f419e508d8fe61d52845c05700f90abe2cd805b069d0ab615682cb055d42262b285bea02b066c80a5079833a41e2843c2390c8142160ce823d03a6420e06690818f1241fe4138760a0fb114c1a7507b801204f283cc57f009e075283bc06106990a5e0dc811505270a5c16182929f27019c7c9507588a20d22351ca6105ca27620a1c4b909660c0c38d413f8286004c09f469f81ea045a30bc6a30a861a7a309c6170a82184a3c7c8250f1d41ce2ba81caa0e30a940fe506f882e133a836c5cb0c7941ae33c869ca0d319e42b8869ca0cf0c0418281f0a0bf0bfc1534f07a0be3c1c77b506581ea04f2783c6d71e0d418e1fd84ce901f1e9440750618ada3e2a0d7c19b004e087c0d7505f8db21b5477e505d8cf2414a82dc11305211b0e37186e10e591afe35f85490d853abe7568eaf0c923aaa82cc1a520af16740f8505589ce13a419650538b2a1c3435e50518d7a1aec1528464a09f0fcc341504d834e082c00d5039808e40e2825c0150aa541262c5833b861a0cea797c6d50db23cba823c30d00a60cf2822c27505bd410e01d8118a08306942cc8552a07f190c3a7502986b240a281ec0710eff1dfc41687508f3b209c3ce47cf8fe61f3a81ac82b0f3140a6814903500e140ee80f87c8a0730c3419d903780e21ea481ac82b0e9d20f641e883f0fa940ce1b28357161140c620288350fb320a43ec48218db62082817c37b205b00c4195502b8aa61b9433f84cea05306743c281d4a04f0de42dc48318b1a16ea3a1c8310e8640963fb8520a047135c3754337861a0cda810c77d203f20ac3d4501d833606ba376c6db0dd9406e12f863ea03316342dc467b8dca19ea80bc75d0f0119ee33d84cea02b156c01481b0a0271a5c37e501181ea0462807c38509aa0e6a806c51906121c72805c6e30a2a1adc38d500982be0be40658184a00f1a4c3468552a00b1b743548704a0070b942f486f08747172c090439d873a12ac1d1500188863ffe3a287748dff13d437f4ffd87aa186c78a41218dc21bf437f86790ad6154a08dc11b001a04827fdc03b064d1ce600387390e6d3fe62e8838e9fe701947f94ff78a461c247facf490fe91d8e41487629fe711842cd83509fe30c1c38f4fef8ace0c927f6c56903ea16f27f5c55b035d3fa618187188847105421184ce9fcf09f416f4fe589de0ec27f1c27505513f8601d811c9e133f8477b86d11e113f8636c86cf1dfd3f7e00b813c9fbb0bb417881ca9f8305847e04fdb81ea050238fc6e30e3d3f660d1803d00353f5e1f884ce9fab0dbc7e34fd38ada0eac1964fd1841208b240bc82b102d2dce5ba8b73099d3f3e7e588089f9b15d401e83289f9720b43bf4fc98cf21b027e3c59106993f1607b82de9f8703d401c828b023902360b3808c9f83133c164817a9f57005c0a247719f561dc27dfc61904c93ef61e18fbb8e8e1dda7abc56f0c211bae36d86ea8f8b3d5c3e24fb98b9618ea7dbc6e303e216642ce871e9f6b167c1a64fb38b3a07ba7d8c1a503e13ebe07d813a9f5b03d409d47c38f863eae41f87f49f530444085801a9f4f0824132474d89fa13641e1874d0f853e967c785229f47167c1a84fa1834a167c0f84f9f84121804119475d904e1d727cec721153d3e6e41f87c2902b209c40a4f998cf21a6a7cbc4eb05da3e5637086fe9f27167c0f747dd907e1f727c8c7670fed1d1e3a387c48e9b1d343fa85229f1f3d443fb4f8d8fba20fc41747458e8a1f8238cc6e30e313e2e2e5860e9f13165431d4f87841209827c2c58f0b713e0e1048609036e08ba2e1c53f0d7917062e0853f0b853e062a4854d0c753dfe29f85410c753df63a488389ef7023c2ec8f6e9ef3165435e48238e8e208a7b0c2e31ec13dde7a4882e9eeb1b74284861b0e093dce15882d304d13dc60d381a905bd3dbe10482329edb0e2c2674f6b8dc20bc430587009eb31b6c7ac476790661d9a7b4c1b305d208b27b3c47307d610227b2c3eb08853d8e080868508513d8627285e30de13d7e13a8f5d84120ba416f4f5b82ba13940b74f5989ca1bba400c57106551e5e3be864390561e12320c6410a8e190a3a5c74b0f2d1cd639a88010a793d5e41288448f2720943c94791907e1e427aac0f500353d4e1f884289043197c37888211ea320cc4184f4d8dba3d327a7c83f0ee13d36285815f0c360bf438481851e97211c3bcc7ff0ef13d2641f883c9e8f023c119476d85d208ba3a4c7490ed9149e1ea84fd0a45149629384a70a493d162eb82d9099d) (ReplayFast.packedGroup 6 0x1bf237dc6e10df51be637086f8831b058c0c647018dc21c027acc2e71eb13ece0318fb29cbf166c72f500b8606402a806c6e320193e860338fa09ed713d47b55129809a014c6bd512785a60b34154512587e2118a11bc0d7003508c611882c5046d448e1b8834ca23701fc068511586ea444602d8e658b2e0d3272ec37508a20aba3d4c5cb0c1907be0f787a90db21b547328e5ca1df15b48774f5f85fe3d7a87bc0f521ed39968498e648f1b1e943c650f7854a050286ac5310ce5434e07a9011003602cc27b90a787160ec271dc5951c75428e018837b21153ece0d282a51f65428685085a882ef05dc05f50758b3641d284fc7f70faf20cc3eb4ce9861a33a2837c67b099e03f41fe4e45884a41ba3d4c7a91c89415e0ce824503a507560ce81d49ccf06742bf81d49c771c3435d4e0380c6069415290569b8b15ac86a4d818076006a674c43106791ea667481590f5125de0ce909e8f531ea472e8ce91cce1ea48698ce9029a054c7018dc500ca03d48328141060206241a88d810b36167c2cb82a91c76099c13a823d12ed1f8621f84b10fc220a43f5509186da0d32734c57f2179399e22990a69c9b01841a847a98f523972314c6290fad1ea63d48e3b19d2393402381ef06be15f4186814d1c0639a422a842b1cce43dc19e4e69a14633a23d4ce4d19d2011c0f7835f0afa0c34888842b067a1ea4415814d02a61d3c7018dc51cd2125c85a909100e14446674814d1c06018c0a98dc5083e00ec80890650322127a882c5cb0e1a18ea87fc5cd099d434e0f785a3040542de189849e8eab1fcc3aa8070a0fb019c7d14e69883e39a2407c757101e16a222ec80f0ead115e22e84568f3f1d5413787f30f3d3fde032907c8827104c2674e5f80ca11841a741f189de10a20f7c1ef1cbe16440f883531fee42a602d834c9fef33a40f790a903de07c41a98fc71cbd1cde27f8ff683df42dc67481ef0e6e39720f7c1ef00ae0544701473783de42dc67480571c06397c3c28736902720b440950b783e239341ae90b71cb943160fb807ca18300c403e4819904e206284dd03504dd398e072823904dd398600b80e483df39340f78e5f03e239742b3835306ba33a4018832b222a109c36b8e649a83067487f41ef83de393240fc02d00f91e66315878d0f4a207a3c2c567213507be72f856703dd1d860c4813c83df07bc85b8ce91c7639142c58053033a07c41a98e5f2182360411e81d30f0a1e2441588270f321d8473085b90b1a398c1df80d100fe3502730c6471cbe434c1378e61043a3502860d0b701d633a285bc1f106a639a420f81531b8907be85b81ef1cb942de0f88e5f06ba43ec67441ef9cbe43040f78e67216e15943658e64a183380c72f81f106a6053467481f7223601f285bce5f0b2607c41a985bf03ee33a40a98dc52137107c85b4e699cd214c425247a1907e1e8415f41ef9cbe164c0d281f106a6115415281ef03ee33a40a984a1083e37120f8ce5f03e2426c0308d8100b633a40328e0300ce38ec01f90c11c8a0dcc2c890c50eaa1fcc3c590bd0b1241d473350e18b22438284dc1f12136397a6a0c0ed1a8142f60ce90bca20319e435d509ba136015c701910100b2015c1bf80732209431e2189110a13733a4726909b007e429c03190c71c7544862b185cb0cc6184288fc583077e0cea88ec54d0c7d4446186858b2221445688a8e5ca23700b439bc1491b8907c60f88ce91cbe1cdc88cc59106ee0d327c9c1a51f25445e84080d0a1f3014c87c511582ae3712880c1511cb91cde0f88ce91cbe3934880911506fe39740a88e0301da35040758e451b021cdc0d2859303de0a943688e66a22b01f4016802b1b8a35040a48e0301d639146c090fb0e6f1cdc71d510183ee38ec8808e44a227162c029830d08fe444685d90a5067944068888e0301da44046a051118b16014c18690bb0f1a03b407587a51a8236043d8807f210a04a419e510f86764436068907f0f59442e2a0863ea213163c2dd5107898a12fc2315101a2021cde2c58053033a0c3411e807f03a642143c3878d02fa20b43d287370f620cf42159065027a37140788025000d441671d80eb1c8a360411e898f12fa417c17f910385a6097a880c0eb1b0143fe0e98271206b40d43c250fd858a097a87dc59303ee0df487150ef806e43ba87cd0b321ef4294864507d8b220dcc83e50f58a96006a879c30d211e42ec852d0a50f5d43c62b1803706de43be1d78328a1db0eb41d384cea1c3159c870445788ae133a875c04721650a8637a872a85370a6c15082dea1d3062483250e7834a07ba872c59106de438e2b385be903b1ebc31587f3103943060a78e5c83e3397c86081f0a1c30dbc2dc50df8b9618fa86ec66321b7163431f50d9808e430a85fc6631f7107c672f81f1217e393286bc6630c7d42fe02381591cba42fc03887550fe61e2c86b90bb1c75435e0ac8e5d0b26158c8699026a1ab19e437a869aa1a719a473441f19cbe43040f850d188be133a867c70d0c8143363b38772a197084416f50c1a182426a864c19d0b120752860c59106e60d320f8ce611cbe39340f8909aa16f00ec86041f1808e42fc03887570f4a1ec418681f11cce161c19e842b2147054c6e2841f214507c602390bf00e21d5c3d2881f216e38ec0f890a68c5320cc3fb851e83e3164c0d282a508aa)) (q (ReplayFast.packedGroup 6 0x429419e4e39883e0caa11dc241019a07bc88981fd047603b44d483b91ca238e47218d3f0afe01fc4d5883f825220fa568c3e10b520e4489b443b80fe401211dce01077208ea157c9ab02522472120c0cd048235d40f7843b055e1e14567c1491ad50abe5688d85055e424c6c686c71b1509065678059048236fe0fb90c084832b3c02c9003087603340f78e6904820d5c6df849d0a6239fa6dfc41f201d2b3e21d8acf019a42c470490510f0a05246df50518876444c1208e4b83de0ee4725473b8e76034273dc0311caf159c1944e4ba162033470480491cb6162c85d878b0f5e0cfc7258129019d0afe15f80d4959f444c21d80cd03de39ec8498e571cd243cc02480ed20a22b3c03f900507721b5472850f38afe162c7284e7b9c720d5c71f4e579cf60d5c72b500f8292403a828cd4506ae34fa802c23d204d10ee0f7900520a210ec6c190f706aa35fa802c03100b2400c03e81f7200941460f780cd21e644cc828804922720d541dc8e3d0b1642ec067878b22771ebc094833ea273054472750f38062016c7f590f300f944de2aa83289c0b381436c8e06847737f40258e01047637fa89ac6670b7144ce72383551c8544c62c791008e7741fc39d512981e6009403f8738a237109c400511380b60d2a87bc05b1fd5420628c818ca0a338141aa8e009ee70e2c0464e83977e2f042674e699c0e0d5c7004e5985fe3dca6e4c2d30561370e39f878a819b00c40664dc19b0642c46c74d478c8642ea5e5c57d06752f1e0258e6895a715fc0e94ad19b0a0d5c6bf4acf9c860d5c7244a4f8afa196c19d88bba0760f9221dcd8306c23612067c04b047a074c84080d4819b07bc067843b0199214e8248741a14a42ea21dd0b100ae0d2c120843b0772363a21dd08b2262015c1a581f7048244a48588d8f216203b40fb8e41047a42ec3c4907f2236351a120c4a30a62396a066c1ef019e015c1a5807d01da07dc21d80cd225209041dc90851afa360c6bd858d0b161d040ab8dc120ca064c85d878b0f5e0cf423c8d8f0cce2b4a3a0c6470cb2361c2b185b884832b3c120847902ae2b446e0819320c903361a580cc887707bc06683552252360c7238d431c7a0ee411e807f0b16409a066cd7f1c72390c69f804b047a01fc21d906502fa033415fd081039d033e02b807d00ae22ec42988bb0e82015c1a582bf1176293c07680cf077236143678d8c819f033c29684a2949f293c3a0d0710e8204fa527ce510d9e396245dc2bf00ae0d2c0fe88bb149e209453d83b921ee360a53dce510db2393a527c43b0772360c0ab8d6a917729ec15291128877393c0ab8dc2857f015c1a588bb057e10ec1ab83b91b0922ee8028853a0ca1d060c984a2857f015c1a581fd200a1d048498293057e0d5c73d86cb1cf91d0602b834b0877401472890930daa395a15fc2a5149d09068948d831c8e38f411dc58b047a05ae8289048819f033c36784a30a623a0a067c30d024639246c28bc7179639f46a28dc9009a161c03f802506761eb43d8907f01a2033c11d824102fa04f40788741034222ec21d81830ee60afc170816b02f6214a898d0b11c95445e2b68328a22743dc73586cf1ce543de36886d91cf943ce0fe9003200939568428d7f0776395204fc09f003537068948dc11ad636fc863d12d0b1608f482850999f021aea847cf811c7542161dc83b71b1140168028e4f06ae39aa828c7b10f1a074a814c59903d9409e88b81d2a027146c251500f9b920d5c6e147998b8e1e62802c36106aa3942801c59f069d3fae2c8834e9f6f16248144f618b2a42627a2c59d20a120fe025908490670de4860482d8926444a415c053218d20a60d28fb6904f1b9c7a2482580c643da40dc0411cd1204602290bc900b014c8794803861a423a3ffc19b1fd51ff636d90028fe71b8480947f18a0a40123f7c3cd201d1fb62b3902682df05740b7418582be0612379c6db0de506b60cd81ac8363066c0d8417182ba05c20b9c15d02e505b60ae816c830f057c0c3418382be060a0c0c15f0301073e0ce81ce867b0c3419e41d3833a074a0e8c19d03a11c2e36e870a8e0f1b7438347058dba1c123d3c6db1ec11bbe36d86ee86730c3419c433f861a0cfa378c6db0de11c2636e87088ef71e9c3bd476f8f4e1dba3d1c7ff0f451efe3ff87fc8f4b1ffc3df47418f4a1d023abc7a50ead1cfe3f9873e8f5f1fcc3d7475f8fe61d7a3dec8250f791ee641287b88f6f20a43db473d90661cf215fc833057d1eee41987ba8b9320fc2e447d3907e1f4a1f7c81b07dd1f3641387cc8eb720b43ad473390561cca2e4c8110b9114f6402853c8fd7200c29e44b18fe212c23f4c7eb09611f9e3f684b08fa71f9c25847a38fde12c239ec7e909610fbe3e983ee857f1e8c15f40078e7a001a39dc73b000d1cce39980068e7f1cfc00347418e82001a84ec6f50ad64272897c54d0c1d44b62c5805307720cea895c5970691447e026911ea177014c85d50eb86ba43aa833c1a520cd41ce0d19072a09f1b9482741af8abe06ba824c05320911bfe37086fea013142c8044fdd83463f727f6c5931fd903fe0b280fe8d071b943414215834e085238bc6e30e2d1c6e371871a8e3b1b8c38e41ed834a07b20f5c1a503d505ee0b0817a8397068c0e541c9834607220e3c1a3038d07a60d281e88baf1b9c2eb46fd8dc2) (q (ReplayFast.packedGroup 6 0xdb419550ada15a38bc1bf8d29228600fc02280471d363bb48ac915ba29e3c9a8acc45306da400a8a7c37f02b234a28a1d0a306fe34a429b914ea15b450c740837f1a52010c85185371ad23cfc8a08f370af23c3c87991531dda15542ac8f43007a1b64793836d2159455e01e832aa2ab007c0385153803e15e4327880f901e01c28a1d1411e6e156c1bf8d290086428c29b8d69003e01c43a88fcb218e3b1a851d1411e6e0dfc8488d28889b113422484ce8a6f450479b837f1a5214dc848c3651e1d35fe3288ec690170dfc0388d288a6f202c1bf8d2901d236c4020807101d236c479f91411e6e15e43a7908d102e203476386510b5214dc8a18d7e95a34244793480b9e7e3c3c40583bb01d236c2405d1411e6e00741bf8d2900463a040108df922a63d0c2ac8ad11dda3cfc2bc864f0b52202c3e683e107223f341b690a2a2a715d48a5c42705160cb405a81ca95a33cfc8a08f370af20dfc694832f008e452c19d90390f5a007401180210f9a3a046fc85751e1e193c85083e115a215641c883811e8610841965151883e3fea850c5790c9e0edc850514f80e2007c6b4514d807a38f288dc03b2235452e1db8f0ea2930e7c3de87e69c7b07d471e49778b0a25da8a3c785214545162b285b884e3194c138514387763c3a8a0c37f1a5205640a98f270f0a37e289fc0651f8d44562c2801f222944f62b081b0a273160c879c01f21e544de1c485d6a26b09d4155513382a637e288ac245222301c481f81d2a21b160c879c3b72071428e0ac8f269ce3018c71e4e6f86fe05346944d8986b23c3a6c1c65b06ae16a23acc7330eb202721bfc37f221a36243c290a31c5e05246fc437fa21a07dc74d8e711e1e3624886837f21e63b1c6c1804b200a01fc73750a1a1420cea886d10d1e6d10ee025843aa21b362436a90931e8543ce6c490f31e6e15e42be8f3f222a3bb2879cd8906fe43ec74d858b0b0a3bb48888f3ea18f009c10c901ca167013c0ea50b18fb21fa2852c5730391426613a82ff0555423e29f834ca0a300bc03e501385d23dba7d1cec7093a3c3a73ec05900f939ce2b481c69ce303ac6d84e499f9620242d44d8981d63c3c7388e2f1b623c9c24880571b12012c0268e9b1dda167c8914d8980ae39cc72483b9077636247764e499ce6015c7938ec71cfa3cdc7e38eed06aa127472489a89cfb1b647934e7981da0ec26c1c3b91b0539ce763835306e20df47768f37149f0ee45274e7182a23c9a737c0ed1ad1399e21883550679392e2c691349c9307dc74d4e418cb63c3a71ec5930ad2381e87381ed03923d7c0e34dff8aea07226dfc2cd046536362ba81c69b13399479f4d839dda016c7e34993855a264a6bac70d211d05ae2c58053047e0edc0b54d458c0619b2568c57d06ae0cec3d6901f0f9a201c5684ce984b616647d8423781ea08dc8324acf84b640a22e2c3010555106e1fd868101fd104e20d84128483014467440cd8b8a09046ba80cd02a2360a066c37b019909062e28241019a2b3c7d98d8d06f61b446c145c58b8a0df406645c5819a0dec2e246cd8a421cf43fb45c58d9a01340f783b90482016406683530b8a39ac724807b01da351403f8d871cf216640f690e70472034483f87ad067242cc2188e7d054a381a6c3c04d223e090c88645c58d9a033412086d90b8936162ce81ec8d9b0334366846f1c8129ee13e904e8d9b1b3453d40d58422154a069c0d50006034a40ccdff0675171602681ef077206941a98e6b1c8e1b3c36a857d0cb639cc7388e750676167484a8dc10f5a171473788191aff090c3154d7d884e0cb26bdc5470c191b3612080591f45020e2e980830429090671e80cd04820dec6c142419c7a35ec0f780cd159e0dc46bf8d7d04820df46c2424186a6361c366824121091b362c59049203e201c6df42418d9a1b4c1208d8c9b0f196c32c86531b0a361c7288d889c7f165484c4e3d819a392c71f837b1c7938fe0668e4b08de0df471f4e4b819a0df406683531c9607bc89687b10f1a162c02690bd019a0d4c72581ef225a1ec43c68e49009a399a725c0cd06e20df47258e40a01f146c0cb4e518b1a158c33185ba9c7f38fc36c8e3c9c971b647284e4186f60dc47274e0586060b7a700cf810d89363e27586f89b17015c8324d6b8b2e0d4269cc7d30ec92b3e03d80cc893b012c86342419b1637046c7423b8b964252066c1ef019a090411d80591a7235d424e807d005a2b3a24ec059200635fc02881f71b0a35f42be865b1b7e201c405901f0f9a0cf42188d83006205246b5841f093a0c9c28d839107cd36fe2d485590db2362c8498d829a7308ec02c8dbf0476016469c90c09bff40ec1f04d3983de0334120823b1a7201dc6ff84a303262a3409489429bff05440a48e6b1b8e1b5488d8e709bfb043407f4dc18cf238ea69cce0700b2400c700857d009a0ee419d87ad0f9a38146ff865b20260f9211dc241019a08ec69c90f71afe35ec2c58d75009e42ec3c587af067a10c46e04d39819a34e46fe81511c8238f269cc1ef019a090411d900f21ee34e489687b10f1a162c02681d3047a05447258e469a7344b43d6907f009a0ee46ff823d01a201fc0768d38a01f0334807823a9c8342c4720500fa1ee380472d90b1227108ee12080cd047635d48898d7f03fa26ac15784310326128c6c14e6983aa) (ReplayFast.packedGroup 6 0x489626684c3097613245ad823f16e5488e0b3816301c921760728b5e8bbf0b1c16c823302ca059c0b185df18222ce490e8bbd043e006c0d2854b10ba2f6c4319223035e30043be858b00a6190c0e9823901ca21fc0658b5ea43b05940b38fd890fb05940b3887c8bbf48940b281670bbe086c10e92199fb22cca906c16702c6039411c911090fb068c00d484b82ca059c43e801a8bbf489416382d90466487426681650976059c7ec801b0a9621fc91383b110fa218c911807b10c60d4c0b0884b0a9e152c2a8816502ce483444185df079e2d0458581ef184a025c90c522782ce059400d8545099a12ec9135225858e0b64119921d099a059425d81671692006c0d18545179e0864431887f244a489e1d88328a44b0b1c16c8233099a12ec91283b110f948962a7854b0aa205940b3807b241a220c1e78c5ca4470d34910c37106de07fa90fc5a3040148760b28167034a006a90dc15916854866023880aa42f05940b3886f0035485610d8b32a42704a40c047f389e20bb43f952118b3e019c787520f813205c2906c5b703fe068c00d81bd0aa5482e319834ca41317bc2fd8552a40f076c2d052058dce17442675203834e069412f5201825e04d400d51ff89fe1b740ae84d90e7947f6234846d07e212928fdc20f04c947e626a839ea3ef17e42f68552a3eb1a3c34a8552a3e713ec27f8ac0a3e3152429f86a0a3df1d1c3f151ed9f22148a8f5c7710a4947a688d817a817302e40bd51e7898a12fc23351e5830a478e3b88520a3c313fc2808952a3bf075c13151dd8b9a0e3a8edc2f30df946ee27c91baa2db0b1416081d9230d12be257840684cf145438d426384ce0b3413147fd89aa45b43fe51d987d61f4a8ebc1d70559475639291d38c6a47328e8c2ff03ae473e8938260a39b0c1c38e51cb87f203fa801ce5f20060aa28e4c61d0e970bf42868708878b15bc0e3424b8196092c3a583c4a2eb04048ba51c789c21bc27dfc0c11f7d1e5612587790f2947160eb8260a3870b1416082c303ae098438682a8a383134c241851ca37f15cc2b78700a37b120c2044221840e09ac11046f38bd2138437951bb85e63e528dcc4e10ff946de0808406873f0e141cf51b587d611cc22151b38246110a8d8c1e320bd46be35786b5235b17f42f88552a2ff14148bf51818a1246028d5c83b1e7d20f61f584730d52102441e8706a3070bc48c151a1815a46828d4c209060e09928d3c50b05fa46028d2c5930b71468e30e8708a343028400d519f836607ea8cec2750521466e25f83b0a333082407251978ada0caa3d1c7a3107146560ee82a6a32713141d847a58f4a0e628c8c3850731460e2759182a31f15c4194518d8c6a0c1c130805f04c9462e7a48708a313078c8c3c0dd04bd46163b787daa3071c9c8b751818c361c228bfc6a90e0d45f628580cb030d45ee2b781c8a2f306cc147517787e211928bac685052145ce1c283c4a2e3017c00d516f8c023e528b6c8390f7e14728b5c60322cb02d4119515b9f760f12700c5951c01453e17e870722973d2c0c247c58f8a0f028a3c5d9046544ce3138708a1ef1c243e283c4a1d30a54848c2d3045d3d5604781729e87137434586ee9e7f1a2c7ac4f378fb21012208c411099d3bb619884469d37037c132474b8e961f1a740c7bd0ed539be2cd90a88f4b1e9441c4e61871e133a6fcc22d041a18326b4c03b222d34a609186a505552b560eb825e9227285456a8099122514de032834a86ef0ddc87b437f86fe34a4899853706fe451c6944ad180ba3d5240cc58b03a5202e81e90c68a6f0dfc694880b008e14da405c80b0a6f14dc776480b86fe34a4405801d004237e400f8d6915a23a042ba8f370daa3d0a405c37f1a523cdc1af857d10161d3c321901f10320cf2674c05f19d138be0c4805d1cc205123b0c05d0ec1047e177811e903310ac40c837f1a523a6c7378e2f02a643a46fc4e9b9032017c85d8e9a9b13008c81e916095a30dfc0d582031b1114de40c806115a214da734c5110e3536c60308e649b1314dc1bf8d291b6239a41a98e651b123bb2734cdb10a6e39a47768ad18b2e0d44568915a9cd30dfc69491330a6e36c440c8acf1d363cfc07a858b06fe34a402288190ec210ac7344f278eaa1e2a6d8c81900ba3cfa567c05f159d20668b2837f1a5236c4020914f1e4e1e1479b88191d02008c7d1909100e13e8e2ad802322b9206640c8e9b22ca00ec8a78f27083e36c42ba8e3906563bb41a98fa29e87452c7a1511d8a9244728b4c3b92071459e6a3874ea2cb0dfc8998d28a2af00d40e351418aea455a40cc81922823cda787c575007a381a763c0390ae60a2c0e44ad188a63cfa40cc5370b32206477680670db22b42720c037064d38e61b68e3890333b1c6d8914f1e4e39041bf8d290082203c740857d06be45941c88f0f077220628b2c37f1a52457c20f8f0f1bf20ee40109038a2c7117c1a851618ab6431a8afc575007a0cb27fcc0851ff145763a891439f9606c2879c79d04dd203e2be835f0046156c40750a38ba6085279fce6f1c5d35fe2a685410d4114de79f91411e6e14dc6b490a31afe3a047638e498ab615e43288e49218d42b600f804100e135fe79f91411e6e35fc8a78f27215a423440690a30a6e35a479f91411e6e15e41bf8d290b5215542ac8f0f007a3d0c879841d1dda)))) (q (q (ReplayFast.packedGroup 6 0x3e8c0b281670346006c01c8b2d028e40564048b309f4705940b38fd916662cf4407c047101d2f5603f83bf1b0d2dfe215813c940f19942ca910493b7013488749d388a20d42441caf10332000c16c8165058e059c7ec822d15f208647248b1b0b96220c3328b26910715b40b281670c222c2c32d8a07110621ae18b801a90bb2d445ea8d891c9201140208cab17f22e445bb484d909a16642ca8bf8909b32ac2ce8bf28bbf011c19e45458b9641020ccc199181a1b640cc8c0d0a8a177c0188b0106ca3012404c16502c6114c09e45df8a8a00c40cc8c0d0a8a00746048b010bbe20240384849837e08b2404c7511f9600f401d8bbd202a2dfa2efc16502c6011c022804318022f6c5ce8453028a0a943678c1c8a8b30240cc8c0d167205940b38c050036068c0d28bbd17b6009c2ad857f0bbe15142d49143101115162a2835306ca0d5c1958b011802107472e8c190d8e30722efc199181a059c0b2801b0b4e30340d18bbd034a2f6c59c80270bbe2c040228fa300e1177e0d181a506f607f4435419982ca059c42e801b0bbe302416382d9034608b442e80030ac62ce460281a3177a009c163816105aa1e141bc8b7f0656107460c82950ac2213443880911092058442681a517b6068c5de819913a606c4580878301d62d7c081804b0e7d177e59c81a3177a009c0d2885d1f62000c4ed85df06a648841be8c011602011c87a874f00e1177e2b185de93b7276c58091e5223230028f2d1e506aa30128f2c9db16020df443550f5834a351c5ed49db9672068c5de8027034a2f6c42e8fb1000601ac02289db06a603bc1b7892518013ec60b2816721e9239e13080e490bb000c2b180310076239c1bc885d0bbf177c2dc4a098cc616e24e9c04513a630042c5835920720ee49068b5e90bb2dfc58082d9059e059c0b185770b1a164c2c88c1517b609846008045028e2e74504842b21761e2c3d7833f077e2172504c16502c604f24edc5630b7a177e3348c208af3164c2df40038bbe15e46088b3911ce00f45de821f00622c0400e81af0f021e0c3ae908d13b63034602839706ca0274001807093b700f401d8379167230445de821f058e0b6411984cd09760b541d88c051fde0e5c20e829513b5274e7fb81471739239e0188b0100762dfc0aa8c088af3177c2bc803100762c5c0a98b8e8fdb05843f68a088af3177c01885788fdb041c473457993a6177c2bc87ed1f6248b27e7c07f01393ec6587821d058e0b6411984cd09760ec4585839701de3ec40b088e700762bd418d810714113ec65008db106aa2c124e9c2c705b208cc2ef85790fda48b410e84cd097600c41d88b0b0cb20e5c50680ef1f62274c5008db1160a0d5c5898a0f8cce2c9a4e9c55f06f20db45898b050afa360c7e781ae8fdb05940b38fd90fda2d0432c806b0bbe007490a8b330abe274c90a901d1665282e023816702c6039412d8b35124b162c90647ed8fda087403585df124a0e5c62c803d0cae07bc8b089d38f021e741378239244603ba492c925099a12ec1d887ed00d615e42ef801d058e0b64119816702c603bc4e98c59184a36c41a980e504b62f8c022857f2419274e10e89d313bf0d4c1b28db11861274e01d803d02c2239c0b3816314020c6c504897501ca096c910896e92eb041c5c04925899a12ec1d887ed043a01ac2bc85df058e0b64119816102c60cbc4ba88e7124a03bc06089df0cb20d645068a010ce60c6c1c08531141211bc50584df0a02479417c82fd13a618d450749df808e05940b38c590cae203c7ec81ee92eb011c1cb8c59007a195c40781ee8fdb08742bc85df003a0b1c16c8233099a058425d82d512ea06ac0cd855f218e1df491583b10fda0c34023880b06b200ec14a8b8511c2276c04981030e651fb6915858d00d600744ef835301de36c43f686671899277e2af90c70f0642343c0875d043a202c8568003013a0e5c5b38c2506de36c23f6c2c7043a0b6411987ed188206ac16384bb05aa1324615803b052a2e04214840313bd48ae2af90c70f021d7410e801d24560274001880b06a6159403580ef1b62392c6358359189948be9178c2506c630aa917c35906ba314a915c55f003a0e5c01d922b06a60dbc4058047184948ae1cb83911fde10745c2815518a525d60b28167245625d47ec806b03f525d610e8579058e0b64119921d17ae199c4ba865903dd48ae2bc88731723059c0b1825b01c921ce03580ee8af315e411c85df10e62e44915922d80622bc2915c64d043a09bc3cd8fcb035e3ec601e803115f12e460188b1a90e715e411c85df003a487490a86230abe40743c0879d04de193432c8c628e6b054c5c04579a43a48ac2bc8af90c46177a33ac50123c9188e0a9803b16f915e62bc85df243a2e4490a864d035e09ce3c0879d04e515e691582c705b208cc2ef921d1722485425d84c3099a1324413801d16662bc42af901d0efa190c2bc8b35008a25da2bcc5c70c9a2ccc2af801d203a3f2c404877d0af22d142c98fb11666066c00782c705aa00ec2b3828d0aa619d443989cf0e6a16043118b510d5e279a2bcc5790b520d7c1b38b3d168600ec8ac8b2d028e2cc2915c0310bbd48a6121826e972300c401d8b1b02a62e42913c59303d940d611f8585008a09bc81a81d2a42b489c90a8b48a44f086410e8bcea44b4894121823d17e5) (ReplayFast.packedGroup 6 0x202486b922510de222c10c908490130b1c16a835306ae0d548cb8bc918de107420f8219052a21c23f6c0eb00851e7e021816502ce1e7c0d1802f00351e7e5f18b410086066416c82c7059e08b40f7821901d6097c5b3823d12ce01dc90b475b82ca059c431801a863703ac12f404385b20b3c0b381630086220418d8b0b02ca059c0d28d811b111cd65c281471745010e39a80030b9606640218b331716198c2c6863f06362c2c612804710120b64167875b04be24945f1475b8006172c0cc804316662e2c331858d0c7e096c0774735966606640218b8b00060d4c42544038b1640e218dc31b080620243ad83cf079606641c8804316662e2c00184cd05b2059416384c3097613240b38fd9045a44843f6879f1d0630ec10c873510d51e7e26684c3097613240b38163008e0edc1dc8bd116e60864072807104721e7a3f6c7ed167920260b281671fb220223adc40316661d6c59e83592072160c5a58a0b01dd1d6e201801f03320c6c1c8804316662e2c00182d902ca0b1c0b081671fb208b4890875b1226194c1ec8bd11876011c81c853510151d6e1c8912102ce05947ec8563099a130c25d84c910fe3a0c61d821910d625c43ad879b0b6e48bc7e58325218e10744ba487f8cd2059c0b28fd906b21d6c10c8bd68eb7280c2db897088070c6c1c8819900862ccc5c5800305b20594163816715e22c147ec822d15f2448410c8b1b0ca60edc7d18a14863705940b3831b08063f6457c409d8eb60272201c2c705b206ac116831b15e2066410c800300862ccc5c5856302ca05842018af510fe198c2c6912117aa00ec43e8313023121fe582816502ce2c6c1db887f1b01100e16382d9035608b4578819904322ccc0218b8b000604042018b1b0ca64052440c8e701dd100e16382d9035608b457881990432000c0218b331716158c0b281670b96198c2c691210c1e2f5443e831306f20c5c587801b1102100c59386f5163d21f60fd85bc9097158c43e431b800606640218b331716158c2668165098612ec264816706360d4c1ac8b3d1fb23a0c10c884b10d630ec43ec663203121ae0b381630ca648a413790b916c5212e00f873592da1e6a18dc19900862ccc5c5831b0e6a2cf23f6c3b716951cd60b281672432011c001856303320b6416381ab004608b4038874f0ea6407c3e68b991696198c8908bd5166a44b42c5920d16550c6e39a887d058e0b640d5822d10d62ccc472884b140200ec18d87ed19562e02472c2c705b206ac11681990006010c5998b8b0ac605940b388e5003606942a7887b0b6e183c655801f17be313402286f5101625d62b08c4091cb0b1c16c81ab045a2ccc0b0803b062e0c844728a0512ea32ae00f804700e21d444b6cfcb035921ae0b2816710c625bc435896c90fb06640218b331716000c26682d9058e130c25d84c9243a08b47418047003e158c89c807117a21d3c3319121203e2f5443e4ca789860b3c33486630e3a329c8988caa9733194c1db83e090fb011c731473590fa1d3c80f81990432085c00f800300862ccc5c585630e6a2e6489c921d17a2198c8908bd51cc72eec896858b241a2d625eac58d02ca059c0d2801b062e16e25ccc21902ca059c7ec8bbe8e6b2ccc39a487d8332086459991550e6b011c5df887d00721cd25c8cb9f028e2e025c5c16502ce2d145cc8b4516263164618816502ce2e445c5804706b2007c0b38163227201c44058c8f0ea214d43ad8fcf16da4834072825b17d52e2e0238359003e05940b381631fb22f2410c807110161d4c29a879d20720ee41e78e6316d92cce0218bd51faa2c4c0b38165034a006c01d8b8b028e2e9c8ac8b32a02b0b1c16a828d13c63e8e3348b269c9301c481f89769b13054c5c24bd59faa0cbc021819902ca059c5a28b1318b22fac00f804517aa323c7ec8bc901de277c405853524192f56022816502ce194c11f89770f121e741378b9984322e467ec8bc89667055463749d3966a2fcc5ef8bd516b522f67d885b8910707ec2e0485da02e0272404c023003e2cca311c047206e43aa2bdc58d0c7509ce0fa85ba808709cc02183530af62c2c1ab910f160915ee021827306a60d941af910f184909ce0b281671fb2010c0cc857b15e22c6c57c8651043209cc8b0457b82ca059c1b3836506be314c5a08c6303de3094328821922c21e043ce826f047e2f8c0d2915900362e8c01d81471709010e0cc88830db2010c5a18b410cb63e8c87a8b330ab6008c80a908d101a16a42bb857b13a62172021c16502ce3f640cc88830db236245cc862322c239245c887832232423432d804318c5188e0cc88831b122e6440486d902ca059c5e181ef0cb60db445e86230035443e6d880ee9b13007c0b381630afa011c81c8d8903de44e48ae48098332220c36c816702c6191c887801f101248745cc857d008e203c81c81ef076e45761dc8bd116b24834072825b17752e662d184cd098612ec2648e831b123924022804118762f7c5b18203159d202644181990db2443c0b2816710122e447ec8bc2972336247248045008231dc5f38b9116d520260cc86d91106443c3239119243a20240a68b988087007c8568071008a010c4048b9b17222d5288cc21922c236243c0804100861e7413782391012488c5aa510f8c8e2d0c7d190f51666156c011915d202b01c40219014a1eb)) (q (ReplayFast.packedGroup 6 0x3a0a59ac16102ce23945ac4af1803a008c5de88e5875e08ac05f4873875e02fa120c043179e21cc02f824117aa239459a8bdf17e644e45f148e5808621cc02f8241179e2f54472805d16ee15fc021803f00e21d3c3218ad315e208fc6008b3192ea40e2578c04300ba277e0a68bac91cb010c01f8c0d168a2fac647801f1c9109065d980030b96010c439805d00be2f3c4ef8af1048230c45f58ba7100a23ac64a4241979e21cc4ef804300ba00fc0048b510f1642343d78071003e008459e8b31165a23942be824116852d465e7887317662bc400185cb0086017402f88eb16a22f7c83c8b9e96a3010c439805d00be00fc5a849df93be31641af8c249767000c2e5804310e6017402f8bcf007e2ecc60880dd17ad30460218015000615b42a94bb38b2a2d446188b3d17be2e7c612801f06ca3c9c83c4b5196a2007c0a68b9b17463edc5d94b51968a2cc459a8b5106be20125ebc04310e601745eb8b77803e2dda5ebc043007e2f3c439805f000619946268c1117ae430c5f54c118a92000c33286470b96010c01f84c3059e0d7c2be8071211a203432285a90e36156433c8cb496f3130c16782d509921a0c37a871a96ef0534598463d96ee16545bc85cb0e1a199431e4bef83b218fa11dc23b19252f565ea835f17af0d6462c4bd598620d946124bcf808601ac5c74bab8b0a25dc0e9824516bd2e3e03080ee97173e943784b8197c608f45b349d393a62f6a5a4c03516912dc61dd8ae49697166486f4b498ade08ac0e34b3380ea2752073c0e700852cae12283bf14492c5e004802b0085153e0b281670a9e006a4eac0ed008525b62618123099211b416782d904be30145af8c0117b6305460e896d048a10f452248eb8b2a18fa438c35300e11e5e3cb901c80073174438800301da2d22438c87116e22c5c02089d5179e008c47580710ea21d3c7e5901f227a327c5958c37077240e488f83390b0e326c2158ca31b823292595c9d5179e2c5c0118c1110e22dc402088eb00e21d3c321800316920b6401b82cf16462fbc12f81fb178e08f44be836f19152c8e0b28167034a019c00d4a4386de392a507d03d203927560b281671fb227545d58b2b182127564ea8c371486283c5f7812310e22dc45918c109657275461b8a43141e2fbc02e849d16e12c8e16c82cf01820ee411e806904be01d451f49d580ca016c4ea4a4394862c5c475c36506c62c8c6458c7517561e144754a43a43a0d4c0018b49006a016c61b8357191607e473980b51cf5283e90e805900c627565d5814d162d23ae0a38b8e90e3000c0748b488007275458b88eb16e2023c001805d10e127564758b71011e283a475c08f16562c5c47583b9186e016c00148eb96662fbc06084cd0976023c1d882d9058e058416782331822097c11e88eb148602644ea4b3396562c5c047805900052cae060808f10e52c8e1ac836506c630dc6458ff718e92c7e12285850776409a578c0dd0085293e2868184941f01540014a0d80c2488a4efc35913bd282e02f80e4940b30146318a0392ee2f8a500c4e505ce1bc24bacc05076e300248ec9a912fa032c48e497196da0d5c5b1496f924a25b61dd83b91875259e27286f0924b133426184bb09922d9c5b983b716c5244e1dc897e91cf0d5c52748e582ca0584855487b86b244e2438c14d175521960218b0110ca2bcc02f8871058e0b6443d8233007e2c5c578821d11ca283c5788b17043a133425d8b0b076219641cb8a0c91cb2bf45808b1b11171934440487b9602222c43d8b1b0ca62c2a45cd1050241222e438804310ca2bcc02f805d059e0b54153887b15fa2c0416c82cf1636098411f8fa3145121ee438884b06a621ea440c23f213625da43dcb0b10e2010c4328af300ba2bdc02f8afd00c22c14580880502d62c8c58d858f0cc6172c06e863e90e3010c4328af300c22c1402f8afd0b16017457b8af1160200545898871047e2c6c5858357100a2c8c2ca887b0b96425458f85591b0621fe6a3880690f7010c4328af316162c0402f8af1099a0b6416384bb04662c5c1d8821d072e08044b7487195e6017c57e8b0116260184582858b00ba00fc00a81d30f12190c3ce880710d62c5c06e887110f62c2c2c58d8302d6156458d8b1f0b96165484a487b960a0d5c585487195ee2c1426182cf05aa132459182b110df11b421e8a2690d7087432b826e90cb03040774863883e0a440e545bd8ac616f2405c4672225066602590048087010c0cc81a5101520268b087eda1e61e020ccc7ed03311e7e1b88db08eb7133426184bb09922cf410c8e8283331e7c16382d9243a08b4021819900060b3c12f880910c64894432886b004e086443691610f021d742b680310eb601ec19483911f9e2d8c0188fb1224521b65b6823d17d521ae5dd823d16b121962e590dc90c7066440482cf05b2097c3cf82c7243a08b402188630a9621bc10c9123177d218e021880b82ca059c018801a90130b3c16c825f0f3e010c0cc8b3d166a2cac11e816502ce00c47d8801b10160d323cfc79f0086066416c8165059e059c3f6825f10122cd459583b9047a25fc44580770035202616c87ed058e4874116879f0086066400182cf05b2097c404816502ce00c400d886300f621ec43288b890c7218c436886584320ee45ac480b80f62192404c16502ce00c47d8801b0a9e) (q (ReplayFast.packedGroup 6 0x16402a8beb093a2db2014c353047600044328b01160a2c2c0148afd093a03a457945bd97023012014cb13160a15f40d28353000605940b08167161615b401b83af00360cb405f803f00be107c10b822b15e62bd457c83b900522d4211dc37904750dce07488648477000c2b1823b234a000c425837287c303b40fd43738476000c2b1800105b20b3c16a826106e60f843a88055244a01cc2de858f055225e23a8c0010e6b000c877886487c30f84001437385b20b3c1308b0118022f6c4ba8373008600ac45e43739802014c60a816300aa015c5af8bab173a0efc122878b227624b211dc00100060b6416782d50cc608ec2c9858f0b5a09841b9804310ca015402b82b112f248944b68b9c8477000c11d83e1a1de010a11dc00321de000c2b1800110ca01cc2df400180020f84917800300020f841a9823b00d643bc3c2804301de017439a83591721100e1df8c2487c301ac1f08b8f00850f86000835306e743bc001424187762892000c00106e6090411d800307c2100c612875113be2efc01187551876194c0d2800302ca05840b383af003602fc01f805f042e01c45b18753048643ca3aac00304760f843a88593034a158c2e58663075e154c40d860c8ea3000420183e10482000c3a881ab16851d46201800117be01141b983e1000608ec5df802300e21d3c32189771876172c331858d01d20b64167901a88070f8411d90f100050f860358043171e0dcc000804308060f8401f8015000608ec2b1806b167a007c038874f0c8603bc02f8bdf12ee30ec2e586630b1a1d52201cc2500ca05345d143e18722010c0358403171e010c01f800106e608ec0018b3d1096007c038874f0ea6190c3e683e088070e44021803f00020dcc11d800306de2cf400f80710e9e1d4c32187cd07c2198c2c6875100be2f7c62691052192311a1f0c03f1876194c4bb83e117be017c4b740018476100c00f802100022cb43c2921a8003000c11d82410806008c00083730ac61ffc0f783af01d22cd424e83b91b0e2eec5e881a50b26172c33187558c7618343aa85528fff000c120816102ce2392201c9d30806011c1978373048208ec00187ff13be03a4038874f203e21cc492896f223e318a439c04700e2000c0b081671172085c43949df83ea2d223ffc0e912ea0cbc81c892512de1ffc5f149d38806000c11d85630b96198c4e9860d016a183a4e9c23b0b1a000c33185cb0806158c16c82cf103618fc074904104bd206e2c686630b96154440d47558b960b1c25d8b790e1a0482201c043000608ec201875100ba017c2c685cb0cc6011c038874f203e190c31f863b047220645cd880317f21c345fe47518b1a172c33182d9059e406c728858d0cc6172c5f780428807011c038874f0c86010c1b984030ea2018c3aa858313bd1d5626684c30976132481c875516e60ee46314755876e0efc5b34403808e01c43a786430086017c2018755076e280a3aac04700e21d3c021805f0ea925d62c1858b17e51d5632190bb17e51d4619789d3244a2062201c4032072160c5f9462383b2097a1b9c0030476158c1b98c150b1a188c504437380061d441b98c010eaa160c5984751803e2bc459c462384760de4602800306e630043aa823b18121d4459c801f2272188c60a8c1d0cc616348828c208ea3000c120837318021d54023823b0ac601ac0b0816715e20ebc05f821704562ef403886230ea21d3c60e8fcb203e163c80e85350ac240e419e8c1912ea10ac33c8c15194e16ec2e5904103f51d561ac8c0486e70dcc1a98a0d00c22d7c1208b2317b6011411d8003109630548788b3900fe2c7c6024373941a01845af824116462f6c022823b0006281460483731096305488a8bab16721e2c5788754940b28340328a04941b08ec00190f1008528160a78b9c91731d443a78fcb203e0cec29a8583203a2f42426c0e90085206e16384bb0c7622e45bc47ff808a0734038874f0c86407c4bb8a05225a30ea120c009006e010a11dc003048208ec1a990ee847709043ff823b181920460d18035003508ee001816502c2059c2b68037075e43bc19680bf042e08ac5e4802310222fac0d28b23003630c401f805f00c601c45b68ba70ea21d3c7e5901f203a447c4018561191e3254426823a9023008c035804500e21d443a78fcb0c86407429a85611022074c6498b6d0472107450683808fff090401b824100060ebc5a28b2316fa09040b08167017e085c40d87ff0f0642340388045008203a45ad481b8006059c0b080bf04562c8c5de8bbb008a01c43a7864310362d645694b7d968a0904001816102ce007401180210ada0ebc877832d017e0db41158bc316fa109c5cf4b59966a08e45064b45848201ac0018b59168a00740118021075e05840b380bf04562df42b690ef065a107c1c04b9f8da62f4a5a2cb9f006e000c0b08167184a011c03887511f960ebc05f82170ffe2d125cfc037173e1d440388047008203a45b14b9f9f9601ac00184cd02c2130c25d84c902ce15b41d790ef065a02fc1c0841d042e08ac3ff8e8317a6011c2be855900e211746c14b778ab606c25acc00302c2059c600804715e201c43a88fcb16b20ebc01b80be96b3000c10b822b0ffe2ef2578c16102ce2bc25a8c7ff20420cea5a2c3af02c2059c05f822b03dd2d0e2668161098612ec264816711ca) (ReplayFast.packedGroup 6 0xb4c1165019893e3cca5b6c4f316d940562c786bca00b0b9c7ad876f235540061fe84ce9fef0bec8bf4fdb85020b7a7eac8390e92274a7dfc18901193e96713814d1a3d3e8e6c68f6580ae0502797c02b045939c6104825f1f0e030430c8e71149d3c9e02c8d849d0701648734e7b9d723ad43248eb69ce7080c0fe805920b139c67a5874a9ccf04cc8ca4beb860e2faa731c505166939461828f5c96a317f45a84e49826e0aaa5cdc4f3173538e627083970de12f7e7ad8f5902022f7a414c519061220a26c6c27701ea0a326c4c6b70e3d212e300884a9b0f17bc89b4d838d4a18643854b5b85d22d6c1464d81836608c26bec6391fe12fae31c863717d5351e30182309a5315bc14a4cb58d4a46ca602c6f5052120a64148c05173932ae2ff86fe994f18643528b9c994b14248994ca3866211ec7504c9f8e0e326e7a58182992b1c1c6948182992706a45f74c8f8c6a4032645c1e51f0d31d63a58fbf149d31763788f7d0ffd311e259919a98831b9c10682de97c702f45f14c3182ca09dc7ae40e389ca0b9c618816e81c3038c0704c3b8d6e0aaa61bc10f017130c67be8f588f1f1e3c3b541ed80c607b2612c69b05213076084810f003530661698260982b0bac82d4c118b9608ba606c2e905a60a0411648299c0620a402f863c981314fc8854c0599d220a4031818c98030b4c16282d901a92ff616982c5051d0386070801a97f309e43414bf3851e0a4401c81c697df09dc00d4beb85d23d747b882790aa51e5680482f90f292f8e27b817a97bf1a1414a4b8f8d6a2e3a5edc00900620d441c04bd785d6058413a8bd297ab0e241c5821497a70c1c37186b50d5e03567b880d505bd2f4613c82de979f150c29f86c0979309e414a4bc396b60a5240ac8150f012efe16f8f71041a154a5dec06310512eee0e08230976700dc1964bad802e05025d5c67f0aa52e9e04382149747218c475900c973f06fc1184b9d8a320c2438f4b9b822605ea5c8c6390aa52e3e3578552970b083489b4b818c6e44da5bec30105bd2de60d9884b05192dce17481b310960a525b6c2e9022602f40bd4b678bc2471a5afc1bb0405091e30c824696b70b4c11a4b59850208d22e2c2750b892d560d9820296a30ba40e08209045d2d2e31786330aa52d1627b91e896870d948a942bf80960afa39bc6dd0e6d28162798a04855f07cc1574b1f80962c7a257c4ab095d2d0626991bc967b0d5c8504b3983ea39c259ac2fb234521b627d886c9487159c5214b33879a47e2598c50724252cb6286914e96370ba48bc4b1780a2399a36fc04b2179172636f85c887df0c441f74b0585c62822383c50d0e0d1ffe17387fe9033014c40c4b018b2e458a379c2e50de52bf601d8e38900701444014af98d9e3cba2dec56f0b7912762b8849c95ef00f46c64af589f2476a579c37d1cf52bc601e907295a70bf47a78f4915a52b568d38ff50a4d2b4e286870703061a940918466941b13541ed85229413138c9074a05969215bc0e48a03822205ea383c2fd0e0d277e17384e50ece3d440b791751eb1274e26e810705ce05ba4c0c1d720bd25f628883030e3525d6274853292e313fc290496d85d205840588f5f097205ea48ec4fb09b21482489d0010305239616682c1045d22f62838129030522e629088739fea1c1a436c4711ec9219617f8ad490c71464184871a89b70e1426d84b090970b4c16181b3045d20ce1308265010245c240dc2e9036642448bc47ff89ca05c23adc60304651d5601d8e45232d1d4630586fe8e6b0c1c31a87188c7b0c2484045bd806a08ac0e543ab874a0eac26744c38a163ef40c0449d807635f20fbc05903ee20ca1b9c0571fb50abe02c859d1e1d039e004834c807f42bc1a6402980ba0392000c003000200fc4328373005243c4582402986e600fc0008b0b01ce2bcc0148b0f160221940018165098613240b3832f07720d5424e8afd034a00dc877801b00c62bdc2328431136a16dc0ee81d9055e28921b9c03f000200a4432800306e60e048774373800200fc5858b131602196c0738af310ca000c0b0816706e62c8c57e823d178e1e241d7879d017e085c1374373806e2192157c239048608f458d8b4b15f9039e0008373007f00fc02a80e6807f0b3c16c802913aa016412f807300b600fc6158c0916d62f9c11e891318a500fe15789d500b201cc02b805b098613240148465059e0b6412f8353000643bc01f8c250b7a2e8c2188980807f00fc1a9800306aa0d845b18b3d17be30c403f884b163e30ea157c02913aa0b6426182cf0992058c02d807500b2015c039825f08ca25f41578b9d173608f45aa40298c7a00a402d89d48c7b1d441b6802884770ac451240298476000401487348477275458b823b0052000c16382d500b201543ff863d17be30945b18bc7047a196c3c4879d04de15b4849902f21de085c431875a8c7b00a411d87ff059e016416c805504be130c2668057000612ec264875516ce2d6c5aa835702d6201431e8b728eab00a411d87ff059e016416c805504be015c01f81630eaa0c34001835717c62e8c2b6902f21de06745e3841f16821e1c8948b848fff0b3c02c82d900aa097c0b18c01180a2d7c1ab875580e6247211dc23b186200045898c0d05b20b3c62c89d500b201543aa897104be21b41dc807312fd00a659980288eab))))) (q (q (q (ReplayFast.packedGroup 6 0x3652742ce951d723a12970c2e50ddd4b7e1718170a5bb46e447152b785c64ada96dc011001202fa96ccb0513d14abe2b392aea5af1d9c4e952d58ae20cb2969c41d05214b467be91b8a59f018c83252cd8ece1ffc04782e904660b4c4ef4f4793be1ffc1698f46a5974a2c2df52c98b3e154a963c03706512ece1d78bb2a58b3ecc23152c3898a12dc21452c185c605ba95fc2ed0e0121ce4398522a317462c3fa52bd85960b0414752bb84f2413a07cc0f902314ae627c8700a56f0b9c4fe52b5801a09dc086917097370bac5cd4dfd87ea37f2959c3f502894a3613c928c96fb058c5be52b18c0247a26a0c23f1a814abe01b832aa55b13542698a98a557048c234526b85d63074649926aa5530bf433a4d5b843608646ad52a78aca15a41474d418b0a3502952c56706554a8e26b84d3156d242626c84d509a6242284dc2e921354a8617691f50e0122e627f88b8a53f0bac6498291051e068c60e528b83464a2a94ecfcd05254a6e2468a8ca533248c58288cea52f02bc00d529584ea0c0c1534dfd84ee37f2949c13f01fd478e28091e303014a460188328a51f1a64147490b89ae136426a890aa51b1a4482744198d222fca208c419082149962b6866c977f0ba45df491789ae13642698916a4c34994930528b834a07ea944c76716094a1e17c8a2ea50b3b4477b835f1a1d4a0e181871ea1d30ba487452818ada0c925d9c56d176549fe3b88182a4fb14048f18182a4f72e3c38f4e058dc609d4702527988ee120c55852778d16408a93ac05d00be40f2939c4d709aa255a938c4d709aa2a827b8c2eb02c22fbe7b88bef05bd3a56121823d1d293ae61228eb89c8f152429f869a9a9b353410f8e46a4df148c3b88184a4db0be433a4adb89ae13542698adaa4d705ec00d84b501fd49a667e81531b9d499e1488679184b44a46124bad80222eb2932c9a505ca25aa931c1b31b1949864ce8f43134931d67a48f4f04120bfc63a51538612454a110c0990bca088292fc2f9117949762cd8464a49313c480386fc92cf0b9c3b38f510ffe259c04792489eef2cd47bb8b66a4b73ddc37852598caa3aca5d5cbab099d454e0b186e31ee2454a5f1c2ef17c5280e27982ef016e280a92bc0631f5d495628b9096849b0bfc1264e87848a3a1a929c039045940ae2cd902a889f152422750f785fa43dc8bf4c9f85fe075c17e850d1302327c154475185e21d42923c1b5248d494617882dea04f16cc813524f845a172c2b7860ca49b02241c7524b8bea181c5c7412186121b8c0b18f711f2a17d409052498bb208c2923c0bb045949160eb82ff1ce1490e0eb82ff1f0d0fee1fd8682a483345c6f481471c4548fe372827f05bd48f67a78f4918e92b8e282850915c548ee0da80bb046148e62ff86f89b870c346e150dd8b6e19ca6c4c3031b1128262c885528f1f0c0486e422184421e3c5044e5983ae39628aec1d710ca098c169915c9b87014c6e18818a39f0bfc0eb92390ef2211c383874b0d4a18648e7523985fa143452781830182048c851d0a310c930660c0812323ae26043868c18a1470b4c4c0425584aa428a64ac22d0ade325291bc1e304bd48d614c825ea46709ec16f5231806a48be2b481c8992b00bc0e4424d9e9e3d2464a82d318e9092612682b904913dee17384e50ece3d447bd4c7585fa31d27bdc7ff1ef61bc2916c76702dd48ae01e8dfea453159434e5225846608bc01a90a4806700d4019828ca4471c846474b918c6e2e42910c1330c79486e2e585990c7548660048118a42f0bb488a8700a42b40448b8521385da47d41488039051d483e01681faa41b05d489951f98a1a0bf40c151e985da1a5c2788700949f0bf452751e58ede1f922ddc5490b75476e1a08380814f083c0538f72a39b0ee475351c78c32030413151bd8a9a151c36051b38ad6183a0e2c1c5052546ae8e687190a2a167436051a380c6098a8aec70d22b946560d381a504c145e60f191b100ba098a8bac2eb1736044c899514b8e960bf4286914aa2e30a3489481c6a2c715bc30750cb8dce432a8aec25305514566099812d0035455e031825e97a31b945e8515584ca097c2cc90e69faf13bc7eb50a3810e428a575c48b15d5454e27a86ff0be6048261bc4f705d630da2e1c6790b861a6a61dc309026e30ea8a7c3f9099d44ee34b8c14848f073412351399eee3fda899d12922ae0a32896cbd50761325628682fd1e9e3d2464a5129851a15cc14851218d4a11b2837c18b20dd446603281409ccf0c047334b7d84ea2df285ec207217940fe2838475207d4456147856f17e5443e1728f428e17211c385510b97aa0b7a882c4f50bfe1c0287bc8470ef222f287ac137207943ce28b818c9c9309d472450f189be041c245840ca1d7041c80250dd8a2e04dc0c650d78b361af2861c6b7226942f630f8794a1731d244234d878c5a361a810c58d2041244e2838912a143137c85050ab8a1243da850c10702dd426e1698283045d0486431900d0b2a0482848c1071ecd4236196915f006e08b2797c2e9037e3cba842c2e90d2a181c37d50818a1a0bf413a82a9207a327e3528123193d41ce26e86ea9eb70b9c7ad505b8d0a0a3a81fc3eb1225326e17e850d19361d2a738c2fd1ce140f613a82a697bf0b9c5ef4c5d85ce139462e503780ae04ea813c5ad0aa540862c7871ea037) (ReplayFast.packedGroup 6 0xb7426084b9034640ac2cb86cf195a19241bf4ba580ca114c1b6834a972b073c90f4b93a5a645025abc41d0d35289e20f8b8c94470b6c16882610dc6300c5f08c3f047e201e51386a9145509c637086e30a621ca2120c6e50dc640520e7c1f3039e0d4c1208271100e39bc51182d705a20a9c26086e3098e294623286be94470d4c8a0841f21261b545c981491761202e210869a900f09c412081cf06a6202c4039141083e1b3c5da81491729202e13881cf06a61304263880b04e2016c01782db09960b5c26381a301da03ac046801b144603fa512c07f163d288e2ba8afc86eb1b3c65d4271839e0d4c138837512ef114c29b4375839e0d4c1388e5f04824c7413881cf06a6397c12081f906c23c22138c241039e07cc1ba835304e2450422a841f12ed09c616882d704e20aa41b9880712ef0d4c01782db05920b5c2ba832921260a440e5916b12ee0d5c3678c6892ef0b2416b829105a20aa46018c290cb62942403c807185e0d84614480786b64c72138c27106eb0dd41ad835718ad0dd636c8c2e84e30d4c13884a30a623142138c3530dca1b8c1ab86bb005e0b2416b853f0b2a1284603931917ca31943289093083e22041488217039509060f981f904820dd45f68c3521761e243ce8c0f05a20b5c15493230b2a324411f827118b50dd661a8c0f17da0b6c1688c5b01d6097c5b7823d07722892120c1f9181e07cc5f681cf06a60dd4120823f047a32446d88b6e848303ac16b82d1054e0b6c12f8241100b1b9c3718c1a86eb07e40f981cf06a61b9c16d82d10dc60b5c72f82a906ea03ac12f8c1b0483316c5b7824119210dd60fc8c0f03e62fb411f823d1922288c5b741cf83f20dd440281cf186920161ba81f9100a190c0f990bb17d9073e1ba81f9100a190c0f98bed181e201c5b7823d0096073a403c1f903e60dd460788050c862fb45118c910b0a1e7e11f81d086eb201432181f305a20b5c403879f054e407c2bf8bc706ea42cc37284c10dc6131c5ab8055174a2ed498d8ba108ca014c36289770b2a2eba5d2cba50982131c35290f908ce07445d0823f1ad62eba1bacbc70afe41e45ab90bb03a22e8411f83751b622eba3cfc79f0aee4c8a3cfc8050c861e7c0ea901f83e620144039329203e4cac18dc6e705b60b4437185950636191280fd01f26494cae0f9931ea65307cc98f931b8b364c8a3cfc79f263601ec72f531b83e620144038643265203ac98d532983e62f84026932581d62d723cfc1f3100a201c321879f01d64c6c5f0804d16b94c6e5e3805316c94c665f280531851288e03d8db08f3f0b5c16881f30552201440386430dce0b6c371879f04be288c98c8bc7047e306c5ba53198dce1b8c5ae824318362fd23cfc2d705a207cc15482db2632288c3cf8260944701ec511531983e6201440386e70dc608e43678bfb047e32b460dc5970c89201e3218bdd0d9e307c36c8c0b1cba42ec601480583f2201460786d518361b648498c0a900b201c0f981f905a20b5c98c8bed263630d402993250d4a201486482a91752214c3c587af208e10ac09f818916de0ee462d532583f207cc403931917da4c6c61a858b00a6325c99281d30f161ebc823842b26561654994532b97da32440b58c5aa6531b9437186baa64f14fc35d532583f2325c0f98bed0dce1b8c11c823f1922165432253238dce1b940d185750aa54c6e0fc81f317da1b9c16d84cb0dca0b7426082d109720b5c0d1857506e240ac2a982a90b2e0984648823f14454c6637384cb05ba130425c81a3263215d4815931aa6431b3c6565319a6321b9c37281a30aea154c2ca931aa63f1b3c5fd531b8db21b5498d931d8d9e320298dd0930d9e32ca98cd3190daa1b646229093185d4c6698c86d51952424c36c8c7aa63315f432885a90ab22fde5fb816b0db2315c8498c6697ef2fdc36c909317d1407e80f8643178e2fd488f8be0a62f086c80e4d438436350a98ac5711ea52e2e1ed85e1171507fe2c6859903fd4c4e32585c7043e17aa385c50d05f6402431387790e1548d61699234a623187439b530f8c0619ba85ec0cb21794c3617285e317152fae3718beaa617140426b926ea4f70bfc93d481f85d23d74620863e8f07015c40f475f8ca6220229ac02704323f3c985875f0a6a1e0c863530b8dbe3f3c984c75d0f114c1e98393091dce0d64780530986ba0d8c76e53079a3e345c1aa8d0c9be337c468f815719b537c60ac81531be14c160a88ce6a60705447115301808a01c2823c58b208d4bfe32c8ebc903308e440c52fd86622ab2916d22d10814bee28085231fea1c1a97cc50f22ed4bde25e853290e713fc43952198026486297ac0b5046118a626984fb0c523d9a7a9c4e7092a3d4a5e1c2e903662f0a979c4e50a3a3e3c7ac50ff8ada183437390fea5e33d6c8668182a383120c34584e107d613ec8e087f70fae1012977c65f10461fea976c4910a494bae2ff87210df14ba62c88348a5cf17cc89b52e58c0a1a4c38052e38196456a91fc4fb08ee14828c5c6a9088d329617d88b891cf01344734ae389fe2b8a5c0c21117010fee17d8ca484ff09fc1fd4b0180ca2c02801c2d900021764163823290674654419483d8a0a20f24c9c123132508de02e82369f6f014c7db4b8b89ae2e2a75cc06520053a560b2923e9b2b13fc8c585209b233a146c88dab047e)) (q (ReplayFast.packedGroup 6 0x325c5a4881d1f6d21fe43f85df2646073c11d816b193a3244514cb490b1e28a4656801f1f6d28fe16d82d116062bfc58a858d04c22c741db823f147e16ac52348038476200c5908b0315fe05ac58e4b218bbe073c11d804710fe459c038801f14522d245908c1294532cec0b58b4c90ff177c0e78bf117ea2d2443d8b3690074c8c2ca8803263e4c8c2ca85df10fe08ec86c487f8b46073c40e8b490d9e0dfa40ec01f16a5200e99185951451177e9918575039e068c2ec88030bbe207458a8655164a21fc5844b2596060b6c1688b990b2e2bfc3368b1d04c238ba43fc23b2646200c2ef881d162a19542ab8577164a2bfc43f85a8964b177c401881d162a19540e785d90aea1b9c37290410cda2c741db89b6903b073c57b85d905b60b2459245df839e2bdc2ec82db059208cc40193230aee08ec2d185df0b1a164c5f2881d016a2bca4d8c3b9076e2dd240ecb0916062c7457f85c7076e08fc40e9048900717644d88bcb10052d4e5a386cf16a52f2e9918bcb0bbe165c3364bcb839e2bdc16d82c904664c8c5fd85ab17952fee0e78af705b60b24119806b07022f2e05a8fcc96d342e41fd4803936201ac0e78af7042e4c8c5b48a2b17ca200c1c08bca90071304263858d0b1e164c2318bfb100630a46058c03183e0edc2178ae490071304263846317c22fa41db880315c930a6022888a97f713042638463187e32b463d842f13892f9632c864b181e163460b4b69936201ac0e793230aea068c2d1865517960e045cc859705b60b443718261139626dc4c1862716d12f2e11d81cf135926c60e789b117962bdc2ec82db059208cc0748b5c97972f941bc85d921aa2f945e590b7039e48ac16482d7144e457a4e4c41f052126c65f283790bb2073c57b82db059208cc3368bfb0cb2073c57b89b7016a457c4d8849b079a27225fdcbe506f20db46018c17181e011c2ab8b3c97cb17640e78af7099612e45f28fcc979717640e78af7099612e45e58be5816a0ec25e5cfcd092e457a22ec57f0cb61172402c23910091d6e16882d70b1e164c3ad4b698b364c825b0c04522212d7637382db05a21b8c31d86410b32097a5a7c04d07722f2a595c1cf19422d245a74b2581da08ca590c16b1939263e1f590b11ecd200e2178bfa8eb70aa44c7423b86a63f341a991410476200c0e780390ad2071c05a8803039e0d4c3ad85c094472c945848c2906c630ba11dc80306a6073c16482d70b821d6c918829110060d4c0e785690b7e16342c7859304762c8426082d105ae131c20e82a908c62c945118c4a964b2c94586835516212c961ac835d18ad1d6e0e78af705b60b243ad4803964a08ec5908b15100630d2592cb21047640cc586835f185108ee5928b2106a6073c57b93231f9a085c16882db00aa016412f805705921b8c8b58641047630a45b28be1180630fc1dd8b2a84770b4416d825f0dc61904633823a9657194c11e8a4684770b4416d825f0dc6190416b823b181e2d845ee8c170b1e0ac4595423b8dc6190411d8be516ba2fd41dc86530486291a11dc6e30c8208ec5b48b750ca608fc1db8a4684771b8c32082d105ae08f46e18c9118ca163c1dc823a9b8708f41df897e98cf0d5c6038b6917ca2e846324b2586a6319a0cec19d1b852c861a98b2517062c82717c23f13052e0e0e78b82964b2c94515c5df034615d45cc8bed039e28ac57b4b2586ca1b3c26081a309721b9c26582dd0aea40ac63445eb8b8e19242f54b21834615d426084b90dce132c16e902b164a177c58a8b0d06a645041b08b11083a1b1c590433f963a2bfc16d82d104c20cfc5814c67839e41425d0c651009622025c1c05b20a1177e0d1856914110cfe11f897883c31b5463341cf839e177c19f81a303c215cc5cc814d174205640a98c2f170610747e141e1839e177c19f82db0996068c01e857526462e640ef81e1029a2e840ac8153185e2e0c20f901101ea3eb485a8fe11f7e4a7a5ccc6e70dca4b220e7c5df067e07d40e786e70dca068c58a8b090b3e2e642a94cb39582189c51a4b998ae61b5459045df867e07d40e785df162a4c8c2ce8a298d9e2c92513c41f25a5177e19f81f51966177c401c35918b5177e19f81f51966303c023832f0dce1b942ba90411922177c3d687b10f9a1d5c5138021171a28a420f8c5b22be0e445cc45df99660cfc0fa93230b3a325c37386e50aea410464881df03b615dc2ef911f100610ac5b78e2f1751289e19f81f5144d32ce19f93230b3a1b5436c86cf19022d5c659501f8cb6193c60b4e6f88aa39ba362c6e50dc6167415286c49cdf1b94371859d0d75311637286e321ad2ec632d8b0c972b2c341b08b1088bb16a422e930094574c8c2cb8c91042e011460788810ca6316a19fc1cf067e0802513cc3500e20d4c1ae81532282289c6394a2982b231ca19fc33f05a20b5c99185ad0b1e16bc2c682a914d20b5c16882a9034615a450484c1098e45045148c4b1446118c3658bb094530d741ac8c6d04e2315a403c741208d0cfe5ca81cf03462c542b48a0916124c8c57f858b00a62c0c16d82d10dc60b5c2d6858f0b1a0aa45928261163a432411f878b1452201c51587af0856186c19f4c1b88aa1aea504c6e70dca2822597c01f00422cba5abc5750dca1b845ab4bb58dc61b6435f8455185d2ec620e8c44975f4c8c2ba86e70996) (q (ReplayFast.packedGroup 6 0x25e4415437385a20b5c0e682a7188a2ee40e68c8900e213042638cbb08ce10cc7f581fd1325074664481d11cbe0c6e3688cba83a3308c64481d10f161ebc6288373063632c44bc911f0f3d25e61aa8c6c900b01c437286e312f240547394373839a322426082d105ae131c154846306e6055c5cb431b839a0c6a0e8c1d118a2162c36f879f81d62dea0e8ce5f197616243cf81d1100a32c2640c10702d931ee17984f922360e94380403385fe082413a8f5f1862059c8018033003649d491b47138e261aea634c2d3058a0a32633c03d15ee404c6ff480984322022055c0a3252d027e055809e98cb15bc2a24c63801a41ea625c3fb1e96402241ec68b09ba20f261fc0df060a3e9a61ac3051d35307e2888716982f0c0c38e4c138c1a08c25fdc4ff16692fde17d931097eb365c7438ecc97e302c41164bed8d164b825f2c2fd11792f8626b92e097bb03049544bcb85c642825dac21f04323ab25c9c7430de125be03881ef0436301a492c2db1725100e4b789250806318a257c3eb020e12bc3e94bb181be1e3a405c80b05192ebe92d874a974302c40bd4b99a5de14925c9c071045d2e0e17e8d9496eb47b45824b6585c608740b8422185c608825b0c1531b712cde1778b3696bb1ef43fd4b5788f204a493e4b21860e2c825a9d2890fed2d361e6852296933e448504b3f89223c023b8c77125d92cee0388e06966f02c47b74b2f85e2180437d4b2b85e245ba3cac20701961e521cfc3cf073d2c960598b9a964318d41324b1d89ee02cc0bd4b1585e605ea584c2ed05212bfe7c8852494fb03040c04a4785f6365251fcff50a3928ae27585110e4614ca514c50f08c5283e287846493bf3a94721821f1a91272e2af9316939313ac2878532938b0c0c8ae4813843235823cdc8130f35270e84f8406937f3a240fa8e4e9377145426749b9851608c229acd9f0a6a355a4d6c5d9135921fe43f8f5a93634b4458249af9ea228042ec92cc8f4b13943d28a00935b3f5450049ab84ea277a4d4d2d70fed260e3b387f725d925fe3b487d9080d236e17388d78ece3d44445ce390ffd2206248852090ff3df450040e38d0a0404071487b81da214e6ac81ef04323aa240ec5cb0b9e099240cc53f0a8e1842401c989020e235a3afc0470046283a3a7c2e50bc6135c37846438432009c1cb81af202e3f3a2efc21d11150cfe2b082190fda431a16ed18f085108ee1b083551d4507862cd909482d700f40388b23242101c60b5807118ae4c8c36886d918d2163c62d41cf8db232620b5c1cf00e205ac62d41cf839e48ac16482d706f21e145c9416b80e22d5c0f04071839e48ac16482d700e20cfc0b59093139105ae37182d1039e08ec915833f05ba4c8c2ce86430e9e05ac991859b0b3a177c11d875f1872214c5f8475f839e1b8c991859513761b844dc859d067e177c91582db05a22d245cd826111b625fc89c8a0082d74c8c16e859d0b2a166c0b58071039e2bdc10b80eb13622d945f08c3f1742300a3a7c9ab138e26d418989af079a270c0c9891f21021afa321d32305ba16742ca859b02d601c411d84c1098e119435c86d90daa2ed46058bf718f5168636786d919010b7616e816a88d70dc4889433f82d6168c03881cf15ee4c8c2ba86e70dca1304263846b22be40bc19f90410b3a407c6a28463137e26dc4e285a1076e11cc61745a1987e32b42178c7a867f457c2ba8071205e11ac0b585a32646073c57b82db05a20cfc80f82610b42351437086e3139626dc4c1862718f63e643698ca8867f15d4038902f02d64c8c2ca82dda63a1b640b5c071067e0df4607837b18e60b7461a9323047605ac5f6859d0da2325a19fc07105ba177c99181cf15ee00f411d82d105ae3f3419f8c39186a300c301858d0b1e164c61f82a90ca629f219fc2db059201f402a916b16ba26c44d4416ba1f205ac64b859519210b761b88b8280e301c49918575039e1b9c26582dd09820b4425c82d70346190c5848b992056165c154833e8c8701c499186430b26167c2ce8c350d9e312a321c071039e2bdc10b93230c8628ac61a8c0317c21634022875f187d190e03885df264615dc11d81cf0c862d243a78b3f18062f8400f8b610d9e08fc6258595187d1d3e99181cf15ee085c2ba86e709960b7426084b9034640ac2cb901f263e01143678c1f110232b2321c1cf15ee085c9918c3918262fc42cb8baf008a220464e4071865e4c8c2ba86e70dca01c42c990410c861d3c1c081cf15ee3f346a2823b1006407c4d6474f8c864c8c038859d0dce1b942ba90410b26200c9908803203e08ec0e783b70e9e44344db8ec7083a2cbc5d9866c9007177c0e78c8d19222d2443d8b468e9f011c2ef887b167a15645954643865e1b9c372857500e2410499185930bbe073c9158af705920b5c58c8b15163a407c1db89b70c063f348af8a27070101c6991880300e22c0c5d88653162a163458e40719006191c2ef93230476073c038865b0ca6190c6488c9d14522fd2321d3230aee08ec0e786e30b1a32345f68b49168e007c8438b6080e3011c40186470bbe4c8c0e7823b0dc6304c5ee8b491676007c40e8c0f203e01c43a786431032190240ec58d10fd200e2ef93230476073c4018a3f103a304c6078b490b1a2cec43fc87b182d207611d9323100628fc2ef81cf10fe16342ca8c8d17da) (ReplayFast.packedGroup 6 0x400c7f3896898c302c45cd4c5185fe0b4c13e8a22976b2ed46a540bd817a2f8c622c60b1ed63b1c1184c398a0a462a361c4710d85089603882248bdb1c9c2f64c2389be320260dc1631ca117ae2ab85ea981f0b2c91a4c0b84d642f2157c071055d301e038914c967301c459c4c0380e238f242fc4e710bd12de39084b68d3b125434e49878a2e261a528c30714a12d3e1ab8b4e97d313d4972445d859a2fa21d4c3a908b924961648924970b17dc5c24afb80e22bea600c2eb24192ffe18391aa801f003c9094bf1a6463c3a090c2f102412fa616d8c0097b314547f889cf12f12f3628a89790e352f1613e868297831c846554ba989ae2692437c86f0fe920ae391882a972f0bc43059164972b02d46a34b47968e36cc11e8e9c97271b849284b8d860e0b7a5bdc2ef17e12dde52782430e952176013885d20392dbe288871c916b0bfc15848ad860243d20d4c68503510dce1dc837291470a3c071828c9137064c09e48878a22221a448c51123a9221e392897490f7293c8e3874a90ef13d4975485f8a1e1254299470b8a0212442a5c4d70a4106a60808f52803312143624015a516005403d889a802b21dc2a5812325160054075806b034a069c00c81a90346124c43d813d0276217c43288870e160aa41608303116a47e43ba876302b60404146888c8e171a9435b870b116921ee24983530346064c4568891026e128c43d83d11145152e0d2854b055a224258ac4f91629152e94580eb034a069c0d4889110ca0a9c2a586b706021a9445a885f110e1c2e38588a2968f18645fa8243047e364a594c40f21d92c0e30c866e8aa3057c28585508bdb13ac4ba85ff233515461c291488a97152c0d2855103520a9c15683030d75175e3978f94896f17b425b871d096612fc7ca82c50bad12de16082cd1f2a12dc2eb4aed971e3fa245dc6b311752b9e1e7917294a318d438f4a4b8d6e14548278b911fe129260eb8fe2909b05940b3801b109a480a511c2650a8a097a070c265232a03824f3c07105b6249411686651065279613a91b093c307cc74149dd8db6137439e49cf84224b9a4c9c4fb0d89261e1fc812f08cd25e635986ad0aa525be23c891c87671b741d983b70e7a210438240b985e613e408880b883ab3d9c0ea88bc92430824490496984123e9c490c25f1ede319411648e18bb247a245dc5150e2d220e3b38f511eb63d8c377487d85da1bf2437cf4f201120ae28884eb0e360e8c38e480ba5c640223cbc129207d07563ec8774808b008c022879703a90896112822905bd20162c7887c8f3f144432043a38b2a0e8c7ca478180c20d2a3aec5cb0b2e154a3adcaf103dd1b1626985208d870fac27d84408d3b143c89245c38a0249fc28f45a18d82381435d44c7806e2ecc19685710e0111762e68085071d10861a68547071d0dce1ab88bb169d0c6e18d8dab07723b8a18dc3b70776366a138c05b2245090626b84ff172506b64e789dd0196248202ac055035a14c436141e980620c9a0e8cd85055607a20d6c1d1035a3ed437284c10dc6131c7a285a083a306b40e88373035a074403886d91622302c5e28be90ab6008c22e8c5683a301c40d685a303fa074402b90c083a30b4416b82a70b42130437184c7188a29420d6c1ad00aa01c437382db0dca0b240e885c3084209c4334822f0d8a1a7418d807105b60b24117898712d209041ac875b043643945e0475ba1ca30e234ecb030d3a301a362d28b204d1a764c3835921ca300a18dc31b12d110862b380710dce1b9421045c380e21b9c37282c905ae0a3c95386c50843108450485530b26220c51185ad0eb510862a592ca83a307440d643758ace392a0e8c0ed0ace132c16d82c900e208b402a86e709721b8457983b10cd2183a0d6c05500e20b2416b837503a207f40d6828d01da2e340388bcd181e0b6c26582c9098212e437086e3098e2d1c1168fc1043227944f388e102ae05242728c73175214c473789e1192e13fc29087f71ea21b2c7ac41ad86ea303c0388bcd01d603b45b78b4718b6190c0138219191a06b43c0875d1f9e0e446b441d180e20b2416b81d086eb01c416482d704060746210828f181e01c45e681d112d2086c10c8374884301c437282c90dc20b5c88d8571051a1a721bacb4721de32321b9cb9506ca0d9c62b431b80e22bec10d8b18848325bc63041d180e20b6c164822d21de24920e7c1cf03a2292430d8a4a83a3189c30f8aec839f2b9c522861d15c9015602a81cf048232ec36586d119721b1464441cf80e21b9416486e10dc60b5c64c81cf0daa0dd46448cb90d7a170c29f837280ab0c6c0d286e70dca015464c85930ace154a02ac0551652074418d82a506e90c6e0388bd900aa2ca401182d10dc60b5c5ff82a9054e397c62890bb0f0e3f2c89e81591972322422a913116ee32620e8c14d1771015616d84c105a20b5c2638c2303a2015402c805b00ae2dec12f8bff18a22ee4153823d100a21bc65d41d183a20c6c21081f70dca0b4437182d705520a9c2c78c1a8d8b01c437282c90dc20b5c36244218636074403882c90dca1b8416b84210d8b159440592288843090465d86cb19710dce835842105190c6e0e8909319321b5465c41d183a22ffc7da86e509821b8c263831b1e8a118a18dcc8906e61b1418d4373991205445dc41d1991207445dc837318a2)))) (q (q (ReplayFast.packedGroup 6 0x2252243cfc104da22dc24388a9110e22c4258889d1456229445981a909261ed471c44878962227418881070912137c20387db0ede274c51588b2873309b445b84b1113a0e64450888711620f4c4524399896222741e588a484db12c444e8311061e1b7413688a107320f644588195032621447e7886109c614343e98765105e2c1443c918311660b9c445439984da228436e8311061e06540c9885110c20574271850d0fce1f4c3de876507320e6c58285d9011e21e44478d8110d109b636e84b1113a143c188830f0f8a22c44ba872711662294284819503262144430815d090e1394625849311521cf41f888410ee609b429dc74b0776293a136c4b100aa001429d830d18a63b4487683ab1f6a356477c8e8d03a61e24754879d043a09b23e2c4b1113a064c43088a50a1a0c3418783d30f89213e1c483e0890f121c4274fcf82ba21423efc311061a1f7a7b1d0210b71329e65383c083533d443b38f5b03523d6279bd1ef07913a9639387f29c730c342d383d306d135262878d48993f09d464f48cb8d2e3daa464cfff0881231e1a4834b0a7e002419448c58b3641da460c327064a002484748bf879e0f0244ac30f0f492156065885490b70f3c85547df9d4a1f7c22044b1896221660c9886090af4614850484f89ca0c4479f868b206112c6258884f1ec628ac45b4855861a0c3c2858fbd030912c642784b10e4e22c445291a70a1a057c36e88411d4a2154450819510a2137c42b44b19ec6213c27585330a1e143417e81950962216c26f8859117a11d47fa485b90aa228442bc313115112c67b1884f0dba057c188830f0a1a12c43bd82fd09d614cc28788bd115521567b1884f10aa13ac299850f10ad21564278727032a2254286830d061e215442d83cf0f8b469c30d87c4912f1d1c1e048958a1a1b740af8311061e138c39e8841200d215e80a88aa909f213c44a8fcf1ec622cc42b84e7112d215e36d815f06220c3c45f88571192216426e89d30eca1f4c28588c490af1b6c460885709ca3f82460c50702be0c44187847513ba3f5245fc4ed112f14cc28888b6912b213c44a81291155225628682fd109e22cc36d91f9203a1de42708847112a45fc18988c0912b22cc36d850d05fa407426e88a8909f3f3c7b1850f0a6613b427484d110be10ac459884f0a162254463484f8db6057c188830f0fa612c43b2882f0ef6213c805889710ae232c45f82e71eb61ffc8fc814b1c723c0244bc48b1e6d213e42789d3112d40760af8311061e12c480bc77b0305405636e90149f9f3f3c4594ff58eea1d147b04fcf9f9e231c7fa5015861a11fc2538fe09feb3f3c7fa8fc0a00f22c48d388a49feb1b6c0af8311061e13943e9873d0eca1dcc7ad81491fd747e445b4fcf9f8243ac7e788a89fc3057c188830f0a0e11fc39e8fd58fbe3d827e7c72511620b9c27286db02be0c4418788a50a161f4c4178b67062622827e0c19510a12256462900b1129231e285850d118d3efe2f08a008f4b17843d24fa980f62d52253cfb7094d3df626e8f369ec7126423783111ec61f5c4558f7d1f523efc45b8fc110a2137c7e1c107080d3f062838f610fca1dec179882b05ee22f27dfc5071ec23ede3f2877b17c93ea624d88a89efb126424d8f631156141c454815f06220c3c4ee88b29ec712647b1850b0a0e23127b1c7df08de3d844554f3786220c3c36d868b1e6e1fa27b0c311061a04a4220440b881612a42064f4b8b3609c2787c17524a60472763cb9b02260bac8ba82230519020e5c8808290230824161827b045e20447b74b779e9e3d245bb4b0984ea2c22756c6010e4246ea752c30f06221cf26e0cf071b823c22253c4a9094e1aa421f4ea38be60f826adc4eb0e012ed66ad8bb4968b02cc17984f90bfe441462383b1168a13148f3836d08d93a76313873695ff274c2428afe99a3083c046496982ae334240ac0df04c51a0e341904f096a13141d8915e83e707cc40a4015802a25a2640c01519012f3600a8bcc97b300545ec4a4b802a292a576c01515d91d7600a875c92f300544bc43a3802a0e8a415c015105500ce00a8032813f005404f40ab802a02aa0f0c01503c12b4600a8ad09d37005493d4a09802a2822743c01525413a0e00a926a975700545d54e7d802a492260ec015183939ce00a924a9cdf00548ac4b91802a2e425c7c015171d397e00a91ae9ca300548d64b4b802a2d2a721c015240138f600a91f69c5f00549044e07802a47d26ffc0151f51370e00a91a0846f005411b4db9802a434a446c0151ec1219e00a90948aa7005480343e1802a154a00dc0150035071e11281c6809f013c86441a789ea48e20d2c42f1d4d068e2878350802b223443381a7002a3da40d281a307c136ae17686a09043178c1ea84d7104135a603f885c9a97139c24d853296df0c1c5b74d4987e212542334d479f264b1265dc4f50e0132e633885cb0ce5324e0df8c9299630a7c14c82de8e77012403f873a995b09ec8e54ca98a9a1842601c0671805328629f83288fdb272c10d87ec993b0d648b44c9989c20e142584c9785e64ae22b1c5650ac61be214dc22704460a6a648c00d0012050240ac02f1cf9157e1cb855f035e20549894c8182ca46848014c6d829205ba632c5e118b925a617f820904be078c37082f112d246840b2923292d30bc437082ff0412) (q (ReplayFast.packedGroup 6 0x2fac4194f478ba24932724cc41071d38e609c8131003534e60d9876c92ab14044aa4cb789fa1d62567cacf0c1131fe530868b14b117c618485f10bfa25e45e68665173931f6826823298f318646ca4b5985a62d62304c275056117de30485f707c130f661e801a98e31ae4358904a98db1d541d84c5584ea1ae45df44098d161022627c0711fb51c263848a6d0c4e2882624c2fb1441310e21084ce987b41347b94c33805a2c5205bc01707f23982052c0a5016d1af61c7854d0a8e1af2616caf5192e180439744838906252239acb8f0e69309e0098009023930660b082091e1e03dc5c94aeb89222baa5aecb4b0cdd22d60f288b4890314e412f439d89aa120428f8b5d07392b6626984d515b102de05b801a974309ec00d4b5398162a9a5a1c0fd22312c1e30385f507c1270e248849f1d792466112828e9193187c57348bb8a8644ba45bcf4f20122a9a459c73f0a7922c627e8aa6915f135c2918f8f237122ae3b38f4691531b947f3473b971e218a002c0050e75001e00280068e670014399453d800a14f23f5c0050fd51cfe002873e8e73001439c48a583ae2194075820081c3312c55340bb860a058c30182e904122d448098bd1124a02ec5a58c3101c1228e08392f08c431884382858707810e6e047839a913b30c47af8140911f0c4c251482185ca2082445c31309464b0a2d0cbd10b41218626c89189023075c4e280c118311f9e72888108fc3142c30f80cb20123eec57347c589fe0f341c290090196189c8ad47b785d206cc13a88a28a7303ec29c47599e863e3c00c453980c605021eec5950dc223ac40f827523790c461ea930c8187012406187671ea20c421b4c2f907aa032c9854311800a0b9c2728f5b02e22d9c07980250eb10c3e10482ff1ebe39c45e8892503ca39420c8cb531419001645580048173166c4454005800a02e40c884d902ba0c4418787e10d9a1b6c459430d92f221a2002c1910fce1edc1ee80b9032213640ae8311061a0c3c3668861000a22c4390900d10c6313c2ca87c51115001605c819109b20c44187815d0d9a0adc29087f70ece05c41868369113a0014643836d189d00161b4889d0f6e001429c830d111e30b41bc837b18662c1c61386c7168631243868c3c911f0da444e86470f6e0db48708c5518e2193c3638c790e1a31fa430c8610f6e0c3463e8cb718861c841b688b106d22272430c0b90322136418886850fc214843fb87d7080a22a434b888e8fc31f9c0c847b7914a22da1eec7e110c10da60c8830d0b4e0f743db83688fc3064428080b909b222ac3f08521057a0adc3fb927d0ece31b2455c491032122960c884ff01721364188830f0dba057424886cc91432e3c0a148958b6219ca449c4f10aa61be2445c3511fe6018431e488986061abc38f487987ee2fe225bc62d096d21665ce83f10a3218f442c846690ab1adc528485181be18f205cc0b903211f7e1778ba08a97145c721818c890f08341058e6087471c341d140b98922214405c81910a961b7426b84868a9722cc05c81910dba21442a588551141152e43c80b9032213fc42887df1162229430d83d50a951f7e08082f3220a1f7c21388a890f3214417980b903221b7442a8b1d1141215626a84878fc2121a3efc31109a6270c36247c38cda1bd43384113822647a48778b9a817302e40c8454b8f861f7a05cc85509a602e445444b18606430a05cc85509aa02e445043998c6222ea05cc4b107e2214442a84d10a9622cc17986e102c202e45f488b70a2a2f04267838b071225e44348861114a22c41ea839906262272434c51507e20c247218b9d031a495442cc46d092e36c242ac8510a9622cc2588851116e063c43085010a421fd47cd8855112622c4390900a90ab140428a88931b1218643ef88a4822713e41f886970226125c21444b1896222aa2a5c1910a96121a3f3c4fd11491f8e18486b71c910f261e48fbb03091f86188830f02be140436647b78a4a1edc3fc47df861a0c3c1ea83c08f8b313c2288c868a9714042a547c38f8614923dac0db01ae006a2a5c15f061e0c4436d84d70e7a1fdc2a544b190a2063c258812910c11ece2138f6a896306444288487061a0c4427d84410e8a1fe43f2877b02be060c15e87df09aa135c4288feb116622841798bc111624bb41ea88a483230644457449d85e613e42638b1500761274196856d192d121e0c7886084db1f5c205419190b209b44558507032222dc258889d08fa3d843f187e50f721dec45e82f9111222444588e3911490646243826d09620c44186889d11562144282819110c20bf4094847d119222f2253c77b1179121e0ae87b3090e216418684b1113a11ec25347b384da22aa243c26d09622274455847b0dba0c44186830f0a0a1aa43f0426d84da125445484871166137423783110d1610143ed876f032a274c4284487890e09b424a88a90962227423783110f66065442884df020e101c3ed876f179621e48c1875111620f6445047b38a6209b2243c8a510b2142c1368495115211bc0af8f7d116612c444e850f0f6a22241cc88b11122460c45b88790dba3f04188830f09be34e45e543998a160c341878e390f663e6c1e088930c32186c6c488b684db09b445b83990326218445287b51112224424388b08f6b0be442a448784da22dc51588b3090e22840ca88510732) (ReplayFast.packedGroup 6 0x2a9452b87f705d20fc43b38f510ffe3d6c500808f020217644b3823314da06fc09b878f01b603fa003c46524e213f40038a2f11f22a8429190eb01931fd454c8f4907f62a8c88f8a6a800f13f4232927108560e140038885147623a436d82e715fe12440ae9125169a4bcc3668b8b1466287c3fa87f70d121a1c51c8f491f361d9c7a887ff1eb6280404781030bb60c341f78a3d0c421faa003c46508561d34248838509fa49c428f87f50fee3e6c3b38f510ff2057495b8b05214205c40b789fd10ea025c04981030db61bc436686ef0bb6179c34383ef0fd6001c31280c921f11fe696e89048e9b13f423292710e9a2d343fa87f71e921d9c7a883fb14c6241c5668a010ffe1764047913c8e9b124423292710e9a13f428f87f51f3622ac52685f1061a1fe22f8c309015a0284074854a861b0ba42f89159046606fc0e0820b041a0c32455c5171b121e3c30c91488ff3119417492710a3e1fdc2f887f9156e22ac47e47f9a4e223cc28f87f70ece274c53b474d89fa146c398900b201a2d3441486190fea3e6c87c84911d0911960c78465145e23e454b874d09fa1364248851f0fea1fdc52a8f490ece1fe41fd8aa28ff3191c8108f9d13e21fcc5e58a988e9b119447c8a97145e2a7c30f849125da1fdc52a87670e9a27c41358bcb1732238454c474d88ca2a7c47c84d9145e2fdc5518a550dc229ac184851702c604dc6c486b704ea207c2cc86088e132aac5fb8aae88cb1354370851702c6146c3fc8a3111d2124427e83850a3e1fd43fb8a1f1e923e6c3b382ed160a27445738a3d23fe1c241f48301026e1e3c5be80c101ae08343a690f9071e0cbc30c861b099e11b42328a3909e21ac425286010cda16c462a4ae7946213f426a84910a3e1fdc3b38b0513a2287c17686e10a2e058c1849021177a28823fccae70ff2135481988fb1d3a241a819c4d520660c0409b878f018203a48ad8aaf05f621cc8b2c6a522bb44d452b515b8922135427e851f0fea1fdc7cd876721f22c143138a6313fe180489ecd81134d40ce24884d514da13f428f87f51e920fec53c4ae78ff2190428d872f092214943fa8f491e2a44f41fd861f15951fe65738721201620a43fc8a6c9f530bb434a86fa8ff31c8418484b7179a17e443186b311261244806861909aa13f428f87f50fee1fe47cd87670ec643e4060863d02461c8480588f30e42402c58289e90e42402c819915d1efb041c52c4e8590c6030431e84551d2e08f475e4ae78a2e2b9c47d8aab25da08843fb87fb14ae27cc3b388231d0a3df430c8d8914d93df632e85d9133647a46c08aa5011e308a742c5a30b4e266c7d48a8895cf0c2426a86e10a2e058c27e8b4d0fee1d9c5738903160a297c4fd82ed14ea2ef609b86b716fa09d4304820d1ef92b9e26a84fd169a1fec411861f18921fd47cd8ae701821e3c1c283c1177a3a144714c498bca3122742c4d509fa2d343fb876725b12ef6060878f11e61fe43b180c10f1e18f409183090a2e2ef4248915d02020bc48ad832f020e45941f88e8508c6125c526869725394596060878f14dd45760ad8a4d00d6467c4c64e9d85f63a72742c6ad20a61154742515b825e04d46e18863201a1acc85e51598be208c28a7cdc30465453651f83faa293030487c4c4984d6197a384c4ff18921c2289eca31155e44e630e8aaaa25f28ec892ca3113a228bc27e88ae9867307458a4035839600e401a8b14805700ac61947e784121f9a891c497212d447e09b86b710b144662c884629e5f00bc797511195f23c7a797c02d18d23cba608c031065918fe608863e9fab0f845838fd4808b1624022510d8c5a0f825fac6571e212d1e5a38bf4a1f313f48b950f5a09a08b2872c5b307c143662b582949823083460842678c8223ac13347e783c61f9c90e82de9f07082492382091f0607645c88e9501511bde37b85f51cc1435e0ab8cd28fcf09f40f287e693771b8c4dd50d58682163c23440ff85a603fc82650bda1be42f2869c5151b1120c61c08567106143261fb83aaa18f02248ee50c3829a3862860c6b9055933a66748200a17b3f5431f50bb80ae016c8bb50b785a6083415590b58d620f825e2c3f7178942ce7018464a1630d0c03450ab846641443064cad826232b25e2c6b117893ffe1008fff03f5427e8348428a12b0e0401892d49e1b44fc2314969a4d205644b44d7b8a7e35ea66eccfd02a23372757ceaf211e3c0c3288f0ca11f193432b8f049f8b05947e24df99bf208c2843c1b317fa3da282ccfa120b211a2840c6711972191283dcdcf0292383a835cddf1a1e051c70c5051846615bc11645f79d2a17da825c903156a274c56449a993520062824c86f0a4d411e0188380a08314548e9503f8a2a17d43038beb12f23fc2819cb2f096e0e647035031827204c40544d87841a361a5bcc2e916f140ae2cd858f07012e163868b84a04f0fc42318065212d408628b83090e421c6c80690850c5a25e280fc4f51d0d2e165c28978878713f41c283cd078540765c88bd890ab145442a501589ae1364482500789b2134c47e4fff8ad216e27fac031260d3fae01891169fcf05948a74c3d87ee17da054cc3d0152006a7f0ce5107c207045ad4fdb8702159c1964fd5841a08ca5c6c6e304122e327e7c5b70ce61c343364fc18a0249ba7bec71f17261664104863e9ec3))) (q (ReplayFast.packedGroup 6 0x2c41778b9b140a44945264f6187b64bb23b6c2f1060e08246188f610976000480185d9015a1db4380883303821a3c5c84f61860e082481f90130eda02b40e08f6083870bfc104900b21a61cc431c82f1002a03746408b8d115209ec0e1514792a21ff449140ff81fe241a892c50110aa491492188d71102186406087f51f36300c53347ef879a1fba4c1c983160943e609c91b0a1671404440c4d51101208630f826b104128fe7f3801a849709ac10382f9070a187c125448d891a1472382c4ff147e1c12847c019209b3e445e5503389fa408617287589f3f18746c44f9d8c4e3622724c52309fa13fc4af44639f363d3c0af838507820cbc231846907d2048c3e982bd03052eee2fe8bba981b0b9c466427d85560ab4169827b04fa077c0ee8e51229d1d7e2ad835f0ebd17562ea838e8827400c6068e490825071634c811503893b1e03b80ee9a831b2c77f4b079d7a350474b41c39b862c1c1198231041a41340e183e09d5b42cc2314c998b5619c25fcce0717f117562ea82de926313f45a6492d925a186c4984c4f9df63aa41218da088cb0f3c232456f8db632620e3c56f038d0a6e038829a969b13545a64c03879a43e25acc659211d0a1e1438c4e93270ba45ac447188e2264a188c4fd062129261698ec68e27165438949e78532495a4dcc2f11f3d235e104886490e72c8c601484d85fe29221d9c50907650b4616889e68c5311e431446fb859e2132019c2e9006517c60748c32893b032c33a43d78e4212dc1768c2d1c0e12d437d85f91c7a25e45fc40c99f220062003c00701920f5c54b83d1150d0f5e1eb83cd1511032624e8007019217c49388873145e25145508a9710de1c2a439c3cd155a251c51884910e160be433a927d0fee03040918f512372295c4f982eb01622e6c0778aa500f201d43458e832046082c8a345f1a4e217c45178945152e0be4353c0cb092219d22f8c3cd155a251c47d870b05ce235c3fb40c9831e001c2c0849d24e217c45178aa1152e23e427e90eb0922032429045f18a360f3455688fb136243ac4f98a57154a17c439689b88be317c4186449d90e61a9c24e8a97154625146258a2e893b001c1e68873201e12740898a569d3b2c144f948738d4e21cc5518a2f05f62a5c0c7862711f2365626c8d8989223652616c2ed1c0e1bf2439c0070d4e0f3443949b994622abc17d8a6d09220c0409b878f194a365406d8a570d4a186433886090b6e489a439ca31155e13545368491060204dc8b28ca48d4f001c3538721201629ac390900b0e130f3453646a7800e16062c08a9f079a2aaa2c0c3d507b62a5a07fcb0513fd001e38480ff000e28f48f08a2f12560bf426a873710e6148c2c087f50fee3d3c3b38f510306049c09289b9147622bc4e88a3b110a28f43538a1f0bb623a40588b9b14661a2c81185d90bcf36044bd45db8ffe280404b80930bb6179c45949b98e12287c384800701fe28bc4dc88e909aa12448f085230fee1eec3eb8113146628c43f7c4d523221fbc2ec808f192e2c543428101081926e649591e109aa148c3fb8767185a146c58289d11372287a616ca3d09aa28e45bbcad514611c2607f80070e1213544a28aa318962a5a384c00701fe478429187f51b121c246168b770a361cb47594c2d81fe362400391e10a461fd47a79009155d1c266c4800701fe478429187f51e9e402438487f70ece146c52b8a97137227cc58288fb022612724dcc601032e30b405889b916291c266c4800701fe478429187f51e9e40243844d89800e03fc8f085230fea3d244a983fb128d03ce656809e800b03cc0024bbd89fa256a3b8c20b041a0e3a07fc515000e1dc49388bbd145e28ec49586db02be140429188af0fea1fdc4e88f9b1442362435b861914620e1424887d30782287c1f4832f08da048c09c81310b8603fc6e182b311d22e6c3ac8a32979b29dc8dc89e8977b1dc49388515000e2dd429187f51e9e2ef48058d890d6e0c0c5e682f92012060c091915c979b49c45ba851b128a251c4a888af179a248c4a786651266065c0588e859b02246a5dec77124e2001c5ba8bbc979b148c3fb87bb0bc246423b8c0070ee228bc495850109aa148c510900b0e4228e43fb87bb14622f344e88c498bca46425e6ca2120161c8428d82f1032e02c458a810f143d1dc628a80070ee22f348058d890e4218647428b7509aa148c3fa87fb1e9e208c63e9009155631244f94e85952e25144f88c0b153d31f64a3894f08ca248a3b8c00718fa2a5c4a28771201131f628a851b000e31f45e68d8906061adc26a8e84821f058418186b70a2a362437182751c0a043c084881f209a166409c86089d0b2dd429187f51e9e3a14499900914ad3a163fa8f4f05e218fc48d9009133518fe0d98fe303be18fa63ecead032d2f36535800716ea13545dec5230fea3d3c49d900914d92dd627e8501128d2bfe4ff890713622a8a573d27115422b3448289fd09fe2dd2470cda51d1e08f475948ab8a4a1fdc3b3874d14d51fe658289d88e9b4b644794625831e242a141c8630d5a1acc806830902c60bc42f8862502422c1c37d826709e2174c6bf8c41050608d2312c5f106121c8425b9159165e15cc5e64007831e001a232c61f189103fe7a88a010bb2259c6e182e9037e31f2003c465000e2a5c47d8491155a26c4875852513e6) (q (ReplayFast.packedGroup 6 0x286426a8007201e058c18280df23e6124429087f70ece329407f8a6304122d447d34ca589aa47cc24885210fee1d9c58287f51e92037c1828163194a33c43a687f10c32477c4b54cf19f4e18643f84b5196a20ba4659cbd11695329652d89f716a20ba41048fa714e222a45a54c8b920e23fc4678c7585fa2d5a50cc4d5000e322c50c84d5000e47cc24885210fea1fdc7a487670fae31d407f8a63158218048f48ab919330fac7e14c75960a31d47fb917f13a2287c159860123d242845194c75946a0fec5534aef958228f45738952943313540038c751916135464c8a19247e1fdc3b380fe94332bbc4d88a189933124426a84ff0a421fd43fb8f490ece2c144fb8ff713a131d626a800718ea322e48384ff092214843fa8f4911fe3fdc4744c7589aa31d45608acd247e1fdc4d78a6298eb135427f84910a421fdc63a82fb147626bc50f4c7589fe124429087f51e9236248bf8cb3154d2f7623f86a919492b9e17c8b5692ab13f44aa411d841e0b14279817b224a03746ff41118c36326a015c61b152d001e573818f00562514535802b023a27c40888a9f0d5a2a842488ae7000e160429287f5049a2a8c5d08a54822300ac535800700562b9c42a8aa3049a1fd43858aa10222295208ecae7005604740e1c18f12890476573802b0922001c63a8a6b0056001c28d811d038641049388bdd154531d63f78a6a986b3e442934b3f91f22a8c4f88a9909fe423a573c0070056403c06f878f14d51c2655089f1153e0c4454b46ad8e163e3c3a741bd85fa36241dd867480571ab4384802b000e037c0de878f15cd260e2f28ac88d5b00ac00380df031e1e3c3568217130613f45a687f70ece1d324c1c98311f51db67df8a608d5b1c24015800701be1e3c3568b3f13d2001c06f878f0dc61db45264b3f81be18f428d873110c6115459f46ad8e1200ac00381bd8a2e294435986ad0c6a0c1406f8263186a18f48fd8fb308ba390c2d981bd00ee080a60cc3e90fa52fe661686651d0d22ae2e686108e131c240158007060a037c8798135025e063c3c78bf911562b9e1ed8a74937301ec07749318fee24c2384c00700560c1406f90f3025e04d457389b9031e1e3c38488ab892222aa4dccdc313712b9e0158007031e037c3c78c190e12085c47989b115cd306618280df21e604d4097878f13d2037c1828bf98412370c8aa8f6914992ef630c90d2974313e41798161060e145437186b721a6381431b820f04a602dc30481391727027c6194a7d83ae475c154812314fa303a5bdc2ff208925c63198c988c1b0bbc0588f6f0c1a0bbc10480b120a125b61048b7a8cbf46dc58a402b805624ec32f802b1ec2001c4b68bbd110125b626a88551c920f344af849112e11fbe17f816105de08240588f6f20a222a47288b4b1915197e003900f0056197c3fa8f49128e246c499884d0d4a1adc7ba89528cbf253c3fb8f510cbe248c8dc89511266044617984f905fe058413a90f9219604447438e3d07ee1ac45fc411184ea0bfc35c82a88217044408586cf81b2037400d465f85fe05841048b3716f6089413a8932805714043f7802b0cbe283453a465f80561b3c4f487ef14ea0f6c2f287f70f76197a457c8af01b2037474148af84c647ec0ec8e828d9f00ac3f7900f14ea1fdc3dd800701620bbc7b785d907b6197e26a919114d9125e3fb8f5114ee3fe481f446383ae3724432402ba01e22bc3f7802a823b25b45c9402b8a02220428d80070fea093417984f90dc20bfc280816109aa160424b8b93174200ac13a90cb05be083c1c780390e5e145435b90d30c32094c231844b0c1100e627c91bb103230b2015c00702c21b8427c87f70ff6208c28d87f5049a125c5c98ba1070a16043dd8f9b0a0213542158a630a2a1adc86986190c6e118c60183c1016e1294063835314be27642f28b330cba197c04782190afa2c5419e811d0f6200ac01c8757215a1b3c6784ba1955e1adc4cd884d14ad2e4e17986e105fe05840588f5f18322c5224bc5810a36001c3fa824d1f360bcc27c86e105fe14040b084d507e2044c5c9838514c6145435b90d31376186431b8f47071e118c1e0808b092e0cbc16f8c0f23f92e4e557900b21a626ec7a389c5133525b617f8161041200545c98a0301b203745d048af8fde403c003851b0e62402c85987f50fee3d444b6800718ea140426a858122b22b5456488af13f545665558aad0e9e27ca3f3c0710fcd453e3588e3d1d0d43e6370816105e60bfc13a82df041e432c0f281e31c0e30748ce4b038bb22c0a820c2ff02c20bbc10480b1166e22a48288a228fdf403c00387ef0a2a410452888550e421ab435990b30fee3d445e68e51166d3fe63fb8a4d1ea22e6c0588bcc8fdf001c280900f02c21fbc44087f71ea229e417f896d0dc20bcc531827505be083c7fc90f918393fe627c86e105fe058458a8cad01d203b404f81e30272098c03482b11ff2115a892c2ff04c647ec0f18dfe940b078c131496d85fe05845668a63237227fc104896d050e2dea3f7c007201e42cc3fa87f70f761f5c7a8824d092228148928a6f0fde29b28a4c0b1137144960898a4c940b28145e640f385fe13cc7a78f49247a21ec162820f03c637fc079817a940b140426a8007166e176450284910a421fd43fb8c751ea229dc81fd27714dd28161048b7b166e) (ReplayFast.packedGroup 6 0x3044648a6c8f8b403c07f80070576146c3988863201a0dae8de88ea857703fc807800709aa0dac27d84790a421fdc15d83928d273e8c0fd439391e626bc53b436b857623fc55384fd169a1fdc4d78abe85771c8459784b710c640342ca8e06856b1b8c1838c3104120ba4590918d01b232046e1884917dd07b60908a4c83cf2884573893a824303fc371851b024209d40f38f5f183605840cb41e78242135400382bb0d2613ec23c85210fee1f5c0b0827505d203fc18184d50162063c5cd889d03ce2c540808f670d0a246464b41e789aa063c0588b9b113a11e41b581e707d613ec003851b093e1cc46418d6313ba0e4c8e041e789aa063c1b580b1173622741f58f5109f603fc0f382310bb21bc415982b516ae27741c2894683cf0c0c174827502c231040588bbb171e2e6c5a886e305be082c0df91351fc607b40f385490d364a7a349c4d5146a02c40c78b9b129649e465242bb824203fc00382bb09aa11e427d85210fee1f5c13a82e901fe0c0c37187c50d26058c5be86d51882082c498839b133a326446c439b84ea0c0c1cd493184ea1a5c3b682948d2703fc3e284d508f213ec29087f70fae0ba418180070d26326444e869723d2181c2fa8e7314f60f848ce8fe3226a079c832489d92922b9c51947c58f8a135423c84fb0a421fdc7a8876704ea0ba4371889d16fa1b541058931209626ac48285e120b61baa4d5c7d71932228455b493184ea1db414648a19ea21d9c5ef489d89aa0dac3498fbf14722b9c4a747c58f8a12dc390908511422caa3e2c4d508f213ec29087f70fae09d4174900f0daa0a3c14687b90d0a04043e28f6711f91b560d986d48f8b1f5c64c8967156d1ee637182e916fa082c181827502c631043b682950d221a645df8b8f0c622e723b6c115021a39bc3da863c8dab1b8c1748b7d04160c0c13a8163188207040df8b8f1cde2e74567863c8d2723a457388ce86d728ec5738950857709d4174830311fe28d415d8abd06d62afc80781631882267c1cdcb1b1c0e1ad40ef8fe286d70f6c7df88390f7e4bb215dc27505d20c0c55384fd169a1fd43fb8f4f2012252c0b18c4105762afc30087211f521cea15dc2e91355048626a81210576372427d84790a421fd47a7836b20810aee09080ff000e296c26a847909f614843fb87f51e9e0aec1b5c0c101be2cc449942bb9ea2082410b8015164223b43b6889c84fb1d9c4988aa68243001c09084d50f8a063c45b412181fe372426a88b7130a287c26a84fb08f214843fb87f50fae23b464c8a590ff6208c7cd827d09e204843908a5f07b60dac15d80ad014239bc074863c86d713c4090872114be176430386f51ce62e7453d854514ae0e1430f83c10662294c03d921f0cb90aee27882f106061c0415d82330d2608345c7427d89aa13ec23c85210ff61ee43fb8f510fae1d9c4768bf91932298452c88db25e63d6c3ff896714021a1436a8153011e06dc0da85d906d609f452982c31f9e0e6a6e4c00714b522de4998ae7143d1f1651a87c50a02220445b87f499e31354652d26d1917032c5534bf991da1db452f439b973a413c318910c84fb0c0c119820b041a39bc5c7827c82f713cc1cd817a96a302c40d98f6918d2082c60e807303ba467a59bc2d3058a0a4232fc08f0cbd2bbe5be85cf1eae2ff23fec9d90ffa298239bc6a5109914761cb8cbe857708cc11882d3041606d40c8ce6f055503fe0c8818f032203fc15d800723e6254c5658ac109aa2d5c1598b8b159a0bcc3708aef08f229e41ed851d0fea3d3c59880c12082058428d872f14c600e41088b7a8577064400382bb031e13545388c7512750aee0c880ff000e063c27f84d5166e0f6c39b847918ea14743fa87f71e923e6c15d8946941b078c03981fa8e6f0f6c27f84d512960bf497d8a0d17ee3f0439b86a50fea28d406086191e9e47e40918e59133d2cde4a78c751579064607f80070322241c5608acb12de0f6c3fb8f5114c63efc5668007158211e428d872f0fe6127c78047ef82021a5c8ce419181fe1354003851b09fe065c0c884790a421fd43fb8f491f361fbc53a83db057629b23f7c4d509fe11e429087f51f363d243fb87ef12060f6c15d88fa9433075c40a47ef8602135427f84790a421fdc3b387f51f363d2458287ef01be22741ed82bb19e227ca44eca5f13f60ba400a8f7b15911fbe26a84ff08f214843fb87f51f363d243f783db17ee0aec51847ef89fe28e43f78aaa832313fc26a8abd11fe0f6c5068bf703221fdc51a89f71ea2037c7df8abf002a29c221ad15711390aee36e83850c363dd48c083c1086a0aec39e47ef89aa0f348a647c5831e252a2f8caad237227ca126c07501dd03fe07f818f09aa001c07f87c523e6124429087f71ea21fd47a78161049a1fbc2f8895313fe2d5c59891b905ee29e40608acd09f20bcc531827521f2432c131863317f117c626a84910a421fdc7a887f51e92058463a892312761fc48dc861912a21b841798a1916f643e4107826301ba17c250cc4d518ea24ca3f7c7ef22922cdc2ec8496849b13548f985210fea2b044a5824d14e11f1607f818f09aa001c8f984910a421fd47a48aef1432252c51a87c5154d286663a8ff71255250609486a9128103fe50c84d5000e03fc8f98491120e23fc645852101be1fd44798f490fe218648ef88d881ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf32232c00f128a119400780071536125c3844465801e251400783c30056255400380ff02c20bac7028a9b09aa119431a84ae89ab2b6c5ab82b315421d6454c44af973603a48ef8a4888cb11947a787f524e248fa24bc3c301fe058401586e3001e3d7c2328f4f0fea48fc6308ada848f0c0c38f82470561119694388bc81ff00ac007800701fe403c1e188f9153625bc3fb876709b2119437182ed16fa09d424b89f105c62f2c0b78a99020247a434b85cf1a52184224bc163060604844cc44658e4212dc80688630c6210de3578b8f1c7a3ea21e6c63115d903fe00788f9001e2a841e1900f1216001c0078a9b247e1fdc3fa87dd005603fc7a88f59140215743b387ff1eb6040c082847909f6003c44f8a970d0e27c404883358bba0cd43658149088d0cd6199833511650f0e0078a548057003c0158aa28387003c535402b83860f341e1818f005510d635291b48057003c4a28a9f025200ac64d43cd87860f340e1800f0a361cbc54f8a550fe6242491f87f51e921aa47ba8a96882713c434b921687b743345e543cd879a18941e6818f000e003c0e183cd153648fc3fa8f490fee2a845358f5102c62a7c5fd874f11f2295451789f104ea3d7c174807111410f3600781c3000e0f3426b927315be2b740948c9b0c362b5a1e6c00f079a0f0a0e1c00f15460f6c0c783db0826070c003800f086a43dc4a2443595b229fc0f38a648827003c0e184d709520f6c209818f12ad104e003800f15ba11e409482fd0d52244a0e1c00f15460f6c0078007153631d40e143db801e0f6c26c88f8873b0e743b243db801e0f6c1e18a5508260bb4370923f0fea1fdc7a48767154623e4535917f1fee09d41598a2f183605bc3f78b3e8827146c91f87f50fee3d247a88aa30e5a23e455087f1160628021edc3c3001e0f6c26c890d21ee23421edc3c3001e2a8c1e6cc7512890f0e003800f15350e763ee91b4870f1d941c38768842b3a7447d4039a01a18b464788630612058c37186790d022cbc16f8215174e00e21cdc12912750e1e3ec815d095d0aee0c480ee850344a45c7427d8a32037c31a8a510c7a098c8ef8fb282430bc4090417b8612120431e412b8612058c3718412824309d4620839a81ff1b544b34039975a18f2007c12101fe001c15d80390256063c26a84fb08f214843fd88230fee1d9c3fa8f9b02f609f45828281120623cc58282ed0612058c371827516fa23641ce838711d2083c865884d1cde1ad4007439d930223a41c3c46511f509f60bd84d509f611e429087f70fae1d9c4718c9913ea1d343f9872123d21a5c17686e315dd05ee26a84fb08f214843fb8f510ece05ec58291b9120905ee26a84fb08f214843fb8f510ece1fd43ee8f9b10ea238c4fe815d0db628047ad87ff11b60e5408186cd0be20fb40bd827d194e111a13ec3350666176a0bdc123086e18f406083c2825727dc0c788ff04fa2c1201cc4d5000e03fc0bd82bb201e0f3427c8121025600e449d84d514ea001c24884fb0a4227a42f283db027e1fdc3dd851b02520e1c24f8e18870f2e6c0478b3314d900e600384d501fe0aec0bd900f09f20f34095849109f614843fd88230fea1f74090827503ce00e44a7894907b60fac48d8c7d1256213465a89808073135427d85210fea079c21a816105da381413a830309f2057c5ab8129057a0e1c865820f0072135427d85210fea1f74371838f073a0e1436683e907d6133c387884d13390e76552886d0e6e266a1c3c4d516ae0af427d85210fea3d3c5988ae70252057c3fb87d70fba227451c83eb10da1b0c1ed85e50fa61aac1c283870cbe0e744ed443589f61354491815f16ae0af44fa83eb0fa60e144f941e784ea44ea095c4910a36191c25b8721185a1fcc2a4853f0c62127c5768f2d027e079c5ff8e2702562c1a1e6c00701fe05ec15d900f09220584176812109aa252c21a850114e2148418182750fea3d3c4cf8cf1146a432c408803882f70aec090900f000e03fc24b847909aa13ec29087f71ea22f343dd817b0c26160449183cd05662d5a2c0c51b0e6211e48dc8ac90bca17c45998f29011e2e6c24f43cd93fa2e2c4fd417b89aa13ec23c85210fee3d443dd87f51e9e0bac0b08e050be20e141e6914702be2d5c5738b31057a44bc06086cd0c6a083c1f5826323be078c60e817b2372292455b417b82f627d224bc94b13ee2afc28091b910721efc44042bb8576063c0908dc9092e160426a84fb08f214843fb87bb14ae27646248a5e892f372415d80ff09aa125c39082f309f23e542fc84b7116e1cd452644979b92048426a84fb08f214843fb8f510be211e427d83cd0ff910d627c82f30e4212dc57a8f950ad62a9c4a58501169a29c43fa87351e9e402451a42bb824213540038a5b09f611e429087f70ece1fe44764281a4461c844748863201a23ec30c83cd1806030431e8e0311c107b636a87b8824304840f682bb031e001c0588b9b24f203fc53884d509f6148405881610dc6079c183896d1eba404c14085d9162a125a15dc12103da03fc807830902c61b8c00382bb0827082406f84350c790aee0038491057603fc80782e909aa20a43e28a7109f614843fa8f9b131a06cc48c86930366146418482e90dc6001c28d863d01ae03a42c08f691b02386471182d30dea127c20982949233048c31e8a751442) (ReplayFast.packedGroup 6 0x82c2cb8918931f47a41f883aa84cf3f5c1c48266930f0c5c3da42bb80260c4c6fe807d05750c36174916b0416180c0f380b51776361c5ca851906120c344bc854b228224643da836d130d25ce0968dfc92af146437181631fae0e2c434c389063e25e4190886892ab17ec339490d89ea182c2eb46018c02079c95882ed016a3dac8b58bbb1b023114347820d06563f842d58491121924c627e89a8924f1ed40778f65031924662a58e4308da0fe43da490d98f23512485c6970fe644143974909a4562e52472c6b50d5e38bc42748e185f245f2468c45d04c1232686f853f1f15213e7f2831f109d05160068009028922de398900c916701747ef8028915b3444942835b1a05224e01d83289097019409e44af801612ba3e1c07900ea006a3d9c7b302ae056466c47b39bda054c68e42b1a3e21a8485e867917390a0e07a904283ff07fc27a8283172a06cc30582f122d6082c05a8f6f1ed61ecc613911b01ca26e2141c7df032d07fe05e8196824304844d041e7815a2e7a090c1e714ba06cc158816305e2048484282830c022cbc4258d8111ca1a3c62081ff07c10a0e52e812103ce0ac41418a730366058c17886e104ea0c045be8c411636381c0ef88ad224e44c40fe41ff8b5a03b40ff87c28243079c1588a5d14e6063c0b183010242224c39748a18b2a0f82158c2b114e510363eb840c9127180469c820d059a4ac43008d81036602b45bc8bfd2022381c0ef903c8563065c52e81e716a22682110c009022d079e4fc8a7311261b741108a5d05da0ac488286850bfe47a427a86e11566079c0c7866b12022aec0ae82e3020e137c2828f67131e1f6c1c1876f1eaa0ec2449c22114ba0bb41588bc1158d19ae5be878f01d2037c89642b193f229cc1108a5d056200e45638a9d031e2404335878f01be2aa45828b69146d19ae11082b1031e240452e8a9d00722b1c55d8b050eca3d243f88ff70c3228dc06f91df134100e6390814305da40341cc863100710ac653981e7929a065c52e81e7156613e40b0822102862b1c13a82ed0dc21c6455d866b146e0bfc87c8b7b2196083c44982b10d72453a449c13902622e4a38cc2fd0d521e5a335c22114ba050c1d1c3a3158d12de2ff8721096e2f0444982c10c621c642c7866a905303648fd47c59fce02aa231c2fd1e9e3d2452791f90182048c8ef8d8308c511ee055885a8747312c554422184422b0a125c47b1dd908864fc8a730496088406f8a5d07462b1c3c78abb1552186c39787c50d5211fc3f98e3f203108861258a5d0746063c4808ac7146e18741108a9d09ea175c2f9864114e60bb43708b7d174e1e3c3e2cabb0e5e11fc3f9849f1e590e8e52e87c5074620a4539489f9f662ff4134455385da454c34b91e917d2220c06f85529107281c95d8b908aa70bb42a94829913a26823e2c24b031e240452e8a3704422a7453984f50612146417681630dc2220a1e6d1e917d217cc41483e1173a16647f143a384962a740c787c48497092c1d18927143627b41e691cf12e50f361e689d6874729cc52e824b129a065c13a82ed158e058427c83a305fe432c87b8abb0e5e30b435c81e51fc50e8e1d18a36849727e41258a728f8b1f1448043a398162aa2125ca5d04962aa41d18196913b13d442688290e1e4afa1d1c94d181628dc41583a28497253452e8a9d1552092c1ee8a3712022e841d1c9a109f209d4176884d03ae2f5c1d1929522f206ec6c6813c842308447c4488384ea38145ea84cf10ea220409b812d07fa47a45f485f310520f845ce8599055122065ea84f50c7a2e9c07485f30761175e17685d68e1f0bb418386950e1d21e628c85f30c0a20a474d886317221bd453d4875a23a222242dc3b106420e2c00d482b905617cc302901d12f21a3c43c482b89ea4afc5c0901f0d2a18e45ec470f8d1e20ac5c88fe3139e0794703455397d20c1c37089cf04ca098c16982d903b6035473e855307e6413c65d870f075520ae27a83a3139e2e3a414c5f30c0a2e3a3fec2df04a60ac23fcc605203d118e17f8462886f440c158403585e613e48df803485970b2c1ebc2d304f2288a1e6cc4b14250e66390839907ad050e25b8721079a050c35a84368fdf1bd488a47c587ba2aa20b9c76f02e51eee1788209045e3dbc18386e31862070441986390c6e2fac25d8e868f730f3c8c847a1819623220d0c97910f1067e0cf81a10f411e8e28286a9236a3e347a1474d8c362eba204c3eb08111cde1f587a31e851cd61c2861b10b51c7628191d88e1318745d746ab85da20aa125c3cf0a16092a349c50d02be1b7460c8ad28cbf139c214430f85d20c3a312c2e711051846181897d0e3a397c35786b50c5a4394339456f8ef615ba2fcc62d171d038e0d98f69210e038c63445f1971e25f226ac4d50691176e9408fef0ce50f7627185e501322c14740839e848f1adc1234283861240344318163210a2fac14183dc8b9f2e3c38f4581a13648922b2c2f10c0e159438044f19902002410482cf19022c8c8c344d58f02165c7da8262895f002407244979bf20b4c86c446582c20bbc5c6429d824635220e1c29d17a500e643180390d8103fe0e18465031e03fa232c3c301fe003c003846503ce25142488a9b255a04a4280815f0a422d5c8f187f5057a1f7454c83eb0d861b341de8a96879b1c8425b8c2d0a7e)) (q (ReplayFast.packedGroup 6 0x23a45a8897a8323035c4958a3913a21ab451d40d781fe035c0c840bd816a182c6c080bc8323146c0c8890b125628e45198a3d09a62dda0c8c191036f2c9480741918a3606440cb40c9925628cc0db8501019106de4e88a33179623a20c8c19114720f54518419185da2c7424885250fea1f74080816109220bb44958a3316ea28847028bd5032228d409486290d9646d20c8c16109a61fdc3eb810109ea26ec04ac3e9080d02461768caa8073024401c8a1f001e063c4748a390a3602543988a3b05ce43ac5198191147a19047fe8a308323058c37183090a3240341338914812b12440c788e909b2146c04a8a3d121a242c27f89d1146641342904095812a274406bc0b50c16179a04aca39031e23a426c82e3012a28d491f87f70ece2f2c0b78a3302021a5c5848a20812b063c47484d9131e28c43df8a32801f003c5174039812a024428d8a1f007228c451d84fd09ae124407f818f11d226a42908a330fee255c53240958122287c0158095146a063c47484d9147a13fc28d923f0fee1f5c06b8a3b05da17fc65d890b0d0a424451940d7831e23a426c8a35247e1fdc28d89a914ca28ca04ac0d7012a28ea06bc51702c6146c37082ed0bfe13d465d890b0d2a1a3c510830104ea1e3c3358c55177e035c50981e70682246204ac5170856063c47484d902ba28f427f86dd110a058c28d86e905ce26a45198313146201545168fd707a2123c1c1852325e6090436687f50fee157433b8f491f361d9c3108f5b0e5a040c4eb83ef13a217743f54091866a0c24048851b0786025452f836b031e02d447684d914ae149c3fb89850562182c5cb923b04620b4c106820b036e29345c7819085630ac40c788ed0a321b8c0b18a610e6243ac4b38ba3201a218c52c81b50ba246f427784cf01b60fd43da80a88563063c47680b507260bc47b5860b172e48ec118820d041606dc72182b112f221621c9c51906121b8c0b18a610e6243ac806826714b10dae52f89d90922295c1ea818f11da13649768a1b0fee1d9c96f821f0eb5025604883c301220cd452b84fd096e29840c788ed1352296404a911f1499025628d8a5b012a25ba19ac09114c6295c17d8627031e3654476430d82a605346de42bb99ce052466d40b9817235ac5ce42498e421fca0dfc3d50c3e13f400c87f50ff61e447cd8823078e092433085a7100d0246048848c812b29943fb40918122025428d82e901fe06fc2d08731016a182c6c08a07131906fe4d5873113b502560c780ff016a14641848039172a0c3436a81b3037e249c15d9007092222c427e852107261fda048c0ff0a320c2428d836b012221d404a8973066a0bb41e6433581b613bc398900d119211ea04ac51910ea1f8c13a818f06121b8c0b1882105da13d470284cb13ba2202048c0db01fe02444b980ab13d9024601c818f12624adc80387e3092222c427e85210fea1fdc3ee87671ea242840b8816f114e27d45588ab7012a02440818f5914021a1c34483349263288c48248b191f62904556436b81fe146c458893106d61cc48f485d9092229b44f48a7514370f5430f826b17310dae28c83090dc6058c806886304ce0daa498c491031e401c4798a6d09fa14843fb876713d22f2c5374821a00e286c95b882115922ab455b8b490a4d2086520893109fa20844d489f49437286c48248b1831e03fc01c851b1492255c24888f311621fdc5328a76916313644b788b10a41299627787671ea23d6c3ff8f591402040404786850bb2222c1d84a49949224145568ab7256e13f45a480189493288c52084fd135229ba520d0eb1549288e47d88e3206623f21cec39d214124c655589311569286e48188fb1042238a475c1bb251d1efe61a8bca8d87146c25284911d7916861848163201a218c4758595041a1682300c3bd0d8511de23b929a887f189c89c43b3876610fa246c6010056063c483851b091a242c47e84d305f63e7447d448d8056063c48382fb0a36241426b872d091a3e7c481448d831e241c4eb88e305ca135c50d88fd11f60fec42387bf091a0c4c47b4a1b89fe1d6243bc61f155d1806300887701fe13f426c851b1216124429087f50fee3d243b387d707f62ae45e589ff1ed6284634290f090ef21dc300448d89fa0f4424644cb8996442a43bc4d910ee0bec7ce48778a361cb407f84fd09b22b3424882e71352148455c87f70ece3d443ff86f1011e17641898a9507a221dc56589d713fe2d947594877862244f44ff460190ee2abc17d84ff01fe13d417686e109b2146c48584910a421fd43fb8f490ece1c145528a6d1fee18042ff8bcb0cd6284243bc02b155e146c43b872d13ae4adc17d84d9155a12446c48b03048121de55784d90e0b0bec7cf8aaa896f1c8425b46a188ee1aa438244b790c613d443b84b70bfe19e435085630ce5284e8a08b9492170bb448540db81b64882503c6d5046127760969000922b4034431859509b2245488e90df13ba1fdc3b38171011e213a4f6c8e510c62e743188665109e1a4453d49dd89b2148448e84fd1489245623c848f06262902487c91507aa243a4c7c5190dc6058c4c749db816a0ba4431900d0b2a42f24ebc2e90c064c3c8b58673041a163432249ab9ed602d43058d8113ae1a541769153007214641848b8513562e724ebc0b5188926ae05a860b05da2d6c0df8b97217a) (q (ReplayFast.packedGroup 6 0x3fc09580190a361cc41348aa701be18f44318ff30646103624883c59b5a3b9c1dc8f008647006428d812b0e6209a4158c88f093d09a606f863d10c6403431b8305000e25e409a812f01560a2c191854a825703fc15882ed0032037c28d84f502561cbc48585d7154e1bf4575849f0be636b470383c31e0104ae15882ed0032037c18291530c7a04ac134869723d22fa44418879173a32442a983c5113d09a61588019031e09a41e6c4f5257e2e0434a868f1c0e2e44206426981be18f417691530a320c1437a86050be6120c31c8b9d1d361674648826905a60f32241c2ed22a61bd430285f301be18f41f08279079a11de057803101dd10365ce83ef8b3a20521e8c06501710f36808829085630bb400c851b000e20ac27a872f1216175c37e85f31c0e124406f851b0e5e1e3c1588dad1e0229b41e1c3bb07723cb42cb8ee685630c1406f800721e604bc09a80ab0516152c28d84a500f203ba145c20f1ee5099e2b788e083ff2d84671411391aa25845e58928817b31840cb4019817a006400780390225056e1758b1c8227044c07f815b15ce405459292a282b703fc4a884d7247e1fdc3b387d702b6180c0ff894916da233c3ff808f1d0907fe26b847909f626a41f588cf236e2f8a0adc0ff0a36248c13682e509f61d644a4411381fe0bb45e091050d2e044c17c8ae7117a134c3bc8ab9108e3fda089c94912a6134c5ee40bd8032003c01c8113017a056c80a8ae7247e254446787f705ce1d9c7a8816f02e21bc43778101011e17643428bc31235056e23c80ff18c22f8c951810115ce48fc4a889490fee1f5c20440bd822600e428d8197017a03fa089c019001e00e4089900f02b603fc59292a315cd056e07f815b164a0ac20add23f0fee3d444a789230e9e2542089c0390a36065c08980190856003c01c81ff05f210ac28d872f0fe6127c24884f90bae0bb427d802b02522b9c45e8b1d016617cc71384a90eea3d3c08081091ac630b43b087630e8a1fd40ad801f0aee36b42208c9d0a4907fe28d872f0fe6099c4e141138072146c0898196836f248c4a48bcb119d044e01c8019001e044c0db80ff05da12441818b1d05f210ac57381290952244c3529135259e3f8a0dbc03900320bb400780ff085604fc28d8b25163a02cc248849f02020be427d8ae7025222f42548d3d0eea3d3c48987630e8a1fd40ad84410a4a007c1ac858720720f5453a411385da06dc24880ff163a040408984d31291044e27d8521129e248c4a487f707d61f5c5a086850226325a0dbcb2501fd043e08786270c3e258a087c95f0c3a256a00cc01901fd03867d08eac803306dc00c810f001e14040ff88ff09b2038455f82e70eb22ac455382f9019619d4189847681c30bb45e080e1158107fe17c8b25156249e42698c8b0ce906fe6748670836f0064087800f007206fc0ff828b007206da145c28b2546146c39682f90a02124436286750fea032c7a483c7155e1d2c30c930e83ff0be4280851b12160a2c26984910d8a19d493e87f50fee032c0918f490ece2abc38386a5168a23ec0ff8399979627ca145caa518962ae20dfc019021e003c01c83990a2a0a2c59281bf0c0602d46c383c3177625e438f8631109e1a440d041bfa02a124428a82f90a0219d4290927d01961fd43fb812311f62ab44f987910ece3d44500820714da2d940df428b87320f34145900e879b4a8c17c85010d4e0f1e5568aa5204227ca1e1c2cd058245aa00cc10f001e00e400c894a87270bb45e043478c8a1634339428b8a2a1b8c1758b1d016605846c3860322d62e545dd899312f20b341458683177e18c438f4019868e254428d8197164a252434582eb0922135c58e8b750202006420687f686d70b945ba875886d3136426988d2868f17fc8f483991292254c24184d3148e0e644a98627128d0cd680487730ece2d943ca430189ae2182158c4d709a62582136cb25032d091e2f182e50e11079e30592f4837f09d41234191a0120f548f5410f8072003c087900e8227176450d8946821f06fc089810f01fe02f455e8abf06d22a9a087c19105d6001c58e80b117360be495184910cea032c38282eb155e043c536419185d6001c58e80b104d9044e0df811313ee2d4c55e411382260be40038b252546124433a80cb15562ab435689f28227044c280849103ce2aac437819083cf044c28081e70fea1b1429283d51549079e17c85011e9e3d24804818317f62abc09184b114d906fe4a581bf0a36001c5928731129e4a8c0f38bf712a6402c49d41bf85d6001c58e80b3037e09b63058d81188906fe0df8267929e09ac49141bf800e044c0df81e7929e0f544a341bf8166124429287fb1046253c4a489470c3e06fc33080c10b4e246c4dc89428323006455a413987d604a424284d30a02057c1ea851f0b861fd43fb82bd1e9e1f7439e86011661003e0078a1e81af169c77b40c98b4a14f2007c03901ae146c495800f0922032451d870b0fee28843b387d71ea206444748f3f0ffe28047ac8f5b1466023c2ec8685020213bc53283131fca311c6568389063e216c638813914f647f41a3884e832328ec1758b1d164a0404519868b081503264958501001e146c17681ff0bfe44148f48685146603243628b1d0fee040413640d781fe064428d80d716da065a06bc0d7147628840c88a3321d6) (ReplayFast.packedGroup 6 0x1a3c1078b911866037413143018a360064158882b0e610aee2b385b88563146c39742958156010a145c53f0a821fe20dcc30704ea271470281d7109a40f41078ad124cd04be345812e831b17841cf418b80e60764034414195ee107c149413593c203ba099c3591dbd04be26b8743204504ae25a919281a7037c18290f3026a04bc2a580ab0515033e18682ba8177054c6f44041954a186c55c4007800e03fa016ceb3239a365a003c01901be00b4069804104ea033c05d812b191e191c003842b060a11e40c58ebd02660504713842b1e66182421e907d1dcd04ce4b980df026602ac14583211cdd062e02080070856146c44740d38372428a020c00709f610ac248818f0256033c04889170a421fd43ee851b093e006406f89c3005a09d405d8c8f0c8e0c1402080d32146050611c8fa5054e03b40f28d6315ee4404066833f1e61034e35280df024606e47f9886d078a26ca020c0070256006406f8305028204b40998524805b033c0958091003202ec0c780df191e001c215817d02c608e428d86bf005a4a3414a84910946015426a8f011e6636b40c68ee7078a062c64880d320fe1eb40208b4f01da3d9402b8f2301fa01f42d683ab109d00b621586bf09f6146c24f8491122e36b46418c871e023ccc29087f5005a0f141e183b506a21f4c03284391c4d0506215860920fa050214ac9711c5e22545ae412b825603fa0e9ce19087a3b420d2d15505a6083c6008e828257006406f80070856146c0678019005e04ac39640419b5a347c0208ee7078a4c1c2c3833a819f006406f818f019d05ee75e81a51d9d033e00c83cd02f6001c21580cf0c7a12a485186bf0282063418980fe831b10ac28d8538828310ac28d849f0922074a067c019079a05ec003842b0372063406786e3201a218c31b86390d821a4407f842b0d8219fc5e78c910316146c182816309de2eac44580f521da249a067c0ff031a001c215801902f6146c1e681b90d7e4a3418282b1031605f40b184ef111e0a5423c8c890952033c1c490cb099e45b41fa8140819f36b47998ee7078a161c0678e9703b60c7c1f0429588f23af2140c5af0b6a0f820c6c019060a001c215817b0a360f340dc82b11922048c24f8491031a4044806886307a211c431c86a5179e1fd436087dd0cf221b48068c8918360a441768f8b1e523c041e292ff15c106e60eb8865026604b410781b9003506361e680070856124428d849f1912006418282b1183603fc1e680070856124428d849f003213ec1f789170a42124428d849f09520f14016417b831e006406f818d0c7a0f344318019201a18dc003842b02f618e43718c1b060a3ecc12f82c5041e0a0418080fe85030a543b68280852b2f3c20c86c0831b006406f80ff00320c1414a8007085612a429183cd0a360c8c1e3818d058a099471f83130a73124425181d39c4e3b9c21e8f32831b37f421583050646063425f84b30952058c0e98275219614e42b6860e8a7311ec7f281e301da01a20e9c42b0a36074c169825f22aa0164189849109463e920e9c1d3063e2fca0e9c4bf03a63f942139132878f13ec215851b093e12441e283c6852b03fc00c8305052a0b1412f806322aa04b4292c0ab0516149214ac019000e10ac1e68523060213bc191830502c614e413a8133025a432c23d80ab03a6458c18980ef0f060a5229cc019000e10ac1e6830106460c146488bad05624ad48b8801b00c6098c7bf842717e50c06191830502c6146c24f849106023224099812d16f602ac107852581de00c47374523879a001c21580190a361fcc24f849101fe0fbe3f982ed0dc210ac18284f50dfe1bf42f984a90d1e381c77383a50a460634713843d1e661c4c1f7452382c641ba1e6c3cd01fd05ee169827502f511c6238891d121e14921e6c0190a361cbc1e6885089f339ec27c864d0ca23c6a27ccf250cae3c721e6c1890032146c398872f09f2154c003842b0032146c398872f09f2227418282b11922063c1769011180a0f3227cc01901be13e228fc4f504ea1c3c90b44f98032001c215851b0e5e18f439884f505da0c1427c869723d22fa4465921710f214e425844f98a361cbc31e873105da0c140c78323079a0c0413a87ee837306e49078c6889630b4c13c8b9104c1123637186e10e5112060ed85af0401103626a8ed08603324490a82b185a61202134c3f102c613bc43489ba805b1fdc3b38a8111ea2f2c4f5400781fe006400380df0a36063c05d802d005e0c04095872d154e13f447f8491256e14843fb876702e2023c07782691b5a3c041e2805b091909a61bd84a28257037c28c827d164218d4528863d05a60b1413188250b3a3f24148402f85da17fc88286950d1e2d2c4e782630cda164c703402d81be0c14879878f026a04bc055828b01de152c03b802f005a31a48aa400781fe04ac134800700320ac420684a981be0c1483e881504be3e047bf859708b9103628d873101be1034553448d954e0f0c1a8432381be0c140b1820905d230fc05a8bd112410ac609580070a360ac20e9c81d2365001e28d87310032037c182817d0472001c879878f026a04bc055828b0a960c8c763848d08c23e4c2488dad1ac63ccc74b807f0096162484181d2891b146c3988ff5062e12441e28a888647001c28d832289070824174884886470c5c19084a484d3)))) (q (q (ReplayFast.packedGroup 6 0x1f7c1048fc506d113d63ef810b2081099e0af826689df38bc1d844cb8b260ab225bc057027912c62d98954894b3d1c267447981d6033221ec0af1d8d044e17386db025205741f5810721424bc43b28f4f0fba1c740898b3087a3251c1ee892287270fd4902430d8f423eec4704215911e12a206dc0df0c7a21e406d812d087904d605a860b05e23dba08ec4fb01fe11e409a8007042a0a1418684d70a421fdc7a88393016624cc0948b5715ce478c52682f70566003c06086ef0c6a099408e8c7e872704d423c84fb061a135c29087f71ea210ac10a8285000e03fc28d839316ae0acc37788ed14ca31fa1c9c28501fe146c4668c0d14ca1292186c215050a001c5304215826a001c49990f714c504d601c8007026a09f4526413581fe00e409a821508f213ec26b85210fee3d443fa8f490dd2001c28d86a30e5a1bc42ec866f0c321fc4531421581fe00e409a800701be063c5318a6111da27642ff896f09b20b8c3fa87f71e921d9c3f881710c32023c10a8814860b2ed43ad428581fe0e4c07f851b050a065a09ac0df060a30fc10480b5172a0f4446b8633026a097a087c10f061a24ba255c43f10ed12a627780d9016a3dec4b3862504520fd4633916d1fb1129649a8939196e24da107c20f14bd123651e8acb20922aba241ca3d01962aba23dc70d08cd11c62e08f0a87a3180c5ca83d1016a404a1f7c4ab07dd11963718307079a30c43dd86cf0bb2181c16580011eb910f6277885a887313bc23d424b8a06092a20cc2d30b01102626e840887df142c405418b81ba062a1ebc4df21210e4e1c984b68343150c0d043d192122bda1e6c0ad09050f1e426863e87870c1c40843b584b63e0a1b5c6e10ded0da6787811a867f0b3485b40b782ca02da168c2c905a10c8e5da81ee861b043c49642b185620bb66a6821d1a850ac673688131d6d0a2e2f48982850b0bcc5e0426d85fa0be451e424d84ca079422e42499e9e3d2429d42158cda43ec077420f94ae2b5453141b9842a2a5a0d2ce211dfe10c476d4145828a4b6c7d580be82ff00dc6234141899a132a097c5d900020eaa089c17f02130ef422040d58d1623f205ec40f0755029e02e91a2813710740a0404180822ad2017c6e3060e30c417480b50136400c5c64007805e001c3718019060e30c407f82ed08ca026e1748209016a0364241823320a20ac400d400781fe00bc1748019041245ac28d8007005e02f4017801901fe02d480182e9041208b40388b7b0466176404d851b121a14042488a77025e29ba04dc0ff0032001c0178209016a3da448d402f81fe124408980a70e161fdc7a887d709ae00bc04d801905da2c940ad810101aa0424345840925c227a442a89f6821318d417581610e161fd47a78a6f10aa3814558820f166230740608a0481ab27fc5f68ab8814f00bc089809b00320bb41758b2502b6029c26992a317822ae2053c1010a0214843fa87f70fba1f5c0538a77159a2adc42a8abf02523d9c365886c814f040417581610dc22f04882828b14f22ae4342868f050a0bfc87c8f6701aa0aa435c8ac0805f044c00c82fd005e135c385927d0cea22e43fb812301821a947a882ed186e2c940ad80a70212006c0dc89e914de1a2c5f0402f822643dc089809b00320bb40b082eb164a00bc26992a314de2ac43709105051643e417f82750d1e069406a402f82b6042461b82fd003249f433a88b90246030435280a7003600bc0dcc2ff03c61822017c02f14ed06de0f2860882270bb45928113000e248c1b589488227044c04d8007003225440ad80d9005e037460e4113822606dc04d80070a3606e412489508373242c4b24113836e001c4a9800706d2026c1c9811312ba1d9c27e9024836f001c0db87030a36242c4a841b789fe0da429087f70ece06da04dc09b01fd069635c8fe2833304fc6fe41698cb6202204dc51b000e09b40dc801901b2001c28d809b032e05841758c3701662c7460e81e301ba09d428d824d04c6129424880550d86358c6d68e9700fe05a40d285c11e4615fc26a83c5033106960f180dd04c6213403985951ffd05a617f90cb01b2402c71c863b0d721ff204dc1b90136124428d849f1912001c09f801901b2065c1758b1d183a037405984f7049a0cfc1918169060e0a2c0d2830c867f037419f409b8032036428d8007032e0bac58e8c1d0166026c415801901ba001c0b4807301dd05a6248891b0a022ea429087f71ea2498204dc4910032036428d8007032e0bac58e8c1d01ba02cc0b481b907220ed403981d91372098c25286c31f023dfc4468d631b5a347c74b8f3300fe007c2c486df2612026a1dac01901b2146c003819705d62c7460e80dd016606e4191c51b049a129436185c11e46246c4c884d3132a19445c189a6860303643e180ef01ba0c5c00d41b983722c94176c51b000e065a06cc20f01b20e2c051808c856303741eb41b98602001c00c82b1060e0bb413a8323113a075c426903d1aea318c8e191790df606e2191c51b0e620bb400c851f05610bb600c82b10602001c28d813f06461cc418382ed0516065c0b08c37016622bc5c88bd1041e095461989b9067f13540c5432380320ac428d8301000e1cc4183848d09ea0a2c0cb8c3701660c340d280d901ba09447b841a5816630dc09f81a500b203ba186c16105da0c1c258921705be) (ReplayFast.packedGroup 6 0x303c40f8a6081bf001c56281730166143c42f826922461cac35b8a76816702cc1428007158a05cc24c84e90a1e14cc134872b000e2b140b9849909d229dc287853304d21b8c86986b70606037c23491e709920fe41a18341015629841d88275103e4182142c007158a05cc24c850f016613a4299819312a22adc48282691592048c1428acd14ee2ab418181730d6e434c08384df04d2142c1da81830ee61d9c53089a5179605bc4fe82e1078d02ce0038905156e041c5628173093209a45648aa101662ab41e7848b1bbd0e1e04687c28167046c55b8905000e122c5628173093209a40c9895114ee2ab455084df15920f3c3f080b318ae314c7af8a3a82e7001c562839f157e0c244a88507025205cc24d8ab7070e06544828a7709be041c4be81d50d4a0acc1ce439f861225441d08abe870f001c2988ac482e7001c5628273157e09a45648387156e11fc0b98153134a01ec6878313073e2a821e1c3f5109505ce0038387156e2afc0b98ac509ce065448285110a660f0c27183d586262a821e1c5070dc60ed445e877314c229dc3b38275134a0c0c0b692c102de01ec04789fd05c2467c58d88eb03be400c3488bbe876b0acc17c816f076a29da1c3c007158a06544828abf0a0e05cc288826909be041c1c3853314ee075415982f921420ed651d87651e9e0f0c4d24387800e2afc23a890502522b2456284e90a5e2a841c38e19073f0f3c5564387820e137c23a83ff0a0e05f409f8c6312fa40443528b890f2e0e1c159816e82e72ab4566830912a204a41348111159102ce5508ac9079e27f495b80b30c26026462f839f1df215443e0840102e509a60038ac504e609a4566831115590e8e5a5845d04c90e8687b8acc8623312c51d8a77060b298464f89a484d3001c1348ac50a2206543928891120a14cc6a58a3b09322adc17c8abf09be041c0ea4269800e2ab456284e909da139c5508905156e0c244a88311157e09a456688911476041c17c83048623001c5628311159a1c941b4d00b14ed0c460038ac509da241418489510932139c55b84bb097212cc25a8aad18962b4c51d87652142298495b8f5f14ed0c26003819315890c160038ac509ce2adc26881d58f2e1b2c0ea42f3800e065456242ef825230e2120c007158a13a4273915f09da24145508353064e39047f79281006208c44fe80991abe32fc1b2824084d3001c562826904e7064c4a8426987d6141436e815f05fa129c26d42419c823562107c6e50dce0f820dec3071cd106462b4827282730b046df411d89ca02648dc85e9070a20dc3de83a081ff141c804838506620f2c0658fbc81e703cc8888af90da23cf2079c6850d962be436b8f2081bf145423d40db93121a2c4c540d3800e28dc1d1894c81672b244fe85e5154100e6283815f0db6137439b40358bc617844f8402b88e61022007c43f01b5001e003802b001e03fc01c80df006a11dc0694035823a296a015ca5f0166003c0158bb1149900ae015803509b2295c52d83d50c361a8201ac03514c502ce499802b09b200d4107402b805623b201cd00f0057001c01a802b0272064409c80070072298426b803514c613fc01580b3001e14843fa87f71e9e3d247a881bd13b21a8c3a7824114be176408e818f0626296c623893307e203cc17741bd806a00ac27b84f5149904e6003803914c2135c01a8a63005602cc0078a59090a04e44ec86a3048217640c7893314ae06f41824139806a00ac27b813905fe29320c8c48f0626294a01cc0070072134c52c80350056064428d872f04d100e600380350056063c4998a6318ea296c01c820e85df003c8fc887b0e0e29c40918fb522410a1664d861b155909a60598af5084e2c5210ac0411935079610482ff11522d2c10482ff11523e1c0f287e71ca208ba09cc96d00e20da201cc1910429003e01c800e81b728e430d8a3080333f1c336400f801e0064499400f801e006409c80db09ae09a206dc0190272036c26c826985f20064353803514cd036e13480db18960064477426981b6006401a88f081b7036c00c8138842b02cc2ff82f3162a4414613803b23e235fc6dc8867168904e66258a5681b703fc01a80db042a04e20c8c0b3032108560598acd032317fc58a831318f63f9209cc2f9006a2ae42698485093a2aba06dc035159612ac557848d07aa0fba01ac007006a036c01c86350a32294418480ff023a037c06c881514b618f42a5843d1f65036e01a811d01b600d452d88551499036e06d800e821738e423340db81b624cc53084d709220be433a80cb14ad036e1428035800e064428d8a5f006a24cc06d8a6109ae03fc06c818f14ae23b427e83110a4e26a44ec87f714b209a410a40db806a24cc52f8191031e23b407f813513b2295c1ea92ed0fee1d9c26c92df011e2f2c52c80db149900d652f81910a36140401a8a6109ae03fc52b83110a4e27643fb8f51149a042c47689a91eb23dec52c8685058612a418f83131496128a085c3070dc613dc0858368806b05f452f81910a3600d40cb4127824e031c0c0403594ae0f5497687f51e9e29342808307006a296c35b8a7d130900d607f80b3162a04d401a8a57149a036409c8a591bfe28344c24191801e00e400c8a5f126612440c88a5682170c1c27b80b305de1f7c501896d04123dbc085917b04be0ed48d4436985de)) (q (ReplayFast.packedGroup 6 0x2d441758b9b182a381447586910105038e1ff830d06d202e400387310166063c45b830521d60f8c4b981150f6a18f41ff8369061a063c18280b9000e02cc39890eb07c625cc45b81150f6a218c35a817d20160f5423f839f060609d41528e6f025a01ec07684a31d72038c75e83c51b5a3a5c188826b057d04b6182839f000e02cc8cf8311030e178c1d1887f01b2054c86f8d2a822b14640b186e300ee071408a82970e7637c42e8841081730da41ff8143076a0c0c13a830d02b6399c0c78485060a02e43868665226a04b487583e303da10e40c383a281730ffc1b4827502b630ec1ea847f04fa0a7428c818f061a399c0b18143076a0c0c3718b9d11121ad423d8bbf0622061c1d18e2f0cda0bbc05c85b70742128c1988ca31dc23b8c11f821b137d061e18889b10609056e18683ff06060da413a815b053a18d40e1415b878e0ffc1818369061a0be40ad900b21a61adc17786190cca44d47f1850b0196048c0e681870eee1e4c1278205040e34e4188415b878e0ffc186836902860ed418183d502520bbc1e383d50a0e23843b987751ea21d140ad91b504960f8c1d0807b0b6e2d54188831323720e8a0adc6a50d9644d47f18f5903ba0c148328b5102b60c4437983a2891346d412583e3074201ec2db8cb916aa2d7c33983130c29070e4c08855238a318c16282d903851216431900d0bf211ee2d981bb040641c4075863c838709d431a81d71302213442a81c304c608dc89444778b6e080221fc5670ada19ca0cfc2e905be2fbc64980ad0585060e2f0887e800b0b9c7df887f18ba20bc0128f4f033e060c0028184887b2d6475786530cb63cd20e4c1c918250b0e161901a881b450497a440186fa40b20dbc2ff0d7206da090c5070252228a003c00702410dce003837287ff001c53943ef800e239a1efc00707bd0f9e00383e687cb001c1f243e3800e2aca1eac00715750f1e003894c876b001c56243a3800e2a721d0c007151d0e7e0038ac286d3001c52e4311800e27e2186c00713410c16003890085e7001c1f142ef800e2aa214ec007146d0a160038ac684e70bf428681a910821dcc38381830d4a0a72134c49b22bd03fe104924f1edd035e392900a8167001c5628273000e2b1406b80ff157e125455b82f3032a241426f810701662a4c1428ac90b4e09a43958acd14ee0bbc3b2816d134a29840478d81248a09d458d8a3b1c8e451430e906d1e750bbe1348acd050a2b2453b850d05dd0bce0038ac501ae03fc55f8285159209a45668495156e27f40c9819512a224142868bcb14ee1d94177cf49166a0c1451d4285800e2b1406b8531000e2b141398007155a2b1406b80ff157e125455b80b305e624141778bcb13fa284c1424309801600241e680e485df09a4566850914ee1d947a790091476118c4d24285800e2b1406b80ff157e125405985da84d3001c56280d70a6203fc1b48abe81ff001c562827301662a4c97e8aad000e04a407f8ac90a0e035c5628285159a1c94448826914761f943bd88e0850b035c2378fb705dd03fe07f8aac84d3001c2378ac5088e1a943548acd12fa29da07fc0d7025210ac0598a9306620f4c07f85370692165c1348e1e81ff001c0598a9307a6035c1428ac481af02cc54980d7157e2ab4198830912a203fc56483d3061a04a476885371c3103fe003830912a22b1407f8aa1110e2b3417e80d7157e2ab40598a93066222f418681290eea1d1461c40ff8612254406b8abf01662a4c5568331079603fc51d840d061b02cc2498a92850b14c476e4269800e2b1430f8a3b0a6209a2120c6b70215035e0598a930926035a11ad0ff0461035e0038241156e0fc456284e7032a24140c989510a1e02cc5498235011e03a401b805501ae0c7c1d390ed155a3f9c6298b6b01560f4c1dd80cb061a2b2463b862f1475035e0038ac510be0fc42878a9315420ca427185670ae23d4c080816d0eca2b4c566872515920f6406b4235800e090455b83f1158a143c0598a9310be015411a803b155a0a141948311061a0e7c233869d01ea0d3421c8fb107550e7e0038ac5032625443528979159a1cac6258b2d147629dc06082ff0d721ac41d1430d800e2b14287830d204d0c460038ac50a1e15342a38389109e3f5c62983d30bde2b22186cc7114ed0a162b68575050908d60038241156e2b147a98195120a29842b880b310be01540c989510a1e2a4c556830d18a63564211831115423f341948099001627f41c7877105d2173411a4311800e02cc5498ac5032625441208ab710be3d4c530830d18a61a4402a83f10a1e0eac427831115921cac2d386b31dee164434e4311800e2b143928acd189628ec53b8c9f20262bdc142430d800e2b141e98ac90e4a0c445664241800e02cc5498ac50a1e06541ff8489120a041c1208055073e0c34556439f81da390401b83a706563f9c2b390431bd6377c1b28cd4861b02cc549824100aa450414285d925020e940008c6d1bbe34dc6e38dcf07a608645648b9513f90a16158823113f909a60038ac50c32186c5b78acc82e7142c18640df8d6635f2059c007158a0654556800701be048c562819312a209a456480b302222b32059c0b307aa001c0b98ac5016629dc35b869d06820cbc86983030dc6064c4a880df024624141348ac9079e0e141ee87e1098627f451d80c109e2) (q (ReplayFast.packedGroup 6 0x6a4529877301920c7c5449009145a29a40ec86b71fe103262448a930742117454a849711ee294c3928a91150e123c7e689b118ba21fc4f7808f0202093a017c3a108c62a24281845d152a0e84534802f072210ac24b88f709122a4c272851102fa11fc094811315160324516817320120be43928773061a294c60b8767020218b458285f1038227ba064ca8908ba2a541d0802f092e23dc4488a9107ba27bc0468a52805f2a1c01780c90ee5049e472897c8193125c47b848915260b9c272876702e2023c8508a8b1ea20e84274845d152a28042ec831f01921c941d883890be229a2064c49711ee122454982e70ece13940b8808f02de04047a88a010bb23d643428a5315221e9c4f78bc3132d00be1d0802f0252118a062c489092e1192017c49709121194543849f15120e8422e8a95005e22440c98a2d2012250a017ca8708fe2a24281848915260e8422e8a950a22226424b88f71522056c4a1925f117a2cc40938a53145a0ae417b80c5005e27bc3d385e3105e20dc62e887f10460094081873f08f61f74281844708860efc19983b9077a0fb432e85c90191127e1d084e909122a4c22e8a950a22125c47b88871522294c0ad89430a66497c45e8b31145a0bdc0608a69005e27bc2f18c5d011e0c7c0ec871f11123a6c35a881d109d122652983a108ba2a54355830314d1118e0c9894288bb29a41d0849711ee056c4a1845d1526118c546827308c9118e0ad90f7128511760ad894309120e8423187271522117424f8a8688bb0e8423187271522143c0ad894305fa125c47b8a890c3646046258f4d1936210451680c102461d9c17f813513de2f2c54584951a9245dc18f86b90d623ed422e825e88c70e84287849711ee128c24a8a8b094e1d444f78bcb0eca056c2318942894f0e840ad89430a1e128c24a8a8b09d6125c47b84a7165627bc5e5876508c73d3c5278463145a032c544446382b6250c2868463132d129e5438a91093f2a240ad894305fa125c47b87e10e6a0f7451680c1093d128e1d084eb0a65127e00a89ee893b38e48f34497832a0e82248c3f121fd123e54385e11525123639285110c21122687b8a8c82ff0c94195817f12e9121e25a92f6890b064c003447b8d4a14c438d446591ee2a2c8758a9285df196c79c42b586524c541934247863207620e0c5fd03821a6487441d98e1a4a345c840c389ca091c061418d8e4e272207fc0611ad5023615a802f08ca0c1c1e686e318621b3c7d386370c1a082412f82e9011a067c0ec88d9079a1b8c1838c310d9e082412f8465005e0ba415a808d033e07644cc8465016606341e686e3060e30c4367820904be119401782e9056a02340cf81d91f4e03fc0478c65136d06361e686e3060e30c4367820904be119401782e9056a02340cf83fb03b23e9c07f808f05de139423d87ff0ed61ef40c6899488f700bc10486e3060e119417482b5079a30c4367808d033e097c0ec899885df1194059419f9902067a16bc08b05bd0a761838b9111a104ce14e82d702660bbc682414386fe050c326864b1d61116e10191a503f510e6094893c886f150c993421184be084413144119d7e192c76043ff89d6001a1fdc2ff23110f8e17f843687470e8c19443d58b0a415a1e3d07b02ae05446da43b59efa23b21d1c03b1ea50e7e2d690e4872b0e5470a814d1a090e560a8815919bd0da63028ea2849f0ba4118849704590016173824f0009030e30e91c91936452c0618840800b143436e84e30bc20b9c3a68004862338ac69181471bed0c3654688f70a0e04a4978409d813a1f2a182c5d107610bbe16b83571a310bae68b83b919990b5e14e813306c20d54683413386ca0d8c09942bf971e0aa214ec8ad250a0d9c1ae8ed2852f032c47441ed83da003c5654285923625ec4cd8c4b134d09f620f828284d70c0c2e7426998c6422a127c50d1eed092e09488fe841723644ce8207a1d602ca102c2691f9907fe2b88d5a83db003c2558a3c82e72a445438a2d151205cc4a141c585b2121a0e1d197064e200465d408d84160284046838d215506ee7a1868b106a1f641eb418f89d621f20c3c3950e79058676492591d85056e0c983a082873b2c32c8f12826f116c35e84ce800b05742f08004825b42e48d34115822a36ec0a98ce4822b05340a48cd681c707fc0ac8157199d034e094893e81730b5c038828c8107020c14283ff06d209d4186800701661cb405c811507aa04b4071839f031e0c1409b882f1e92398c06987f0826f3d643d3868516360c42096c3ff01060a14003872d01720c3408a83d506d209d405981230292260414e8ff71082063c3b38f5b060904565d88115053a2da417740e386d20f5457180e305dd045600380b3031e04dc3c7830501d63d6c08080ce81c7001c35484890e8a210c3f883fb01a7186450c829c81730f1c041828506d20c341ff8c9f01a5020e1ff836904ea0c34181800701721cc41cf900b07aa11fc07183c70252020c7f486af0d6a0bbc0a182a7025a318c03d84a30229050e0eb82a5053a187c719412da33e0c440968c0b053904b68e281fb0376117208ac2751e5a389c30f82a5053a098c8e28237058a44a422e4083800e1cc480583d508fe0e7c0598083093e0f8c642868b1e6204545a882eb062238142f185d323663ca208ad0eb0609020e0cb827502c2) (ReplayFast.packedGroup 6 0xdb42cf827100ce111414381cb044e3f14052811682ef01c42ba803d10e62c8c7da816b0102075c0aa8b0102ee0654876845916850656040859f04e203ba0bbc0710aea00f44398b231f6a05ac04081d702aa0964129859f04e2019c09dc07102b603bc7d7813b05be005c113817682ab0db4591859f04e2019c336808320aa068c299819502b603bc05b801701ee02fc8d480150e5503de1d381b4816f006c055813b010a0cb47228444810300f404080830d9e02042ba803d10e6019c5918fb506da096c0aa866d04a202dc8af91370b3e0f841a882571d2a3f7482a81a30a66065407b8ff10e55079e21e8eaf03ce104207bc461083603dc08d41558b3e393405b915f0102094412b8071007a2c8c2ba859f023e1b3c07b81cb045217da07bc277050e472a040c0b722be01c401e8b230b3e15d47d08081010e03dc1d2815508ae07fc28b85c5099e30f40e541ff816e0204071803d1f6a0db42cf8271088a04640c4c195010505562cf8e4c81ef15d47da80b722be0204043836d0b3e39347d0859f01d203ce0958c470762119c1c490b4810f13a404140819f42167c04081311c99020601e8b23016e3e840ff80f70532380c8af80711f6a0db403388730036021c658808115e20a24079411f88b2117c1d5408181022f8c11290a709d2261c0cb40f7807a15d403880f515a2021c6588287023e072a05bc071007a2c8c7da836d10e6083405b842701ee062456840f7816e00f45918fb506da15d42cf827110e608bc12d825704a20a1c0e586cf050e03dc112866d02aa052a117c06700e200f4591820d016e109c7da836d10e606240ad80e48313167c03383510112115c07940b79f6a0db42cf8271088a01c401e8b230b3e09c47da836d062607fc0c4820d00ce21cc4f38969045e03f4071842904b60944041835105be068c05b8289099e1734336843d14bd08be591806700361d8404483f121a108362cf82711f6a0db421284e709e611140c4819683ff095c14f8fa083cf3abc32786551d89068e2cf8067034506d604183510a1e3f9a0c9c07700e6006a0c8c6cf04c504d6006801300f902b66e190f4802b005405682f107fe001c29890930df900560da80ad032211ac0039183145604d4320860b25ea03ac0768193002a26e46c081f9005e297c27c843d04763aba0c8c1b51ed602b4305857101da04e4018812b172e001c0c8852b01d6079c4c68d811499079e16990310556497419f41b5800e064c05680eb145606d400ac015131906d600380ad05e206d200ac0150509064600380ad05e21d440c881b580ee01ec0ff4191800e0ffc299850f1456064c0da819083872a9c56091a7129506d63f989848323118c4cf415582aa297c32c86531c5a0544792415599ba05640a68e0e82970fb40ac90c2822b41ac23d814b02aa3382087c10f0252073a071c01700260392056c00705e202b424084890ae2107484681c308ee0cb2056c00723060ffc17886e11456038c07780a1016a02b40e181ff022a14ac0f38d5b23d210543468427038a08bc912820d0a8e0c240c881b504be098c1679204836b001c8c1864103690c26099820100ce41f47ec8cad149908361c78281099e04cc591820083cf038c00381150a5603bc0e182f1015a02d40ff831907fe28ac8c186e10bb217d41d48001099e39141fa83f31b860f841a281e70265045607180ef03860bc400380ad016a07fc1ff8f950dfa1fcc2fa822b0d1a04544c241e78b26163413181b583da1eca08ac2810405038e00383ff032628ac0ca918305e20dac08a811b038626140da81e70c1604d45cb8f6b0762429c3208029041a47c443380e283cf0ffc196915f0aca080a0e1c3ff05e202d4263411586d6001c1ff819305e20c240e181e7022a0cb48af84c70c0e08c208ac00707fe064c1848a2b23060bc430586ff026a3dac05a83b1214e31143208029083240ac071d1e7022a25a43d980e30c9a11720f3c3ff03662d542b281e706590dae0038193092e47a434b88cb0bea0c2488b836b16362d5413c828086d7125c8f485d90002001c46586970fe614ac1b58b0913190dae37084171c8a02241b54497930a001c0c982f1092e02b40da449781d2001c1ff8193092e182c09a8b97214e04e41698a0b00520a9c5264497800e0bc40ff8319092e1a347ea85af026608048ed907c892f0bc400383ff0e021bf4295849708523d4c1fa8761088b111407141b5836a3f4425744978bb2000400381950076046c08b8417002e0daa247c7711c8912261ff82f10dfa14c40034481800e0bc430585310dfd11ee6ef8db7029e334a23bc193001600248cc80ee88cb383c70c86531c490f661ec802e8833400c17886e10dea08c409c84190ae642943478bbe88c7246c4d38719133911760039183088f253c0948abc888b05240a8814d19a9110e166820903a10fb6687815119c107fe88b81ff06510e86004800d11350e060f98292866715b48174331866200ba00cce6500310c3603d8480857318cc2d6920683b3277c0ec8d3f043635520ecc219043a394a0e0d0c91c5d05f63938caa82670e04099802e82e70eac88b417180f611da0b7c43f0655056e0c98082819301946b540c5888e12b4222402f88ba2a540178a8d018a402c53440c5818a0e8422e8a95005e2a340ad894309122a4c288849711ee))))) (q (q (q (ReplayFast.packedGroup 6 0x20a093c1270105035e06b80828803100404142cd859a020a1abc35701050b2616480828a374be4041433f867e020a1acc35901051466507808285570aac0414345868a020a1adc35b010505f60be8082813f027c04145178cbe020a28ac5f101050e861d08082891b1234041417f82fe020a15ac2b5010506360c6808287470e8c0414205840a020a139c2730105144e60f8082835306a404145119a92020a287cd4b0105142644880828a03221c04144ff90be020a27ec69d010513ee3cf808289f317b404144f79456020a27acf53010513ce4ba808289e325f404144eda306020a275d055010513a62878082892b1254041449b8936020a24cc4990105139e273808289b71c9c04144d98e4a020a26bc5110105134e39180828997144c04144c98a66020a263c52f010512ee2968082897314ac0414245848a206225ac083182e172c2f842efa37a1c5a0b0c16105de2fd478544b38a52020a182c0830b3213a42a2830507c112b60418e3908b112ae04184e90eba0f842e883ad076112a602a80bc84e3165c13840af810602bc27480ab0df6418a253cd2d0ca6345a251c3b70b060a42183c307083502f605e9196893f28a404144979f4a05649824493928a17844a744898a62020a130c26101fe097a243c0830a6204ca240c64f1d990d1e1a3866e84cb2ff4132447d887e4a4223dc0091cad11de6958f1104463bba239c209061e0fec6404461889e213a148c29104ad117e27587270a6511762b68c1088b30fe4507445799fe3aac1178eb485e34274178443d9f6a43041a6443383fe132c2dc41ff8ace3e12081c103086631640ff8b0a886708bc0e28b128207040c587400585fa0012212ce1708663bd20f0c3b10256479c1c481e1141d106e2b38f6285bf014c16f42d795e64994608408185ae020220cc4e9214d0eb61d687c4882b008c43844118d162872204c64d0b8e08fc2c2862a837b307c0de8c088803396c2988e4e87db3d240e1429791f60a5c467428b91263914008c53f051600441a643e7816623e41f2d0eb153104b60968bca8337122c552410398a6072c63740938336087c471809302061cca1efcd1d1df6072c1118f1d21c23b8a093c725024d0f567a48f75128d0f4e48390f7119d0f2e68d82231dc10ece342817684a309443238f15039e0cc476e81b525d23c2a1d7c68502d50ea62878f931a8e283a16bc2d7099d02962a4853f103202921c7cab503762af2145c541063e0e3a01ac0b3006a27ec2f1828b153d0d3e1b69151056a0d3a1b5cd5f1e360e5c77b43699a1e147468d43678b662d7a1b2c1b51d690bbe32c82ee86c70b0487e43619c2210c475341d38b060edc3298352834b06940e98433085e384a1afc43f258d0d761ae835f1b4608346ce435f838a08946cc435d9b42366c1108da686b73d4c959865e86b317c43168c1686af217c243850f07564a02122c0151af5012e1dd8585009609143cc43558e8209621a9c26704ad0d4602683b9052201ba1a2c50f1fad0cfe2438a0e84cf40ec1334291a0760a4219ec00906550cee87589488673345478282291dad04864e689c111be04844e34337935e1dca0e3c27505d2400c10483cd20260bfc0e3822c861310fc7bf402b820e00aa0b8c1d702e10bc65e2836885cb0b9c17288e285bf1d0412b42cd859a197a16ec67911410b362ca886685970b3464a8138859300c415a42bf9aa235642188d3a8557139c16e429f86460ac410681d884670ba4119429b8d9e334214cc3530b510a461a983de850f0d4c1f3426786a60f9212cc3530679095e1a9833a84a70d4c19b406f86a60ce2017c06f005d09461e9802e84830f2c017423b892600ba036c06d005d08be1b1802e845711f4017422986be00ba113c35d005d08961ad802e84470d64017422186ae00ba106c355005d07fe1b3802e83970d9401741c586c200ba0dac5a7005d01c6239807083470b6c0e241a186060afa0ccc5150481065e28582668097012c1ea41958a9a06820c7c3ff1859001e752800681730b2405c41798ace10020bbc18f000d037e28a80de82eb1aac003416b87fe4afa0aac5050765051627286248233083c5d540f78ace224a009c0130441038e25780e3023102c684b83f11e1902967ca8dab0df1027e27483b0810317542674071907a102434584dd05661f6441a86ee80cf00f42ba807100ce167c5918271010202947d080ef01ee0cb404f8223053602c41138dc3196209ec1559067032e35241a8409f814a2bc42ba803d01ee0204038832d1646167c13880ef1f42019c83e83f10f1e04ec00d809f010a05dc0cb9055099d04ee0988dfc81ef01c4040859f04e203bc03380ab075a03da05bcbc50d6219ec8f3838b1c710296040803d16463ed41b6816b0b3e09c403381d7014a055405b825304b204ea05bc575007a01c47da8081014a0554196816b03ae167c138806702b603bc2de822b059605d405b8199013d02de591859f04e203bc0ad832d03ae0db403381451bfa05dc05b417581de056c5918067075205d405f8829058205dc7228423052105de0d1819682eb027c0bc8dfd08be3f9a0aac59f04e20ebc077413b81de055401e813b0889055601e857500e20a1c0ba81cb022e089c7e240a58102167c13880ef02ee01c42ba803d10e62c8c7da816b0102075c0aa825904a6) (ReplayFast.packedGroup 6 0x75c0ad804b1f5a076c02fd0a90a31012e008803100b201f402281d703b6056c4ea81f309d20b2404384f301b203b400d805507f23f9c1d58389215208c414f849f0a32219c1ad82930656150c82981e70cda278a022c01109d2011416480ed00960fc47da8eac809713a4018832b232e14fc09590a91d590116008803100b20624022828301f2146421e9058808b0044018805900fa13a41f880e11d5a077c8544011808a03bc01b818900220cac952853f02660d3490c806508890046008804501de43bc02581331f6a44ac26a81e70cda2af4022822b0a51012e00892e90096017a030c15b1265017e02f8f011a3e088c773404b80224ba402280ef006e395c2b384b906ea015406e80ab0096029c2bc82628097011407780371cae12e402a80dd01560dd400892e90ace012c03080e584763644034ca35055628c2030c59303ba16fa025c04501de00dc72b84b900aa0374055837500224ba429d90ef02b604fc034859303d60aec0fa850100c21afc0ad813f00960404222404b81de03741d3804b226e209c16982c5082e0a3452640dd82ca0fd4876404b8ace03bc01b8189015601a42c983e107e64a348768117170d004602280ef0a7643bc01b84e907e213fc02a80110ace395c05885211c9643b41d38647059e059416c8001104e0eb44198c7101c208ec5b58c5318ee012c5f3401180aa04cc08190ed002101b62c7886680c3052c106839480bf017c11782271db9017e686820d1a2d011611d805f00c200740228d1e80c3017c099804519fa343c074815b00c234743298d051a1e34741db813300da2aac3348d1e80db0e4420c840880c314bc3338663188e13ca02fc0610696011467e8d0f1b623474329806101d232fc0ad805f00da0e4406e84191a363f1c072821d1a3208e42f5879b04dd037627480e9008a33f46878db11a3a194c02f806d00c22c44587815b07560fc48a091971f8e12bc11c852c80db2c445878a9f06d203dc1ab405f80c236c402280e9002213a467e8d0f1a3a194c5888b0f1f8e19b40e083ab0b3e0fc467a9141047e14b2022c04500da017c0e580dd0f0203a40308db100863ed40088fc708ae3c746af8e9118e6177c08f8f1a81bb017c0e580e9008a01846d8878101ba45047da8fc708ae3c746af8e911cd6086429e40dd918a144202fc06d01d2011403080431b62315c7548d591df63ed474685df1df215b402f81150076224c19583a5068a1e0202fcef918ae03a403080430f020d5c08f80f6808b04cc02f822302fe011429c8e8c808b03a402f822301ba214c0f7813302fe159c0c4815b039a201477f804500ba0ac40a98dde85630a0c27e9064808b0454022911b0ac23bf206ec13300be088c754817f01d23564023815b1f9a3fb40438e8d05623be41d883070bbe0e2406e90db1df50ac602f822322823f346298c57074a0d141ef83ab0eaa0fd415843df89723c02183cfed1d1a3f340438d591d523be41d884190bbe0e240728efb060e15ea0bfc05f044603a4099817f0296054c7808ddf003a00ec20c8ad082ff19a4780405f82663b4402f83cb02fe19a4773417f9da203a46a98ea1026605fc727821907bd14f6329903487bf14bc15d8ee30b26194c81a8e8882ff3b4402f83cb185e30ac0ad8fcd22820e941a2839502a601748328dd680bf03a46a98ea11da204cc2ec8659072e087402f8a9f010e311c264817f1fda3a2461483751dc505fe7688d530266393c2af852f07bd017e7508ed10cb217640748d53003e159c0ad805f0cce05fc27384c9188e3f342438e4f095e08e43f6405f9d4203a46a9821d1da219642ec801f1856056c771866f18523a2400e805f0832039460382390fda1002204cd0f19fa346c68e8d050b8e160c1db82f30f92205c204862b19ea08e4505453b89ce021c72045398b260aea29bc059218914ce29c85330a6d14e62998f388a6f3d043288ec88a6714cc32486571d9914ce79d864d1d8514c65e3823d0f121e74435452f8b1a0aea296ccbf19d6202468c452b847614a66c88a38831708ac71340a7814e062a243c43f0651094615d85930b1a098c2898b47148a094451c431180d649040e58310869f13fc1a542cb99420d3a160c2c1059503de243852901ed121e2448feb002111ee1748f2f00fa498c00d436b9dee3aa46d08bc71d190ac63b08114835f062407c40f79fd6121a049cd530442357a00ec48903120dac0998fcd1cae03dc294801d006e0ac411889f106d201b423d8d5903de377c77c81af01261df223dc3cb04460e5c6a9436b891203b423d8af31f9a00c488b82b1046227c41b582211aa60e5c770447b89122bcc23d45298cd2091415d447b80620ca42b88f06855708ac18d85288023004423d8fc680230c9c463805507e213a42738103099e0044194889300120aaa193cfef064a07a4193853f01ce04ca294c22b06623b42134c15b04d10c1e26b83068a4f196c32c8f1a8a4b2ba464d895a8557139c15581030016310a291c08702ce3db222fc4e908bd148627482bb03fe4462100c51b1e961442033c20100ce080a248d0d523b5117e2738490844b117c2908efb044a3b5a290c1c504423b8a22fcf1d1dd20834782408388be020a22cc459010507860f0808288331064041434f869e020a1d4c3a9010506f60de80828a3f3e5c041451d9b1e)) (q (ReplayFast.packedGroup 6 0xdc72b8b292549007e0018d091a2608341e584891a55000e041802700fa01a40498fb51d32000c008897720ea38a41bf804f0f0e3f2c02d84e9089212540a390ed228237cc6b28e7715fa007c2aa81b080b700444bb8e2900b6107c0a38df281273ed4041802700fa01a4001859125d23f1c89f907700124a9424a8345074e13fc5218093045e053c70e40939d2636a47928ef9144a3582041c02700fa000c02fc8c709d2017c15a800b00120d34210853f064a108c1d1407d991a159c5044069804e34842b3859100d2039c1944069810e16442b38b1900064ba47e38fb520ee13a40048cf719960cac24a8345074e344c2648cc1148601fc58f8d24804f01a4008807d092a230403e8495228233bc2ad845319ca11441bf844909d22c6400190ed19823ed40138cf7009e450c3c3407d80b6107469390750d8e0dfa034c01103961224788405f85163fea02dc34b069214fc19e404b80b600c4165401386f600c40bc902f232e14fc85484890ce606f4009402f82ae379a009c5670aea004c07480ed1efe017c01782230442348a017c53303de0ce468b802f0452368c755804b1e05017e29980191a0607bc19c8e9f1daa3664017804b84861fb200cceeb03963432009cf7f002211bc009831f0ace15c42ba840d0a66007400c8eef1de210042af8d56803314cc11080191e723b0c73f821b1429007628e81ef176a3c5c2088a16803308841db8f3a80273f347bf853f057614cc54f82310a7e0aec0c4890313f6076419180990442359a008c01100620064022911300263f3419383291fd6139c076829f0462007433984c909ae0c2429989fa803b00440098019222608ec00e403983862af2009c01101da00e462384b909ae12f40ad801922260114009805f0096077c0eb90811f7201a2025c045007212e403e805f02b612f426b801101da311c0098019222603ac89388a50096172c322857701062a9c11d83c481070114008801922260d74115817b078a358c21d8e9680fb00e426b801900fa020c88085950095020e03e8039097200440768c470062465c0ad84bd09ae004c02f80eb003207c46c590a30096113c389407d808a00e425c801101da311c0ad84bd09ae004c02f8019222616740eb86bb21024474034c1ed0449017e022803909720064008815b027e444c02f8e171c460884715405f803200440ad8039097203ac889805f04560f1421c405f803229c2009c0110062465c0c48019026a01f4134805900be263400982ac80bf004400c9113008a00c411286710322073c087818a8027172c2ca82cd0c8a27940094039802203b4018815b010e006402280550072017c33685d9074a465c0008c6d099e0fd41f984b71c5e004400c9113008a089401880eb06ba012c02c859d00fa0ae40348243078d017e00880192226011401c8225006203ac1ae815b0096016403e805f03ae04fc53683bb077e3b440a88e1280bf0044075801922260114112835d00be0eec1df8ed10db23b4a02fca310022011400c911301d60d74121823b06ca2aaa025c01101d60064889826300be012a01cc4f3002200c40768087015601f44ea8039010604ac20c920500360044076812b008a0064889803101d60d741c880a9019a0a7c11d80dd065615546b480931ab1037600c8d75063e004407680eb02b6011400c81fd060a3e0488e827f0cfa271488d9292815300646ba801102b645042ba81f301ba1cac38880a9149a09ec0d040a99bfa3f8c09f40838072004405589d5006201f402a80ed01d60e948cb83ab07ea064c054829b20c213dc3204039802202ac4ea803100fa13cc076818902b6021c00c85010cca020c0958419240a006c01c83d311fd00e600880ed010e19941d88383025614040ad80b305ce01140088019222603ac1ae823b01be2b044a9803909062ae453c8a6301c2213206fc0b305ce186400880192226037c4a58061128e06ec19886a91dca2524070c10d0599037e27282e719361d2c0a4922c815713cc008807300ae0164055898d055a140400c8e3b0d02417c22740ab815613ca058ce0105fe0842055c0191aea004402c805700e60ab44c6406d9d6e149c77c405f84560aac6c88a308097098c00c823b1b2228d2022c01101d60114025805f00320ddc0348011006214dc25c8b4680bf0044018853701d6098a025c04500222bcc025866301da311a025c58d00222bcc02284d7097e021c7dc8e78808b0044579803101d614dc279837504c600641bb80e480330044274801915e605e40ad90bb07e2275402a8345015602c4961838900d900660088031008a012c16480ed00324504195919703fa14fc095908b00bd0066274801100960b2402a808721760fc44ea84cf07560e2406f866d00320b3424f40df808a004401884e9217601f40fe83f100960b24279805513aa0eac06e815b0a460c7c1008e391f5e021c267838909ea03ac070847b0d220a2439583e101be050438881e70a5503860088045006213a485d807d03fa0fc402582c900aa27541d580dd09ea41a424f827103ce297a06ec01523d22bc2025c04509d206240088031014e012c85d815b00fa01540558fcd03f902ae27490bb0062148c1008e391f59012e00880310312029c19582830a7e017a022c189002200c40258045014f0fc407c4045802200c402c807d008a) (q (ReplayFast.packedGroup 6 0xf405e806881030384008804f0102139c259840f0ace16b410785d90002133c097807101ca043686380ee810303840088081008a07f2040c07100060384008804f0ace16b410784b30312020459480b5058e06ec0be80910662122404882d9059e058c027866f01d2186431188ff021a27da040c0e10022013c2d6807101de213c0ad80c101220cc452d928d0d4a0202086c94b016628d427283348103252c5968a71024e2b0203bc25b141501c60708011009e107420f807103f20a4c048833114b501c60708011009e01cc4ea840f00ee12cc038805502e501c6034801080c31224008402b802200ac0c48091031a13b426d80d712a6248c4a588cf05c61aa423f8f0100c22524003893280c305741f590a109be47940aa402b816602044a28189119e00ac4d88922805701c44a58189119e004406b8953005624ec17d892b01660cec10483fb190213fc03083cd1ebe04ec1684071816602044a2801101ae254c015893b05f624ac1598071129224cc0c488cf02e226c449182e906320792040c081016501c63d1814900e1020600881890102233a015c01101660624467802b010343ac1898948805702cc015894b0312233c08688390e920cec4a284e90312233c059801101ae139c27f83f100c24a647ad87ff05d20404047851720061a440c386690cca39441a091db0a32127c03a80eb1e8a1ae413180b91f5e0c2c040418787e213a4273822a821b2514015894b09d20624467801101663cfc7ac8a012372252449986850bb2248c27a810d030e03b46e18343026616dc48d4187924a400c2478232805702cc36d801101ae254c282917f10821d9c3eb8f510312233c0ae84e5005628043ff894909ce051418983e9030e25120f2c1c7041202841fd8c8103c908ae0d18232844f0edc1294225805203ba100c4d7250507f6244866e83e306f400841ed87f20ea20f5c26305fe09320f3c3f9095a3de424f41df873629c20edc0b303b6252455881dda1ee2ae20edd0eb11fe241c38c88ce839f0b9405941cd86fa05e40278010837f13a48ed8343041e28fa0dec04f094106ee0b28294836b083c18a80548363469c54b41a789ce131c7e9816083433acc2408ec283270d8475e417f884a3b9a0bdc1ff0a5e144a0a7c5430b7502460488aaf02f6064c06b817f029d064621c8a8282ff05ec0bf84d70326013c258835914d905fe0c48091155e23ec0c8817f155906460488aaf01ae064c0bd8191029f053c250419181222abc54b8193009e26c44f9848d14d905fe28484ed02f6056c51881b9128e1d9417c8f4f117a2a9c0a7d00b14d902460c8817b02fe056c04381a103121c0c0c984e9093222c4048817d0bfe069c6bf91f10cde19cc1a390890c32158c1cf916d05ba053c905846d0246326c4a3417f83422a940bf81b121d62ab20d8c1a102f60ffc0d880830bb506c60d08485128e2a9438c8aa6834305ec27f819182b61c0c0c8419382f606240c984ff031a22c20c9caa702b6004406b818a82f713640bd815b03232a9c0c5caaf21ee251a0bdc4db02f6056c26d8aad09b22abc4a3827302ff062447d417b831222c20a7c3f707e61282070c4a1002101162c680330ace083c259849b0cce139c5798e5706be103c0048043094a03ba019c0330cce01141be84968067038433384e70992130402285b701ae06240ad8c63027e053c11b8d8b20ca03bc96d803302b60a120a7c04506fa37c2070c0e10089051e55789ff120e2b2c1ee8aa2828305ac4c2413598c604f42a78392814f029c24f411f9e9e3d2445e874b1581046605988cf18ba045e24980b2822b0e1428583c1202e1f1a087c0231ce9040e07680eb070d03de076807901cf0a6c3e140e59766126c87740bf817e4b6c7ef406780ce04ca06bc0f701ae03862db898481af136407b80d709e2293206bc4d90ce218c465c80e50bb2000426b818901ee142438a80d7010e17ec30185ff1c5e046417a86810281035e06b84d902b6039426b850f0a120dec2b68bb301ce0cb206bc4d90ce218c426b80f701ca143c26480e101ae293207bc0f700f6040c03d85b701ca136426b850f037e2ecc4dc410389b2135c1b3835881ef136421f84d909ae0d644c640e7895e03ba06dc0db100637d46e88d711bca0fbc6ed40e589b2135c07285b106b216dc4c640e589b219ca070cbdb1fa5037e1189013245d037635f85950d760bfc22740d38d7e165435d8681054d02ee1f986790a2d02ae1f581071846137c4bf40a981a62a1204dc58d217d024e86b8d0e810713a424c84c880b70e9494040198106006402d82231a45020e7858edd0452345a02dc2210031013e027849b00b62664120899a80b7024c02d848902b6125424d841f0106121a049c05b0912126c23e408398c6490202dc49b134606d424d805b091211c203ec0150165016e24d89a307b22662027c4b300b6126c02a8321081e12a4876804f1309016e16a82c7144e2612027c41f083a026c59b8232803f007c02d804f14be122403e8d010cb2345a03ec49b0312046c244807d0cb202ea03ec49b0312046c24481531ba5008e01189cb0efe1052034c4890ce5016e24d805b0312046a02dc489003e34ac0a98dfa809f122486e8984803f01ec4c2400380b6007c11182271df2000c027405b8006007c76a822f0796013e2448476804f) (ReplayFast.packedGroup 6 0x8478093030042004c780818902b6004403c80588043004c00880790312056c0758049007a00846fb81571e450086009801100f206240ad80eb009200f402b806906e200440378ea7005a15f4010837301220e440b081a7034209147dc84d7099101be1f781571dcd01a66e983ef06e2377202bc01301d606240ad801100f23694034804900ae00f46b940698026017a02bc01301d6055c6d6401386f6007402a806900de015c4ea801302e101a600e806f00ae03ac8498013019a159c0fb815b027a04fc0348f8504fe14bc12881eb168e0cc4518406f80ae00c6229803080271154009405f86fa004202cc1571bd200f66c584ff202100ce019815900b100ce09985670312056c0088d1f1e023b9c75e804703a63cb40378f290cb2017c01e84eb0106132426b84971be2048c1418237062600cc1e2852480bf3af468f810f0021016609985670022345c6808d0d00e6016404b805f1a5601bc6968583076e099c113405f802204cc2b38d0100e634340c4815b012e017c67c80631be20a0c27f906480bf343468b858b00a609641a987ad00be1f346618397050d025e0ad8011085610bc09f8c631a620a9467c8df10b1608dc17582de80df198c03740739a2e191c25386591a5601be03783ff010e1ea2037c4c909ae026a02fc0ed01d20bac686405982a20032024c073067e0164024800d00be367c6d68d930afa2c5c3d8878d20f1017e039833f00b2017c0c983ef0db23b9a02fc073067e007402c80490312017c7538e8b0cb608f45e3878900f603b43ce87cd11ba355c1378099050d017e039833f003a01640249047001a0fbc1dc809115ca05840d381a10992135c26584fb1f7206442ca83e280b301cc00e800d1e4636bc7758431077201ec4da404980e60074823833f001a01647918daf1dd6012421883b901222b941dc80911d86069c0b081d309923cec26b921a80b301cc00e805913aa0cfc006809d00de367c6cb805f00a215f40e982591b661eac03d85991f962fc48b0847880df0274039801d00b22754823833f00f6056c0c480a900de196c1f780971cb615d459d85990ce22dc4778409782d226d4065891e80df01fc0068049003a00b4753806f1186256448883510f56049404b87388153007403d805913aa01cc19f81930cb60fbc0bf82af1e4e11e411c8808813b02a404e80ed1a9d02a60768d32813b01cc1f780ed1aad01ce1b8801c807f4af41324031869e038200ec03f006200448498127019a01cc27f81e9205e05e48a0833302de10341c8855502c203ac076801d0442058a039c03f00aa049c066801100620034070806902b607c420784b301d601cc076809d0086159c0ff852f086605ec0b98251015225040a1412780223974235801389fe004a066c011212601546268ea71de60334775855902e213fc0f4914106660e4472d812701d603b410d8d9f1ad2355a0b8c0110062038420784b3013a05cc33940cd9d4e2bcc0bc81f7039a0e4427f80eb1d1607e407685350199058e6b38f391b5e39fc03f821f10b9017e6d684311b3d00fe008805f0b4600640b1803f0b4600640be84a108a234c41a690af02e100fe0e590751e321b1c01f8f1682fb13fc1a4416380be168c00c80110a7e058c57e831082c7168c00c859b00aa2c9c698816302e31b1c69741638a7e152420e91f10d36128419283ff0a3e0e94226405f80be348c0088785019d017e0a6800c80970eec048400d9c46012c02f817115e6003424b405f8096003402f81331c2e38ac0758e1107de35e202fce2b00960dc40b1404b82e2017c71581cb044207146738e170096389a02fc171176e2ee4579805f19ce088c70b417182e205f42b381ab1c2e08341118e2719ce40bc84984ff1c6a01a40ff86cb1c6d06ae0be8171030f3f1c974800909fe4a920bec1711c56072c11081c519ce385c71390931cba38d43638e3682e30e440a481711c5605f4673846b1c2e15f401080eb1af10086026802082fb00340b88e2b00d604cc035816282e30c4c0bc8ce706de385c023800d09e6132c26b839109463844719809b188e38c407486591af20ee4048852480430ee4148400d86f238ac1b68e17001a0e44711837b19ce011c0be8dbd004221c43a987cd050e196c708400d86f6339c0be8dbd004212cc25d836d1c2e011c1bc8e2b0afa388c24d8499176e2ee41028e090ab6327459e8d791c663d1c2678171101e1d7c006831d0c8e195410b83fd195238c20bece2306da385c1bc8e2b093600ec0b8839106da385c1bc8e2b0afa388c24d817d1c62155c32a82870f9e203414c417d807612cc5db8bb9035e0eaa0b8c205065a38242b6880f0caa38c20b1c49719ce388c1b681ca82ab0f6c8fc414989d21264279410590ae0f5a04ec0550942107c20e840f037a12cc0c48489003203ac018807301da27540b981611206049c0a48f0b1bee3bac6d78ec31ace0ee4082839700fe087404e82f2829303b424480eb029236947598d5d0a62297c1c08e8e829303b424482211b3e3a9c6ab86430a6211e40f98e8a824f3c4477782211e7102f6499812914b501c612588ce80d300440388081096602f40938afb02920884585806903dd052657d8b1300d233b2093c08100e20384008804f0356080a05ec08100e20384008804f0966088c1148c5b18b2080c034c0111f9a)))) (q (q (ReplayFast.packedGroup 6 0x11401280470042008c01a80190022000c6bb8e0b009a0efc2c586df1c3e1e2c3d782590856069438680b1219d00960108023006a00640228011009e015c0018075005e3aa47468ddf0b16014c0ad80eb01da36846ac86df047a01fc012878b033a1ebc0788b7f04b100be00181571b9a372c2c5805302b603ac6b683bf0dbe378c3c587af04b210ac217813f005e1c341518211219d015e0ad80f5000601e403a807b206e41940c4869f2022029c13a86b70e560054209404f8042008c02280111a1e20b46794021808a008c001804f00c6008403d809302b606247d682a50561008602780630042164c02280230006489c8738fb302b6015c967837d0125015e022802309fa441c098818900aa343c0ab828319a5015607b8002809f0084001804506fa052a010c045009e0084001813300ea01ec82380ed00aa361402b899f0a32116426280e680af01140238003026601ec57b81ef057e08644b5405588d206944cf404f808a000c099807b1f663c22010c189042e000c022813300f6411c02781ef00aa015c7d9869f00420e4405a83131006378469a80eb0ab635a46b64021808a04cc02c80ed0041016600a80450266008c01a80190062139c0ad84fd096e03f425c80ed0469015e022804f00aa0624001813300f6411c00c805706260c6400a800300ea01ec07580ed058608c416081c9103a074202bc11b1006377c0a88db680ab000c099807500f6411c17480ad04ee36346fe828f212a02d4221822c809f0114099802300620abc78440479c1a0544754403f8b160d5200cc0450046004401f81331a1e2c34018814b02ae345c6698667031212e401d90111c8a34541df8019198d00fe0228013008e013c001801300f601d403c815b01d600fc25b80fd002e362c26384b9004600c44c280b9099e0df4336812f23b900fe00180d7004600c44c6898500aa015c01f90990509015e4c2827520be0a1201fc4371b0a167459d9101007d0156022804f8cce3702024c2ad213240a2023c00300f6011c024898c808f000c00984c70972056c02280230062011c27e83f1009e1f0c81b80550d621ae41c6831907c1013e1f884db01ae005c07a81310626427c05c8136808f000c03d804702622632023c0eb02b6000c03d804501ae008c01887c3206e013c24f82a31f661ae402a808b071a0e2c12f804680ab000c00984c70972133c16d8102809f000c0c48079202201ec00984db098a0fdc08182d3058a30944c24049800603b400984c700f2035c02284590a3211a428d87c3098a0fdc35c8103053613bc10980478c8a0b5a022c023091200d60098d168063000c0b381650f862c2a013c4890019008e0a6806b00460034244814a8047054c0358189004600cc13e8de8804706240a981590022011c0358003091212e40998ea91bbe315c629856700760a0c21384170626391401380310c8e19a43338ef91df6008c0f78af71672085c81a8e8c80633bf48848d40804f06240ac81530912377c34f8c53098e12e400185b7004e43fc77c881b0069009e00a88ab02d50076722801981122b42008c0190022340c0ac8ed08033122476e40118026122476880111db206240a881571c26375421382828023002c76986d31da1002e1be80028013199c72a80908007002400180110912004c00c400980222e940244003804e00242b38011009e16b4107840f0966139c00185d901ca19a40978001002604342674003804e00242b38011009e16b410784950102107420784b309ce1e14237800316e600c402280ef200608c409c848902b603042678fcd03ea4c3c1c1801d0c320244091805d027e04f407d8a5b0552140c352800a808b02d4963403195e607e45ca40038022122401380090062004424a8081002619bc001804501d203fc753821d1aad0116013866f002200240278027092a011425985670b5a083c00980ef081e43b40048027002212540408187189900c600884890ace009c0088009092a12cc0ad803106b204fc00e40318012009c00884950cde0114190841d0a3a12cc0c480130ace013c2d6820f081e00c417a80551696015c12a86cf04ba3a5202bc0ef21da0e9c05782cf05b2188a02ac009004e004424a866f008a159c01884b302b6004c02785ad041e0204207805501de43b40c381ad16c500c601380090022125433780450966004c2b3804f0b5a083c207803100aa03bc87682d5058e289a02ac0e908c100c630c8567004e0044004804f0b5a083c24a8081081e12cc273846f1696024494682790d4a1afc513898103ae0b1c1b18123099e03041c189f70a06002e79b80c48013009c0089141255e05e495280ef0912056c00580090cde163403b81fb21c5002695792a50012010c00884bb0912128402d805508960072013c567004e45040bc845b0b81009e0088495004e395c24483a10039009e00882bb0966103c02a8057083a009c244851c804f004415d84b3081e015402b85930a5e009c16784cd08363f943958030804f00442598055081e148c0138061002214bc24a85c103fe004c0ad801d01de00a48e8813e80af04bc122404989120072018c0e90022004c077826309662d1c00e804900ca00c2024c0550022004c00c90ef0cde009c6358c21195e194c51c403d8142067a016c0d5016500868af845d0461004e009805f0026) (q (ReplayFast.packedGroup 6 0x242ec80010006476c0da81c080230c4c001400f891212e400485d90002056c37283f7117609e429184670e5602d41748b8d04490026008800f0912000c00f851f0936126400480b305ce0e3c0078489003a000a008c0030012003c2448189003a240a007c00f0312000c18988fd001e006426e80110312056c46780b311fe13dc38c89068023006426e800f001206240ad8903119e02cc47d801511c6302c474801111e50066007818911f60624007815b119e057c00183130a1600647a787dd201223a4479801111fe01c41f58475004622f459884410fb20af41de87e8802303640018315062e004471c80ed01d2124401040198312003c0ad88cf0012240c00183130faa20bc00c80b511c6302c474802311fe0094088890709ee443c059402581d203b40c48003062a048c24888f30043083c01040238312008a00cc7d50312003c0018313003223fc011c3eb08ea009420283b50d0a05ac0164019800606240078315062e23cc008c087214e0ec471c80f30d72479a007c003062e00240438019020e137c0078c470762429c095838300222aac0148025157a008c0ad894f0d262b2c0cc8a748053056c4a787d50fb63d3c3b79009179628e44fd901314bd00460078c4709e6021c1d883830032137c083815d02b6004487580b3002a134c24580290faa1f6c3ec8f490ede070c8508bcb07d6062c15b89230a161fa2014c02508160ebc52d402587d611d420340118032041c00884f7200a02ca008c003001e311c04383b1070604ac853801909be0c5c0ad801117961d943b4876f1e921f6441d87a70166009434989471eea24ec352810a804b43c4342816b14c50046007801902b6008c7a7801113fe254c557900914c6404c51e40118032003c62380231e92021c1d8838309be056c349894712463dd449d86a50021008e3b287d52142274c17080b3142232ea007c01909be041c0ad808f016a05b43b28f490046003c012892313fe0bf48c089f2801f002400c81070046137c047816d0eca3d247a780e901da000c18a815b129e2b2c5f291f9157a29d40918491041e1d2c010800e804b002400c81070046137c047816d0ede20ec3b28f49074e028c0768003062a0c5c043815b0f4e02cc0128133037e122c0558038804b03b4043800306260064083802509721b8426f808f02da1da43ec83a701d20c5c1c8818906de002c0148001099e0fa407c84071ade376423a8350805319640148a1102d500a60c4811b12d10096001803306de0582011c4df011e05b43b7883b016a062427b80b3039e3d0a00cc0030626002455a801909ee02cc011808f016a31742f189f48047000c189815b12920064552850b09ee02cc18b831514b2002455a80870762429c09583830712008c5198c0b20120cdc4fa402389ee02cc27286db09ae2ad40ae901313ea1e9c2f1882f0fa629bc1358b8f03322e44426837f1562053c216806c8033000c18988a700122ad40ad8949157200644fa8015016a02cc0618a59202628ca00cc00306262ae40048ab502b625240438019156201045528c9b22961d2c6258123018221045198a6f1ea21e9c05986e1004207844dc8140804313a400180ed074e0eb40f190b08033000c189815b12922ae40948009042900460018317010e02d404f90a7093900260018313010e056c0018315001219b433986190972136c244802b00460044197859706e2083c00c8343012206ec255850b07ee133c876838301de03041e4401982b6000c06b818903b50046004867309b6056c244802b004619b430c800301ae0624099807b002200640948c9b02410066001807b0c3202444c6898500ea2754076800b0046035c4de80190492452c64d87650772048c024802101ba0abc0694021831208c40e790a103b2238a00cc189024100460048673091204cc001808701da429c3e1812b076201d44ea84b901d601ec26d866d062a0c5c06b818903ce02dc28c9107089e07b48088f9918ce006406d40098122008400185b7016a2bdc074815b06f200ac1c8864706de002c14387d10eae0c542d5820f06fa0c5c0c480330972199c0048403063643b407c80110096031c1dc84151a1500460ac80108043056c001837900560244285837d0b6e0c5c043818901de429c01080df0052038c222402182b6000c1bc802b09f2008c1be80ef018216dc57b80208047000c06b818905fa241c1038ab8804313e40ad802b030a02cc3b98f5109f206240e7802111c6443c47e40219ea21d9c0ad802b0006035c8508a011eb22ae44fa82ed0d922cb200ec37902c1006e02e81330ace000c815815b027e318c09e9065054a13ac7ed80fd017610a4898829d11650066131836320ba2f2482940119992055c662400b800600440118031008a00640c4800b19f62c3400e8cbd01d200dc66380350296024c25c901101ea3914042801b00c60094679401d808a002c011808f01de2c340c48031006a052c04984b900760074808400b80160082012c04d0b16095c3d8878d0dbd008600c80450022000c099807b00ea03ac07680211dee36846ac857d009a01fc12b87ad0f6241fc3c680d106d608e48148c4e8043011409980130032054436c8e1b02ae378404880568033011401280470296008400880eb01da00640a8805100063a346d08d59007e162c03f883e8033) (ReplayFast.packedGroup 6 0x4600790f7155d0016000842b001e0024002801301660b9c0088a9716ce26c441789f314ae3d3c046925f14610046000842b000a004c05984e5001e141c008801707ba007c4fa84750225005e059800907c9004600080050856004c0598019001229ac000842b0012003c0948003093611fc00280130166135c008801914aa0c0c00d870d226a135c001849b09ce0004215801301661b8c004815b004e00ac03a80ed096e04d4021801707ea3982015c001085603240ad8c6300120624001883101de1edc05f402789ae0044001815b048e22ca00dc02509ae002438f84651fe60c6c075801a804b056c0058e19027e3fcc064820080330e141e787a4800b002400780010252000c54f8aab000a2ad4273849b09ee02cc4d88a5f13f6023451c9009032e1dcc1f48144800b003c01180018006001400c8001157a126427b80b3004a43ac55a4025803200040028003157a126427b80b31556003c27383f1028a04743b989fb14be40240468a388033001426b800f001206240018a971536126427b80b307ce295400881a90ee640245178a6b048e434a000c005000600041ee8385079e007c4fb849909ee006200fc3cf070a005400cc7a50165000600284d70012000c553849909ee02cc87585e113622a9452b800118ba27cc27383f108be023c1154005801e00240c480050972122400c801f0e5600540a38025004e138c0148aa50372066c08387650ed22b4c3ec80948053003c286861b234e3d341c283cf108a00a444b4027801e002454b8a99025a27c2012c00f0012062400a81470a1a0fc456987650372186c08891a71e9a312c0918845018200a484b8747004228bc53582ff0422075c4cc4021870a22fa00cc005091212e40078009153e2aac55e8acb09c60e143498765160a27ec00a80b304e6274c55a40058006001455e808309fe0ffc1038ab4800b003c0048003003e020c27f84d107fe02cc173801921421d947a4800503622a8a002c2e721421dac3de800f000a17843dc8aae803f003c0048a9b154e2b041ee800500fa27da00cc00f00122ae40028a988027135c004815b00060ffc00a84f709a6126c0528019027e004c28f818f0b960bba009c0130312046c067401989a6000c27b84d7060605d400f856d096900462878002801f003c00c815b00222524001894f0056126424490eb129602cc00a8933124605dc17186850209003e0ad80111292002400c8107128a060c00780b2803306240ad88ce8023056c001849b005600240c488cf128a00440598117023221fc4d8808f0202248c499824f0366246a008c15b0006126c015894f001225140c488cf001f00541e8400982b600840048011129100260078019016626b4004402180420064059800f002200948758ab0804b00440078019016600242ec81890006280462e882f011e3d3c59880c11372082a010c021003202cc00780090bb2000c50088390e9220bc7a78c5d10fe0c4c080808f13a62a948048a3314de32b41804021803202cc00780090bb2000c50088390e920c4c0ad89d3129100660ad80211276008400485ff0032000c24c84f702920a842f9815b178a009448d4021800600640a480090bfe004400a800f004e00845558a7513f62ad41788bcb06821d94124800a804f00242ff80190006126427b8149054217cc53c8bc5134e009603d828100cd00860018019029200242ff80110c0a00540108765004a04446258f4d024603040138a6f14660bc462886b91169009e00c8003029200242ff8011002a003c5e589e913a227640db82f0804b004400a800f07322a92010c00305fa12642748f4f1e922b4c527918123921d2c1fb80c114da28c430c81ea803300242ff8011002a003c00c84f700422af44fb8ab117961d947a4815b0385008600c84f70022003c01081dd0047141c094810709be075415981050d960e72010c0090bfe13dc0088015001e056c4a789491246254c5e586a907aa1d9200cc01902b612240088015001e00840118463004a2524491895305c61414354839c804b00440ee80090be6003c001810709be1c640ea8a6304da0c340c7402380220054007815b129627dc55881551581008600c8489001217fc0088015001e056c223802113ee2ac45e583ed0ec900860088015001e056c094894912460b8c05e83b30209006624480090be618140ad8515027e077c013400f801206240ad88cf001e18142ff85f30022240c47e801911fe01c401084890e32241c28a88f2804306240ad88cf09ee241c08888fa80330624004800f0bfe240c008801502b6233c0018499029213dc48388f311f60bc408883410d724aaa007c18902b6233c00485d9000602cc010800f01ae180c48381cf21ee1bb447f882f09d2126400c8f4f15a6293c26283f900aa0a5a007c1890042002400189030046009424c8149002223f4245802f006215ac6e2869b001e01ec10540318006126400481891d76065477e865b0ca63c7c46c8f2b0b960a02017c189076a046c30b8dee804b06240018025062623f2014c32f0772002a012c18911fe11fc0ad88cf0a0e01c401080b30db6057c00485d909ba41cc1f5882f0fa63d3c3ee88fb02120602011c18902b6233c0438003120e1cac87b808311fd0086059818900060c4c06a401d8312240a00cc0030292126427480090cd2))) (q (ReplayFast.packedGroup 4 0x186433885b7133d00460068009001e43dc54d8a71000a00044d889f714b600442398a34802300040078c4b01210036000800301ae003453c8001000612640c680b3000a035c00490eb001a2ae40d4877307e213fc2738a6303122bfc27487b70276000c00080d7001e002404881a3201228f417f83cd038e0b441fd803c801b0024002800f0002000c24c818d016643ac0c4827311622a6452c8a6f189626c4519847313e90016001800101ae003c004818911f2241c87b88f311fe13a424c818d016623ec2708c4b070a23a434982ff105e46e447688e3061e39c40f18c8080030004004818911f200140068907005223ea006c001031223b40008009031223e4002800f02b6000c00888ff00e2004c28380b309c2178400b849b091223f4016800d0dd604fc41784f10fba10d200bc0110312000447f847f000200240c4815b00e223e400288fb079e0092008c1890002002447c8005001e000c24c84f711f602cc28587e1079e23a4005808d065e238c8dc882f1f3600845de88f2800b0074000c00f0002001400890f7159500460028009001e00040948011002e04445514017800200140088009001e04a421581890fc20e141e7800b065e41f426180c1002e051c51e820904c6098430c82f70229005e1e7800b065e003c17e861b0229) (q (ReplayFast.packedGroup 2 0x624006801115462b04094847f00462ae4531800701662bfc18c800b0ee6004c53c400b8006126c273815b11b6051400583c31c31004e17480030002035c00788bd16620bdc13680c104120fec1e68fa70df632ca008c00d000a000c00080d7001e002417e90f715360044059801509b627dc5828765023e) (ReplayFast.packedGroup 0 0x50006000406b800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36865 : (runProg 6 (evenMask 217) (s36865,get4 s36865 0) p36865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5464,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2140,(R Z6458 u88 88),Z2140,Z2140⟩,⟨Z2775,Z7311,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z4342,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R (R Z5680 u27 27) u103 103),Z1341,Z1341⟩,⟨Z2253,Z6648,Z2253,Z2253⟩,⟨(R u113 Z2934 113),Z7559,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,(R (R Z5143 u32 32) u96 96),Z459,Z459⟩,⟨(R u93 Z1591 93),(R Z5982 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,(R (R Z7802 u64 64) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z746 u16 16),(R Z5334 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1869 u104 104),Z6198,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2586 49),(R Z7087 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R (R (R Z5521 u27 27) u32 32) u96 96),Z1119,Z1119⟩,⟨Z2178,(R (R Z6490 u64 64) u88 88),Z2178,Z2178⟩,⟨Z2804,(R Z7375 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4519 u32 32) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1404,(R (R Z5723 u32 32) u96 96),Z1404,Z1404⟩,⟨(R (R Z2292 u76 76) u124 124),Z6680,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),(R Z7653 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),(R Z5209 u26 26),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u98 Z1756 98),Z6020,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6869,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3292,Z7821,Z3292,Z3292⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5368 u20 20) u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1949 u34 34),Z6260,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2626,(R Z7145 u104 104),Z2626,Z2626⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1156,Z5545,Z1156,Z1156⟩,⟨Z2211,Z6590,Z2211,Z2211⟩,⟨(R Z2837 u103 103),(R Z7500 u64 64),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z300,Z4599,Z300,Z300⟩,⟨(R u93 Z1484 93),(R (R Z5742 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6726,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),(R Z7674 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5257 u27 27),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1799,(R Z6070 u104 104),Z1799,Z1799⟩,⟨(R u113 Z2507 113),(R Z6951 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,(R Z7845 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z927,(R Z5402 u20 20),Z927,Z927⟩,⟨Z1998,Z6368,Z1998,Z1998⟩,⟨(R Z2679 u124 124),(R Z7203 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4211 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5606 u26 26) u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2235,(R Z6612 u104 104),Z2235,Z2235⟩,⟨(R Z2865 u64 64),(R Z7541 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z340,(R Z5089 u26 26),Z340,Z340⟩,⟨Z1500,(R Z5819 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R Z6771 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7777,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5296,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1835,(R Z6124 u88 88),Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z7017,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3385⟩,⟨⟨Z972,(R Z5438 u26 26),Z972,Z972⟩,⟨(R Z2053 u8 8),Z6416,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2748,(R Z7266 u104 104),Z2748,Z2748⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z5474,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2159,(R Z6466 u88 88),Z2159,Z2159⟩,⟨Z2779,(R Z7319 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4379 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1351,Z1351⟩,⟨(R u12 Z2257 12),(R Z6652 u64 64),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z2957 60),Z7598,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z491,Z5158,Z491,Z491⟩,⟨(R u93 Z1595 93),Z5996,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2396 45),Z6851,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3235 u64 64),(R Z7806 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5345 u20 20) u26 26),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u109 Z1905 109),Z6207,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z7091,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,(R Z5528 u27 27),Z1139,Z1139⟩,⟨Z2185,(R Z6572 u104 104),Z2185,Z2185⟩,⟨Z2809,Z7383,Z2809,Z2809⟩⟩,⟨⟨Z283,(R (R Z4527 u32 32) u96 96),Z283,Z283⟩,⟨(R Z1408 u92 92),(R (R (R Z5727 u32 32) u96 96) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2298 45),Z6692,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3005 60),(R (R Z7660 u88 88) u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u12 Z519 12),Z5220,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6028 u64 64),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u80 Z2468 80),Z6876,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3311 u124 124),(R Z7826 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5374 u20 20) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1960,Z6272,Z1960,Z1960⟩,⟨(R Z2651 u20 20),Z7153,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3923 u26 26),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1171,Z5573,Z1171,Z1171⟩,⟨Z2217,Z6595,Z2217,Z2217⟩,⟨Z2841,(R Z7506 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z319,Z4651,Z319,Z319⟩,⟨(R u93 Z1488 93),(R (R Z5748 u32 32) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6741,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3055 60),(R (R Z7681 u64 64) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5261 u32 32) u96 96),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6082,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2512 113),(R Z6973 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3337⟩,⟨⟨Z933,(R Z5408 u20 20),Z933,Z933⟩,⟨Z2003,Z6378,Z2003,Z2003⟩,⟨Z2705,Z7209,Z2705,Z2705⟩,Z3689⟩⟩,⟨⟨⟨Z139,(R (R (R Z4271 u20 20) u32 32) u96 96),Z139,Z139⟩,⟨Z1200,(R (R (R Z5653 u27 27) u32 32) u96 96),Z1200,Z1200⟩,⟨Z2239,(R Z6624 u104 104),Z2239,Z2239⟩,⟨Z2877,(R (R Z7545 u64 64) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5104 u32 32) u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5834 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R Z6798 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z7783,Z3158,Z3158⟩⟩,⟨⟨Z671,(R (R Z5314 u20 20) u26 26),Z671,Z671⟩,⟨(R Z1839 u34 34),(R Z6140 u104 104),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩,⟨⟨Z983,(R (R (R Z5443 u27 27) u32 32) u96 96),Z983,Z983⟩,⟨Z2083,Z6424,Z2083,Z2083⟩,⟨Z2754,(R (R Z7271 u64 64) u104 104),Z2754,Z2754⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z5482 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2165,(R Z6474 u88 88),Z2165,Z2165⟩,⟨Z2783,(R (R Z7342 u64 64) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z255,(R (R (R Z4470 u27 27) u32 32) u96 96),Z255,Z255⟩,⟨(R Z1356 u92 92),(R (R Z5713 u32 32) u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6660,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2982,Z7612,Z2982,Z2982⟩⟩,⟨⟨Z503,(R Z5166 u103 103),Z503,Z503⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6004,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),(R Z6857 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3246,(R (R Z7811 u64 64) u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5356 u20 20) u27 27),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z7100,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3874,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1144 u88 88),(R (R (R Z5534 u32 32) u96 96) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨Z2818,(R Z7391 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4539 u32 32) u96 96),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1412,(R (R Z5732 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R Z6700 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,(R (R Z7665 u88 88) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z554,Z5234,Z554,Z554⟩,⟨Z1770,Z6038,Z1770,Z1770⟩,⟨(R u80 Z2480 80),(R Z6883 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7831 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5386 u20 20),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1974 u104 104),Z6284,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2666,Z7165,Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4147 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,(R (R Z5594 u26 26) u27 27),Z1186,Z1186⟩,⟨Z2223,(R Z6600 u64 64),Z2223,Z2223⟩,⟨Z2847,Z7533,Z2847,Z2847⟩⟩,⟨⟨(R Z323 u8 8),Z5064,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1492 93),(R Z5763 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z6752 u88 88),Z2329,Z2329⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7769 u104 104),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5266 u32 32) u96 96),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6094,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2519 113),(R Z7001 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3352⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5420 u32 32) u96 96),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z2035,Z6386,Z2035,Z2035⟩,⟨(R u113 Z2719 113),(R Z7235 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4318 u26 26),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z5657 u27 27) u32 32) u96 96),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2243,Z6631,Z2243,Z2243⟩,⟨(R (R Z2891 u88 88) u104 104),Z7549,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R Z5126 u26 26),Z406,Z406⟩,⟨(R u93 Z1535 93),Z5954,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6804,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3182 u64 64),(R Z7793 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5319 u20 20) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u98 Z1848 98),Z6150,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7050,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3460⟩,⟨⟨Z988,(R (R Z5455 u32 32) u96 96),Z988,Z988⟩,⟨(R u109 Z2110 109),Z6432,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2764,(R Z7277 u64 64),Z2764,Z2764⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5498,Z1107,Z1107⟩,⟨Z2174,(R Z6482 u88 88),Z2174,Z2174⟩,⟨Z2787,(R Z7370 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z267,(R (R Z4513 u32 32) u96 96),Z267,Z267⟩,⟨Z1400,(R (R Z5718 u32 32) u96 96),Z1400,Z1400⟩,⟨Z2273,(R Z6672 u64 64),Z2273,Z2273⟩,⟨Z2992,Z7618,Z2992,Z2992⟩⟩,⟨⟨(R Z507 u76 76),Z5181,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u98 Z1752 98),Z6012,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u109 Z2424 109),Z6863,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3259,(R (R Z7817 u64 64) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z830,(R (R (R Z5364 u20 20) u32 32) u96 96),Z830,Z830⟩,⟨(R Z1945 u34 34),Z6238,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2614 113),(R Z7137 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z5538 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2205,Z6584,Z2205,Z2205⟩,⟨Z2831,Z7492,Z2831,Z2831⟩⟩,⟨⟨Z291,(R Z4558 u103 103),Z291,Z291⟩,⟨(R u29 Z1474 29),(R (R Z5737 u32 32) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z6708 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R Z7669 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z558,(R Z5245 u26 26),Z558,Z558⟩,⟨Z1787,(R Z6054 u88 88),Z1787,Z1787⟩,⟨(R u49 Z2493 49),Z6918,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3320,(R Z7836 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z923,(R (R Z5395 u20 20) u103 103),Z923,Z923⟩,⟨Z1984,(R Z6292 u64 64),Z1984,Z1984⟩,⟨(R Z2675 u124 124),Z7181,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,(R (R (R Z5601 u26 26) u32 32) u96 96),Z1192,Z1192⟩,⟨Z2230,(R Z6606 u104 104),Z2230,Z2230⟩,⟨Z2856,Z7537,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z329 72),(R (R (R Z5077 u20 20) u32 32) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1496 93),Z5796,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z6760,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z7773 u104 104),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5286 u103 103),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,⟨(R u49 Z2524 49),(R Z7009 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨Z968,(R (R (R Z5432 u26 26) u32 32) u96 96),Z968,Z968⟩,⟨Z2042,(R Z6400 u64 64),Z2042,Z2042⟩,⟨Z2734,Z7260,Z2734,Z2734⟩,Z3710⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4327 u32 32) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1287 93),(R (R (R Z5662 u27 27) u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2249 12),Z6639,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2921 113),Z7553,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5139 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1567 29),Z5974,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2365 109),(R Z6817 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3205,(R Z7798 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z5328 u20 20) u27 27),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u98 Z1858 98),(R Z6166 u64 64),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2576 49),(R Z7067 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩,⟨⟨Z1031,(R (R Z5459 u32 32) u96 96),Z1031,Z1031⟩,⟨(R u109 Z2122 109),Z6442,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2771,Z7285,Z2771,Z2771⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3771,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5465 u103 103),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2152,(R Z6460 u88 88),Z2152,Z2152⟩,⟨Z2776,(R Z7312 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z4354,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R (R Z5681 u27 27) u103 103),Z1342,Z1342⟩,⟨(R u60 Z2254 60),(R Z6649 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2942,(R Z7566 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5144 u32 32) u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1592 93),(R Z5984 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2393 45),(R Z6848 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3211,(R Z7803 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z747 u16 16),(R Z5336 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z7088,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R Z5522 u27 27),Z1127,Z1127⟩,⟨(R u98 Z2179 98),(R (R Z6492 u64 64) u88 88),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2805,(R (R Z7376 u64 64) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z277 72),(R (R (R Z4522 u32 32) u96 96) u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1405,(R (R Z5724 u32 32) u96 96),Z1405,Z1405⟩,⟨(R (R Z2293 u76 76) u124 124),Z6682,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),(R Z7654 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z512,(R (R Z5211 u32 32) u96 96),Z512,Z512⟩,⟨(R u98 Z1757 98),Z6022,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3293,(R Z7822 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5369 u20 20) u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1950 u34 34),(R Z6262 u104 104),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2628,(R Z7146 u104 104),Z2628,Z2628⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,(R Z5551 u103 103),Z1158,Z1158⟩,⟨Z2212,Z6591,Z2212,Z2212⟩,⟨(R Z2838 u103 103),(R Z7503 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z314,(R Z4625 u103 103),Z314,Z314⟩,⟨(R u93 Z1485 93),(R (R Z5743 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R Z6730 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),(R (R Z7677 u64 64) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5258 u32 32) u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1800,Z6074,Z1800,Z1800⟩,⟨(R u113 Z2508 113),Z6952,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3331,Z7846,Z3331,Z3331⟩⟩,⟨⟨Z928,(R Z5403 u20 20),Z928,Z928⟩,⟨Z1999,Z6374,Z1999,Z1999⟩,⟨(R Z2680 u124 124),Z7206,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4254 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5607 u26 26) u32 32) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2236,(R Z6614 u104 104),Z2236,Z2236⟩,⟨Z2867,(R Z7542 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z343,(R (R Z5091 u32 32) u96 96),Z343,Z343⟩,⟨(R u29 Z1508 29),(R Z5823 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6772,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7778,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5309,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1836,Z6134,Z1836,Z1836⟩,⟨(R u113 Z2549 113),(R Z7021 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3434⟩,⟨⟨Z979,(R Z5439 u26 26),Z979,Z979⟩,⟨(R Z2054 u8 8),(R Z6418 u104 104),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2749,(R Z7268 u104 104),Z2749,Z2749⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z5476,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2160 u34 34),(R Z6468 u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2780,(R Z7324 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z239 65),(R Z4390 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R (R Z5710 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6654,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z2958 60),(R Z7604 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z492,Z5163,Z492,Z492⟩,⟨(R Z1604 u96 96),(R Z5998 u104 104),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2397 45),Z6852,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3237,(R (R Z7807 u64 64) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5350 u20 20) u26 26),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u109 Z1906 109),Z6210,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z7092,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z5531 u27 27),Z1140,Z1140⟩,⟨Z2189,Z6574,Z2189,Z2189⟩,⟨Z2810,(R Z7387 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4531 u32 32) u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1409 u92 92),(R (R (R Z5728 u32 32) u96 96) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),Z6694,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3007 60),(R (R Z7661 u88 88) u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z5224 u32 32) u96 96),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6030,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u80 Z2471 80),(R Z6877 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7827,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z883,(R Z5376 u20 20),Z883,Z883⟩,⟨(R u98 Z1967 98),Z6274,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2660,Z7154,Z2660,Z2660⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,Z5576,Z1172,Z1172⟩,⟨Z2219,Z6596,Z2219,Z2219⟩,⟨Z2843,(R (R Z7511 u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z320,Z4671,Z320,Z320⟩,⟨(R u93 Z1489 93),(R (R Z5749 u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6743,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7683 u88 88),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5262 u32 32) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6086,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2514 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3339⟩,⟨⟨Z934,(R Z5414 u20 20),Z934,Z934⟩,⟨Z2031,Z6379,Z2031,Z2031⟩,⟨(R u113 Z2708 113),(R Z7219 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3690⟩⟩,⟨⟨⟨Z141,(R Z4274 u20 20),Z141,Z141⟩,⟨Z1205,(R (R (R Z5654 u27 27) u32 32) u96 96),Z1205,Z1205⟩,⟨Z2240,(R (R Z6626 u64 64) u104 104),Z2240,Z2240⟩,⟨(R Z2887 u104 104),Z7546,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5107 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1532 93),Z5838,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z6799,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R Z7786 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z688,(R (R (R Z5316 u20 20) u32 32) u96 96),Z688,Z688⟩,⟨(R Z1844 u34 34),Z6142,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2553 113),Z7039,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3455⟩,⟨⟨Z984,(R (R Z5446 u27 27) u103 103),Z984,Z984⟩,⟨(R u45 Z2084 45),Z6426,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2757,Z7272,Z2757,Z2757⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R Z5483 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2166,(R Z6476 u88 88),Z2166,Z2166⟩,⟨Z2784,(R Z7362 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z256,(R (R (R Z4471 u27 27) u32 32) u96 96),Z256,Z256⟩,⟨(R Z1357 u92 92),(R (R Z5715 u32 32) u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6662,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2989,Z7613,Z2989,Z2989⟩⟩,⟨⟨Z504,(R Z5168 u103 103),Z504,Z504⟩,⟨(R u98 Z1749 98),Z6006,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u109 Z2412 109),(R Z6858 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3254,(R Z7813 u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5357 u20 20) u27 27),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1928,Z6224,Z1928,Z1928⟩,⟨(R u113 Z2605 113),(R Z7106 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),(R (R Z5535 u32 32) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2199,Z6579,Z2199,Z2199⟩,⟨Z2820,(R Z7394 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4547 u32 32) u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1468 29),(R (R Z5733 u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6704,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z555,(R (R (R Z5236 u26 26) u32 32) u96 96),Z555,Z555⟩,⟨Z1782,Z6046,Z1782,Z1782⟩,⟨(R Z2482 u104 104),(R Z6900 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3317,(R Z7832 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z920,(R (R Z5390 u20 20) u103 103),Z920,Z920⟩,⟨Z1978,Z6286,Z1978,Z1978⟩,⟨Z2667,(R Z7169 u64 64),Z2667,Z2667⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,(R (R (R Z5598 u26 26) u32 32) u96 96),Z1187,Z1187⟩,⟨Z2224,(R Z6602 u104 104),Z2224,Z2224⟩,⟨Z2850,Z7534,Z2850,Z2850⟩⟩,⟨⟨(R Z324 u8 8),Z5066,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1493 93),Z5779,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z6756 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3066 60),(R Z7770 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5267 u32 32) u96 96),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1818,Z6096,Z1818,Z1818⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7002,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3353⟩,⟨⟨(R Z959 u20 20),Z5422,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2036,Z6390,Z2036,Z2036⟩,⟨(R u113 Z2720 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4319 u26 26),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z5658 u27 27) u32 32) u96 96),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u60 Z2245 60),Z6632,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7550,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5127 u27 27) u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1536 93),Z5958,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),(R Z6810 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3183,(R Z7795 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z696,(R Z5322 u20 20),Z696,Z696⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R Z7052 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩,⟨⟨Z1018,(R (R (R Z5456 u32 32) u96 96) u103 103),Z1018,Z1018⟩,⟨(R u109 Z2115 109),Z6434,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2768,Z7278,Z2768,Z2768⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3823,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1108,Z5502,Z1108,Z1108⟩,⟨Z2175,(R Z6484 u88 88),Z2175,Z2175⟩,⟨Z2795,(R Z7371 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4514 u32 32) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1401,(R (R Z5719 u32 32) u96 96),Z1401,Z1401⟩,⟨Z2279,Z6674,Z2279,Z2279⟩,⟨(R Z2993 u124 124),Z7625,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R Z5197 u20 20) u32 32) u96 96),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u98 Z1753 98),Z6014,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2435,Z6864,Z2435,Z2435⟩,⟨Z3260,Z7818,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5365 u20 20) u32 32) u96 96) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1946 u34 34),Z6242,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2615 113),Z7138,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3879,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1151,(R (R Z5540 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2206,Z6586,Z2206,Z2206⟩,⟨(R Z2834 u103 103),(R Z7493 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z292,Z4565,Z292,Z292⟩,⟨(R u29 Z1475 29),(R (R Z5738 u32 32) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),(R Z6712 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),(R Z7670 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z5247 u27 27) u32 32) u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1788,(R Z6056 u88 88),Z1788,Z1788⟩,⟨(R u49 Z2497 49),(R Z6924 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3321,(R Z7839 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z924,(R (R Z5396 u20 20) u103 103),Z924,Z924⟩,⟨Z1987,Z6350,Z1987,Z1987⟩,⟨(R Z2676 u124 124),Z7183,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4175,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R (R Z5602 u26 26) u32 32) u96 96),Z1193,Z1193⟩,⟨Z2231,(R Z6608 u104 104),Z2231,Z2231⟩,⟨Z2859,(R Z7538 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5080 u20 20) u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1497 93),Z5800,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z6763 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7774 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5288 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1826,Z6118,Z1826,Z1826⟩,⟨(R u49 Z2526 49),(R Z7011 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3373⟩,⟨⟨Z969,(R Z5434 u26 26),Z969,Z969⟩,⟨Z2044,(R Z6402 u88 88),Z2044,Z2044⟩,⟨Z2742,Z7262,Z2742,Z2742⟩,Z3715⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4330,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1292 93),(R (R Z5664 u27 27) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2250 60),Z6640,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u113 Z2927 113),Z7554,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5140 u32 32) u96 96) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1568 29),Z5976,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),(R (R Z6821 u88 88) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3206,(R Z7799 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z722,(R (R (R Z5329 u20 20) u32 32) u96 96),Z722,Z722⟩,⟨(R u98 Z1859 98),(R Z6168 u64 64),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2577 49),Z7082,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3467⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5460 u32 32) u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z2128 109),Z6444,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2772,(R Z7286 u64 64),Z2772,Z2772⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3773,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1042,Z5466,Z1042,Z1042⟩,⟨(R Z2157 u34 34),(R (R Z6462 u88 88) u104 104),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2777,Z7313,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4377 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z5694 u27 27),Z1343,Z1343⟩,⟨(R u12 Z2255 12),(R Z6650 u64 64),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2946,(R Z7571 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z5146 u32 32) u96 96),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1593 93),Z5994,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2394 45),Z6849,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3232 u64 64),(R Z7804 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5341 u20 20) u26 26) u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1873 45),(R Z6202 u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),Z7089,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R (R Z5524 u27 27) u103 103),Z1128,Z1128⟩,⟨(R u98 Z2180 98),(R Z6570 u104 104),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2806,Z7379,Z2806,Z2806⟩⟩,⟨⟨Z281,(R (R (R Z4523 u32 32) u96 96) u103 103),Z281,Z281⟩,⟨Z1406,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1406,Z1406⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6686 u64 64),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2999,(R Z7655 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z513 12),Z5213,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6024,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6874,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3298,Z7823,Z3298,Z3298⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5371 u20 20) u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1956 98),Z6268,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u60 Z2639 60),(R (R Z7151 u64 64) u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R Z5560 u103 103),Z1167,Z1167⟩,⟨Z2213,Z6592,Z2213,Z2213⟩,⟨(R Z2839 u103 103),(R (R Z7504 u88 88) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z315,(R Z4627 u103 103),Z315,Z315⟩,⟨(R u93 Z1486 93),(R (R Z5745 u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6731,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,(R Z7678 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z564,(R (R Z5259 u32 32) u96 96),Z564,Z564⟩,⟨Z1801,Z6078,Z1801,Z1801⟩,⟨(R u113 Z2510 113),Z6953,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3333⟩,⟨⟨Z929,(R Z5404 u20 20),Z929,Z929⟩,⟨Z2001,Z6376,Z2001,Z2001⟩,⟨Z2681,(R Z7207 u104 104),Z2681,Z2681⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4258 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),(R Z5619 u26 26),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2237,(R Z6616 u104 104),Z2237,Z2237⟩,⟨Z2868,(R Z7543 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z352 u103 103),Z5092,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1509 29),(R Z5824 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6774,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7780,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5312,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,Z6136,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z7022,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3451⟩,⟨⟨Z980,(R Z5441 u26 26),Z980,Z980⟩,⟨(R Z2055 u8 8),(R Z6420 u104 104),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2750,(R Z7269 u104 104),Z2750,Z2750⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z5477,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2162 u34 34),(R Z6470 u88 88),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2781,(R (R Z7335 u88 88) u104 104),Z2781,Z2781⟩⟩,⟨⟨Z244,(R (R (R Z4426 u26 26) u32 32) u96 96),Z244,Z244⟩,⟨(R Z1354 u92 92),(R (R Z5711 u32 32) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u60 Z2259 60),Z6656,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2978,(R Z7605 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z495,Z5164,Z495,Z495⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6000 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),(R Z6855 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3242,(R Z7808 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z776,(R (R (R (R Z5352 u20 20) u27 27) u32 32) u96 96),Z776,Z776⟩,⟨(R u109 Z1917 109),Z6212,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),Z7093,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),(R (R Z5532 u32 32) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2192,Z6575,Z2192,Z2192⟩,⟨Z2815,Z7388,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4534 u32 32) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1410 u92 92),(R (R (R Z5730 u32 32) u96 96) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2302 45),Z6696,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,(R (R Z7662 u88 88) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z550,(R Z5227 u103 103),Z550,Z550⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6034,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u80 Z2474 80),(R Z6880 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7829 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5378 u20 20),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u98 Z1968 98),Z6278,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2661,(R Z7157 u64 64),Z2661,Z2661⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4138 u26 26),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1173,(R (R (R (R Z5587 u26 26) u27 27) u32 32) u96 96),Z1173,Z1173⟩,⟨Z2220,(R Z6598 u64 64),Z2220,Z2220⟩,⟨Z2844,(R Z7531 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R Z321 u8 8),(R Z5060 u26 26),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1490 93),(R (R Z5752 u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6747 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3060 60),(R (R Z7684 u64 64) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5263 u32 32) u96 96),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6088,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2515 113),(R Z6975 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3341⟩,⟨⟨Z936,(R Z5417 u20 20),Z936,Z936⟩,⟨Z2032,Z6380,Z2032,Z2032⟩,⟨(R u113 Z2713 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4282 u20 20) u103 103),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R (R (R Z5655 u27 27) u32 32) u96 96) u103 103),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2241,(R (R Z6628 u64 64) u104 104),Z2241,Z2241⟩,⟨(R (R Z2889 u88 88) u104 104),Z7547,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5116 u26 26) u32 32) u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1533 93),Z5859,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z6800,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3180 u64 64),Z7789,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z5317 u20 20),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u98 Z1846 98),Z6146,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7045 u104 104),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3456⟩,⟨⟨Z985,(R Z5449 u27 27),Z985,Z985⟩,⟨(R u45 Z2095 45),Z6428,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2762,Z7274,Z2762,Z2762⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R Z5484 u103 103),Z1091,Z1091⟩,⟨(R u98 Z2170 98),(R Z6478 u88 88),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2785,Z7363,Z2785,Z2785⟩⟩,⟨⟨Z264,(R (R Z4483 u27 27) u103 103),Z264,Z264⟩,⟨Z1358,(R (R Z5716 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2269,Z6666,Z2269,Z2269⟩,⟨Z2990,Z7614,Z2990,Z2990⟩⟩,⟨⟨Z505,Z5174,Z505,Z505⟩,⟨(R u98 Z1750 98),Z6008,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u109 Z2420 109),(R Z6859 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3255,(R (R Z7814 u64 64) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5359 u20 20) u27 27),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1934,Z6228,Z1934,Z1934⟩,⟨(R u113 Z2612 113),(R Z7111 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R (R Z5536 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2203,Z6580,Z2203,Z2203⟩,⟨Z2822,(R Z7396 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4550 u32 32) u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1471 29),(R (R Z5734 u32 32) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R Z6706 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R Z7667 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z556,(R (R Z5239 u26 26) u103 103),Z556,Z556⟩,⟨Z1783,Z6050,Z1783,Z1783⟩,⟨(R u49 Z2490 49),(R Z6909 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,Z7833,Z3318,Z3318⟩⟩,⟨⟨Z921,(R (R Z5391 u20 20) u103 103),Z921,Z921⟩,⟨Z1981,Z6288,Z1981,Z1981⟩,⟨Z2670,(R Z7176 u88 88),Z2670,Z2670⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4159 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R (R (R Z5599 u26 26) u32 32) u96 96),Z1190,Z1190⟩,⟨Z2225,(R Z6603 u104 104),Z2225,Z2225⟩,⟨Z2852,Z7535,Z2852,Z2852⟩⟩,⟨⟨(R Z325 u8 8),Z5071,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1494 93),(R Z5792 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6757,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z7771 u104 104),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u12 Z580 12),(R Z5277 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1823,Z6106,Z1823,Z1823⟩,⟨Z2522,Z7004,Z2522,Z2522⟩,Z3357⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5423 u103 103),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2038,Z6394,Z2038,Z2038⟩,⟨(R u113 Z2726 113),(R Z7257 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4325 u32 32) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1281 93),(R (R (R Z5659 u27 27) u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2246 12),Z6634,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2893,(R Z7551 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5130 u27 27) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1552 u96 96),Z5962,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2363 109),Z6811,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,(R Z7796 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z708 80),(R Z5323 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1853,Z6156,Z1853,Z1853⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7054,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3463⟩,⟨⟨Z1019,(R (R Z5457 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u109 Z2116 109),Z6436,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2769,Z7280,Z2769,Z2769⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨Z1111,Z5504,Z1111,Z1111⟩,⟨(R u98 Z2176 98),(R Z6486 u88 88),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2796,(R Z7372 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4515 u32 32) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1402,(R (R Z5720 u32 32) u96 96),Z1402,Z1402⟩,⟨(R Z2290 u76 76),Z6676,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2994 u124 124),(R Z7629 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R Z5198 u20 20),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u98 Z1754 98),Z6016,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2456 u64 64),Z6865,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3261,Z7819,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5366 u20 20) u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1947 u34 34),(R Z6246 u88 88),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2616 113),Z7139,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3880,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1154,(R (R Z5541 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2209,Z6587,Z2209,Z2209⟩,⟨Z2835,Z7494,Z2835,Z2835⟩⟩,⟨⟨Z293,Z4574,Z293,Z293⟩,⟨(R u29 Z1476 29),(R (R Z5739 u32 32) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R Z6723 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),(R (R Z7672 u64 64) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5250 u27 27) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1789,Z6066,Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z6925,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,Z7840,Z3323,Z3323⟩⟩,⟨⟨Z925,(R Z5397 u20 20),Z925,Z925⟩,⟨Z1990,(R Z6354 u88 88),Z1990,Z1990⟩,⟨Z2677,(R Z7187 u64 64),Z2677,Z2677⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4194,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,(R (R (R Z5603 u26 26) u32 32) u96 96),Z1194,Z1194⟩,⟨Z2232,(R Z6610 u104 104),Z2232,Z2232⟩,⟨(R Z2861 u64 64),(R Z7539 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z332 72),(R Z5082 u20 20),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1498 93),Z5805,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R Z6767 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7775 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5290 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1827,Z6120,Z1827,Z1827⟩,⟨(R u49 Z2527 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3375⟩,⟨⟨Z970,(R (R Z5435 u26 26) u103 103),Z970,Z970⟩,⟨Z2047,(R Z6404 u88 88),Z2047,Z2047⟩,⟨Z2743,(R Z7264 u64 64),Z2743,Z2743⟩,Z3716⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4334,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1293 93),(R Z5668 u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2251 12),Z6643,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2928 113),Z7555,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5141 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1569 29),Z5978,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2384 45),(R Z6822 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3207,(R Z7800 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z724,(R Z5330 u20 20),Z724,Z724⟩,⟨(R u98 Z1860 98),Z6178,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2578 49),(R Z7083 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3488⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5462 u32 32) u96 96),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2133 u97 97),(R Z6446 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2773,Z7307,Z2773,Z2773⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z5469,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2158 u34 34),(R (R Z6464 u88 88) u104 104),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2778,Z7314,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4378 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R (R Z5708 u32 32) u96 96),Z1350,Z1350⟩,⟨(R u60 Z2256 60),(R Z6651 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z2947 60),(R (R Z7577 u64 64) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5147 u32 32) u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1594 93),Z5995,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2395 45),Z6850,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3234 u64 64),(R Z7805 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z750,(R (R Z5342 u20 20) u26 26),Z750,Z750⟩,⟨(R u45 Z1880 45),Z6206,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2589 49),Z7090,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,(R Z5526 u27 27),Z1138,Z1138⟩,⟨(R u98 Z2182 98),(R Z6571 u104 104),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2807,(R Z7382 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z282,(R (R Z4525 u32 32) u96 96),Z282,Z282⟩,⟨(R Z1407 u92 92),(R (R (R Z5726 u32 32) u96 96) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2297 45),Z6690,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3000 60),(R (R Z7659 u64 64) u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u12 Z517 12),Z5217,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z6026 u64 64),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6875,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3304,Z7825,Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5372 u20 20) u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1957 98),Z6270,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u60 Z2645 60),Z7152,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1170,(R Z5562 u103 103),Z1170,Z1170⟩,⟨Z2214,Z6594,Z2214,Z2214⟩,⟨Z2840,(R Z7505 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z318,(R Z4647 u103 103),Z318,Z318⟩,⟨(R u93 Z1487 93),(R (R Z5746 u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6740 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3054 60),(R Z7680 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5260 u32 32) u96 96) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1811,Z6080,Z1811,Z1811⟩,⟨(R u113 Z2511 113),(R Z6958 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3335⟩,⟨⟨Z932,(R Z5407 u20 20),Z932,Z932⟩,⟨Z2002,Z6377,Z2002,Z2002⟩,⟨(R u49 Z2682 49),Z7208,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4270 u20 20) u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R (R Z5631 u26 26) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2238,(R Z6620 u104 104),Z2238,Z2238⟩,⟨Z2871,(R Z7544 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u72 Z380 72),Z5093,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1510 29),(R Z5827 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),(R Z6778 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7781 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5313 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1838,(R Z6138 u104 104),Z1838,Z1838⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7026 u64 64),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3452⟩,⟨⟨Z982,(R Z5442 u26 26),Z982,Z982⟩,⟨(R Z2056 u8 8),Z6422,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2751,(R Z7270 u104 104),Z2751,Z2751⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z5480,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z2164 98),(R Z6472 u88 88),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2782,(R Z7336 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z247,(R (R (R Z4427 u26 26) u32 32) u96 96),Z247,Z247⟩,⟨(R Z1355 u92 92),(R (R Z5712 u32 32) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u12 Z2260 12),Z6658,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2979,(R (R Z7611 u64 64) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z502,(R Z5165 u103 103),Z502,Z502⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6002,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),(R Z6856 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3243,(R Z7810 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5353 u20 20) u27 27),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6214,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),(R Z7094 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),(R (R Z5533 u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2197,Z6576,Z2197,Z2197⟩,⟨Z2817,Z7390,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4535 u32 32) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1411 u92 92),(R (R (R Z5731 u32 32) u96 96) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),(R Z6698 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,(R (R Z7663 u88 88) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z551,Z5231,Z551,Z551⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨(R u80 Z2477 80),(R Z6882 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7830,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R Z906 u20 20),(R Z5384 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 Z1969 98),Z6280,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2664,(R Z7162 u64 64),Z2664,Z2664⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4143 u27 27),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1174,(R (R (R Z5590 u26 26) u27 27) u103 103),Z1174,Z1174⟩,⟨Z2222,(R Z6599 u64 64),Z2222,Z2222⟩,⟨Z2846,Z7532,Z2846,Z2846⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5062 u32 32) u96 96),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1491 93),(R Z5762 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6748,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R Z7687 u64 64) u88 88),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5264 u32 32) u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1815 u97 97),Z6092,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2517 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3351⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5418 u26 26),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z2033,Z6382,Z2033,Z2033⟩,⟨(R u113 Z2714 113),(R Z7231 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4314,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z5656 u27 27) u32 32) u96 96),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,⟨(R (R Z2890 u88 88) u104 104),Z7548,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5119 u26 26) u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1534 93),Z5862,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6801,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3181 u64 64),(R Z7790 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z5318 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u98 Z1847 98),Z6148,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2555 113),Z7048,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3458⟩,⟨⟨Z986,(R (R Z5454 u32 32) u96 96),Z986,Z986⟩,⟨Z2107,Z6430,Z2107,Z2107⟩,⟨Z2763,Z7275,Z2763,Z2763⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5490,Z1095,Z1095⟩,⟨(R u98 Z2171 98),(R Z6480 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2786,(R Z7369 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z265,(R Z4487 u27 27),Z265,Z265⟩,⟨(R Z1359 u92 92),(R (R (R Z5717 u32 32) u96 96) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2270,Z6668,Z2270,Z2270⟩,⟨Z2991,(R Z7617 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z506 u76 76),Z5176,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u98 Z1751 98),Z6010,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u109 Z2421 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3258,(R (R Z7816 u64 64) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R (R Z5363 u20 20) u32 32) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1940,(R Z6232 u64 64),Z1940,Z1940⟩,⟨(R u113 Z2613 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3877,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1147 u88 88),(R (R Z5537 u32 32) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2204,Z6582,Z2204,Z2204⟩,⟨Z2828,(R Z7397 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z290,(R (R Z4551 u32 32) u96 96),Z290,Z290⟩,⟨(R u29 Z1472 29),(R (R Z5736 u32 32) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R Z6707 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R Z7668 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z557,(R Z5240 u26 26),Z557,Z557⟩,⟨Z1786,Z6052,Z1786,Z1786⟩,⟨(R u49 Z2491 49),Z6910,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,Z7835,Z3319,Z3319⟩⟩,⟨⟨Z922,(R (R Z5393 u20 20) u103 103),Z922,Z922⟩,⟨Z1983,(R Z6290 u64 64),Z1983,Z1983⟩,⟨Z2673,(R Z7180 u104 104),Z2673,Z2673⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,(R (R (R (R Z5600 u26 26) u32 32) u96 96) u103 103),Z1191,Z1191⟩,⟨Z2229,(R Z6604 u104 104),Z2229,Z2229⟩,⟨Z2853,Z7536,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z5075 u20 20) u26 26),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1495 93),(R Z5794 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z6759,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z7772 u104 104),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5283,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1824,Z6108,Z1824,Z1824⟩,⟨(R u49 Z2523 49),(R Z7008 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩,⟨⟨Z967,Z5426,Z967,Z967⟩,⟨Z2041,(R Z6398 u64 64),Z2041,Z2041⟩,⟨Z2731,Z7258,Z2731,Z2731⟩,Z3708⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4326 u32 32) u96 96),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1286 93),(R (R (R Z5661 u27 27) u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2248 60),Z6638,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u49 Z2901 49),Z7552,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5138 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6813,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3198,(R Z7797 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z5327 u20 20) u26 26),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1854,Z6162,Z1854,Z1854⟩,⟨Z2575,(R Z7060 u104 104),Z2575,Z2575⟩,Z3464⟩,⟨⟨Z1025,(R (R Z5458 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u109 Z2121 109),Z6440,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2770,(R Z7282 u64 64),Z2770,Z2770⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z5510 u26 26) u32 32) u96 96),Z1114,Z1114⟩,⟨(R u98 Z2177 98),(R Z6488 u88 88),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2797,(R Z7373 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4517 u32 32) u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1403,(R (R Z5721 u32 32) u96 96),Z1403,Z1403⟩,⟨(R (R Z2291 u76 76) u124 124),Z6678,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),(R (R Z7652 u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z510,(R Z5202 u20 20),Z510,Z510⟩,⟨(R u98 Z1755 98),Z6018,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2457 u16 16),(R Z6868 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3263,Z7820,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5367 u20 20) u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1948,Z6258,Z1948,Z1948⟩,⟨(R u113 Z2617 113),(R Z7144 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1155,(R Z5543 u103 103),Z1155,Z1155⟩,⟨Z2210,Z6588,Z2210,Z2210⟩,⟨(R Z2836 u103 103),Z7495,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z298,Z4595,Z298,Z298⟩,⟨(R u29 Z1483 29),(R (R Z5741 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),(R Z7673 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z5254 u27 27),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1791,Z6068,Z1791,Z1791⟩,⟨(R u113 Z2506 113),Z6950,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z7844,Z3325,Z3325⟩⟩,⟨⟨Z926,(R Z5399 u20 20),Z926,Z926⟩,⟨Z1996,Z6366,Z1996,Z1996⟩,⟨(R Z2678 u124 124),Z7202,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4210 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5604 u26 26) u32 32) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2233,(R Z6611 u104 104),Z2233,Z2233⟩,⟨(R Z2864 u64 64),(R Z7540 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z334 72),(R Z5087 u20 20),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1499 93),Z5812,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z6770,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7776,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5291 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1828,(R Z6122 u88 88),Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z7016,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3378⟩,⟨⟨Z971,(R Z5436 u26 26),Z971,Z971⟩,⟨(R Z2052 u8 8),Z6414,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2746,(R Z7265 u104 104),Z2746,Z2746⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4338 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R Z5674 u27 27),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6647,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u113 Z2933 113),(R Z7556 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,(R (R Z5142 u32 32) u96 96),Z455,Z455⟩,⟨(R u93 Z1590 93),Z5980,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),(R Z6823 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,(R Z7801 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z741,(R (R Z5332 u20 20) u103 103),Z741,Z741⟩,⟨Z1864,(R Z6186 u88 88),Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z7086,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩,⟨⟨(R Z1038 u88 88),(R (R Z5463 u32 32) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2136,(R Z6448 u64 64),Z2136,Z2136⟩,⟨Z2774,(R Z7308 u88 88),Z2774,Z2774⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36865 ok36865)
