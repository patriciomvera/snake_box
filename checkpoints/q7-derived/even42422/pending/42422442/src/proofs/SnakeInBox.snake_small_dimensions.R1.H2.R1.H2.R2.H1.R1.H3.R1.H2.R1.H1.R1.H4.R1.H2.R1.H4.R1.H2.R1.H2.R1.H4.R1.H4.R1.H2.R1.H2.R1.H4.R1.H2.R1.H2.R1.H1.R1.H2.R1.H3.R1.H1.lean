import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 17181818990) (lf 57349)) (node (lf 88859811084653856798556166) (lf 9371810759746200797200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 139652339056726) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 7674593209172499939340) (lf 1908841) (lf 1908841))) (node (node (lf 1122313) (lf 954870333050617872) (lf 1098992666073038928) (lf 1122313)) (node (lf 1062952877763674252) (lf 9298122870339612098590) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978771065159822) (lf 1130512368188047382) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140753462198504) (lf 6125057704176870785044) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11745353871) (lf 864786796906020910) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 8264961094718503436332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 936856485035114564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653533) (lf 7674737329858134196246) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118209782210711) (lf 1144031966183538774) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 109963242962996) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 9002758780282980319240) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 114360350015526) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3195235) (lf 1044949469739221048) (lf 1597575)) (node (lf 1384489) (lf 6346436652957855711262) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 1130517864806744072) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 8560172032700990390284) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490069641) (lf 783713201077731358) (lf 140753863868504) (lf 13490069641)) (node (lf 1071952929991475342) (lf 7895990182247599030312) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027399313) (lf 16845684774) (lf 14027399313) (lf 14027399313)) (node (lf 68727329300533) (lf 17181081620) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114908697043081) (lf 1135006070465912884) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405154423445291048) (lf 8265105209906579554348) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810643) (lf 1044943975603830854) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 747687701855387684) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1288081172555022350) (lf 6420178585559972954128) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114325151) (lf 109963377180726) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 7305793433487435923464) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 891803991590617126) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 8560226106682844512324) (lf 9463472261)) (node (lf 128104447385737) (lf 8264916051025648255006) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044945627757707400) (lf 1130517865075179532) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999))) (node (node (lf 139277) (lf 1144021518340046878) (lf 139277) (lf 139277)) (node (lf 1482805) (lf 9371810772940340330536) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 16845946950) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 1071938082557329428) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 12886237248) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 9371765740242601426990) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 127553751547992) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 130852890460196) (lf 3260675) (lf 3260675))) (node (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 9298059838636526469184) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1044909887320686600) (lf 16443580645) (lf 16443580645)) (node (lf 3277113) (lf 720952) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543626759) (lf 3408255) (lf 8707800060372300988486) (lf 1543626759)) (node (lf 1417261) (lf 7896026205547059920926) (lf 1417261) (lf 1417261)) (node (lf 14027415695) (lf 85222083723284) (lf 14027415695) (lf 14027415695)) (node (lf 16040943791) (lf 129751902421006) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961376916589078724614) (lf 1144006675268616232) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702859460757) (lf 139649252048936) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 2097307) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 91269531746326) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10256632915856606773254) (lf 1144024269602144328) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499765) (lf 9371954891426951331886) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 7231754255613330292744) (lf 1826975) (lf 1826975)) (node (lf 3162383) (lf 891802892078989348) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552453) (lf 7379508356586416799760) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9371900862525073948744) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 6051207673089068548108) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 127556637229126) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 936856480001851448) (lf 548871)) (node (lf 96218610196615) (lf 109960827043856) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 139654889193596) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 114358605185036) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605864921497911300) (lf 9664225296) (lf 9003056057440805912656) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 9371954882630858309662) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223433) (lf 1107970730551590934) (lf 6510223433) (lf 6510223433)) (node (lf 140753327947984) (lf 7305649324896429572116) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 44531361898509) (lf 1008913530592428078) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 7822284272944942678060) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 1044942876092203076) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513900345000124) (lf 1153030366324899862) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237129) (lf 1144037463741677664) (lf 1237129) (lf 1237129)) (node (lf 4228243487) (lf 117659824472116) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 108860778528776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 17181229094) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3178857) (lf 130849266401336) (lf 1335443)) (node (lf 31338833174537) (lf 7379454321087469649950) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 1130531058946473992) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 8560181039900245147660) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 864777994370547742) (lf 1153055660595642472) (lf 1138699)) (node (lf 1466419) (lf 9371729708147047514152) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1130511269750145062) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 1098959680723943444) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1204243) (lf 963877534855512118) (lf 1204243) (lf 1204243)) (node (lf 1007677) (lf 9298167914032467279916) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 1130538759688732742) (lf 1827027) (lf 1827027)) (node (lf 141304359002337) (lf 8560036937906308562980) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12819095695) (lf 86871082516496) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702584) (lf 9371900852629469298742) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 8560226090190170095654) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 1044942872669519940) (lf 10000375941)) (node (lf 1044928033423917192) (lf 7822203200455068467230) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 1130537656284774412) (lf 1925323) (lf 1925323)) (node (lf 1648378493627318318) (lf 90169483231246) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95117487743115) (lf 810740302842593320) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 9298059825442386935848) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 2056280) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13798732086116386390102) (lf 9003056024455457079316) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117110136283283) (lf 1135012667535679552) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 9371810776238875213870) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 138005084799064) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 882795691481956388) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 7379472327789397770256) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9298113881832055013440) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8707908112678497615880) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 16375513144) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 711647910458277904) (lf 1044943972181147718) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 9371765731446508404766) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14966988943) (lf 137998642118676) (lf 14966988943) (lf 14966988943)) (node (lf 17114718383) (lf 140747018272782) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387275) (lf 810742501865848876) (lf 96216999387275) (lf 96216999387275)) (node (lf 1098981675319574676) (lf 95669054717996) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254295) (lf 108862053597240) (lf 65426915254295) (lf 65426915254295)) (node (lf 1007731) (lf 8560036930209727168534) (lf 1007731) (lf 1007731))) (node (node (lf 10256777044239291965446) (lf 1008922877850550356) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1024061) (lf 7379517383576880857140) (lf 1024061) (lf 1024061)) (node (lf 1585320401457315920) (lf 8707493781512778776584) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490065) (lf 1153030367264423972) (lf 3490065) (lf 3490065))) (node (node (lf 99517413499013) (lf 9371756716550672252944) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 138551887888456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 6125057699778824273932) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 129756331606096) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 936857579513495608) (lf 1106053)) (node (lf 100617059360903) (lf 9298113855443775946768) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1130493675550572552) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 134149814779916) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731907719) (lf 1144003925214478352) (lf 1062977062656868440) (lf 9731907719)) (node (lf 96218744414351) (lf 6641602578033813061672) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 16845668388) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 7305658332095684329492) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023080250851340) (lf 1144009973803499566) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220161174) (lf 9298023798844391161900) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549291054346977352) (lf 1130537660042870852) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 14093884496544902398014) (lf 1044917583902081046) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269907) (lf 16913031292) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 139650057355316) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 129751499767816) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 1044926379994841126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 140753058463800) (lf 1409359877)) (node (lf 57728185999397) (lf 92369580261406) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 1130538755527983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389500973) (lf 9002947933666353479692) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 10940039198) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 8264952085320225423400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 137999850078246) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 891794095985967124) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 9372080991117006307372) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 114359611883600) (lf 1728715) (lf 1728715)) (node (lf 17249050849) (lf 1153012775078117412) (lf 17249050849) (lf 17249050849))) (node (node (lf 1843359) (lf 6420223621556246741008) (lf 1843359) (lf 1843359)) (node (lf 175926223011896) (lf 9298167919530025418806) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 140748629147686) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 140750642413636) (lf 13221666949)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 7315480645) (lf 85221681070094) (lf 7315480645) (lf 7315480645)) (node (lf 17114718439) (lf 738668410120208398) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 900827139132686376) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93089501971846011145191444) (lf 9371900844932887904296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 16846258284) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323415) (lf 7231862349700968775702) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136283269) (lf 954873085252239432) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 116559910174766) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 17181925464) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 1062939679261130788) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 9371720687753653223440) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111478853765) (lf 123158187999296) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 6051171644292049518604) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 114362363281476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 140750776631366) (lf 11208302727)) (node (lf 130303739125901) (lf 8265042151815214858270) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040681615) (lf 1130538756333289492) (lf 16040681615) (lf 16040681615)) (node (lf 17248936169) (lf 140747018534926) (lf 17248936169) (lf 17248936169))) (node (node (lf 10671497359) (lf 900827139401121836) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 7379508371979579588652) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 16845045816) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 135249997512726) (lf 2056427) (lf 2056427))) (node (node (lf 10671546503) (lf 14228676692) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 7822284277342989189172) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 7231862342004387381256) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 140748494929956) (lf 3162391) (lf 3162391))) (node (node (lf 6641602578041397330052) (lf 7896026197850478526480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512007) (lf 123159530176596) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 7305649320498383061004) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 17181573200) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1098987168514752568) (lf 1597573)) (node (lf 8486322024707362447522) (lf 9298167898639304491024) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 137997836550152) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 1062926485121597452) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92918464454789) (lf 878294296917508126) (lf 1071986461069115480) (lf 92918464454789)) (node (lf 131404458746023) (lf 94569274638376) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206673) (lf 137999715860516) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 9932570644) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 1008913530995081268) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 109962706092076) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007711) (lf 936857584546742342) (lf 1007711) (lf 1007711)) (node (lf 141304358953183) (lf 140747555405846) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 19059408908) (lf 1144052852273938499) (lf 19059408908) (lf 19059408908)) (node (lf 12819292319) (lf 105565330604086) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 882780298319167496) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 882796792335859750) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 10920940896786378440740) (lf 6641602572536254922782) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107132035209) (lf 85221546852364) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 140746884317196) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 1134993975838007326) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 8264961092519480180776) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 2056248) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135041812513849524) (lf 8707800032884510294036) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3556941843) (lf 954868679756505152) (lf 3556941843) (lf 3556941843)) (node (lf 1548459) (lf 7379517380278345973806) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130533262801600592) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 114360215797796) (lf 3162371) (lf 3162371))) (node (node (lf 123158188507280) (lf 7822176171160722800656) (lf 123158188507280) (lf 123158188507280)) (node (lf 565315) (lf 9372080996614564446262) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 1153049059096592422) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1153051260133146692) (lf 1006706695)) (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 7315529741) (lf 747682760227078164) (lf 7315529741) (lf 7315529741)) (node (lf 17114718383) (lf 107761669537806) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 11274616867) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 123156577386536) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 16846323828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144050111280365782) (lf 8707601875600417259542) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 47830836371475) (lf 13422362691) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 9298122879135705120814) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 1130537662727225452) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 882795692824231972) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 7822203192758487072784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954873085387358340) (lf 139650862661696) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986815079) (lf 81373255860236) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 878307490117713936) (lf 1153051260267364422) (lf 13355835527)) (node (lf 130304812884109) (lf 9298113863140357341214) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845455) (lf 16845553686) (lf 16040845455) (lf 16040845455)) (node (lf 15906709713) (lf 675621311724306452) (lf 15906709713) (lf 15906709713))) (node (node (lf 11745222795) (lf 1135001675037114412) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 9297969755648862617644) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 138005219033144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1711436586065756220) (lf 1098960780235571222) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14429642887) (lf 14362632278) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 9298023803242437673012) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 91268592222216) (lf 17248821457) (lf 17248821457)) (node (lf 3326231) (lf 1153049058962374692) (lf 3326231) (lf 3326231))) (node (node (lf 8412526040113556504708) (lf 7379562399781945344016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 139652204838996) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 9076536751577721241612) (lf 16577781959) (lf 16577781959)) (node (lf 3391829) (lf 2097240) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 17181868148) (lf 155653)) (node (lf 88859811120682653817520134) (lf 7822320286348798918672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 138553498501216) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 9395699724) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 40134926016521) (lf 963849490866397200) (lf 1107999865461997648) (lf 40134926016521)) (node (lf 8707709974640019669132) (lf 9371909846634584522782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065127054) (lf 137998776336406) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 130857723298000) (lf 90169885884436) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 6420178585566483398790) (lf 878307492130979886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1130517868833275972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 891795195497594902) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7896026205551422750854) (lf 15033172003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 9298059832039456702516) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 1153012773199069192) (lf 843843) (lf 843843)) (node (lf 3490077) (lf 11140792358) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3228003) (lf 1062963868517138488) (lf 1204363)) (node (lf 31338833174565) (lf 6420223629252828135454) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 85221278679048) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1153029266142167052) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261177481) (lf 878297595452440606) (lf 140753998102616) (lf 110512261177481)) (node (lf 1071961176664260750) (lf 8264925063722461151272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206673) (lf 91269867438118) (lf 15101206673) (lf 15101206673)) (node (lf 68727329169461) (lf 891794094777892884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026940557) (lf 1144013269854871604) (lf 14026940557) (lf 14026940557)) (node (lf 1405158271937331240) (lf 117659287601196) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810635) (lf 1130531063107223622) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 7231871364596804927524) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1288081174635470870) (lf 6641539514444890226704) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 9371810785588483047582) (lf 9371846809433940754486) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990851) (lf 7674728314962298044424) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 8560181054193896308774) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3195253) (lf 8707800059272789360708) (lf 10000343173)) (node (lf 92919873962120) (lf 94568603549726) (lf 92919873962120) (lf 92919873962120)) (node (lf 1044949476249747592) (lf 85221547114508) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438324271) (lf 6051207674188580175886) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3020038157) (lf 774711505823563816) (lf 3020038157) (lf 3020038157)) (node (lf 31339638579237) (lf 7822320299542938452008) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 13959913552) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260759) (lf 1098959680724205588) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10182981059645083369476) (lf 12885450816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 7379562416274619760686) (lf 1564827) (lf 1564827)) (node (lf 138553499295956) (lf 138004279394392) (lf 138553499295956) (lf 138553499295956)) (node (lf 3285391) (lf 134151425392676) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 6641602564839673528336) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1062924286098604040) (lf 15638241477) (lf 15638241477)) (node (lf 3309881) (lf 15570108472) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 9002947965552190685254) (lf 2617368583)) (node (lf 59926403964965) (lf 8264961087021922041886) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966988999) (lf 137998641856532) (lf 14966988999) (lf 14966988999)) (node (lf 17114718439) (lf 135249460641806) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448974183116652550) (lf 1144021519011135528) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 7084333445201925619756) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254355) (lf 2097403) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372058511608756486326) (lf 747680005273993238) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10256777031044682629126) (lf 963886879429279828) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 7305541231908302716936) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 8560181053094384680996) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 7822230214356251344912) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858498) (lf 117661166649416) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927719) (lf 82472767504396) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 129755660517446) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 107758045659192) (lf 286739)) (node (lf 127005338443943) (lf 9298059812248247402512) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 1130480481410842632) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 9395961868) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9740205152082650513412) (lf 13087408144) (lf 1153049061915164752) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 138549069316126) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 1130538756467507222) (lf 5436416017) (lf 5436416017)) (node (lf 7986913395) (lf 738671708655091732) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898505) (lf 11677319203) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 7896071249239915102252) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565960) (lf 1130531062973005892) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513899808129212) (lf 936831191771381782) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220745) (lf 16912449571) (lf 1220745) (lf 1220745)) (node (lf 8523341871) (lf 123157382692916) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 114358336749576) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 891803990382542886) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 135247849783352) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 7822176178857304195102) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 1130533257969762312) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1153030365653811212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 900827138461597726) (lf 1153056760107286632) (lf 1006739467)) (node (lf 3691421747) (lf 6715425583125804515368) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 891803996086911014) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 7674728321559367811092) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1543675923) (lf 1008913531129298998) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 9371954890327439704108) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 140750777180230) (lf 1827019) (lf 1827019)) (node (lf 141304359002305) (lf 8707610890496253411364) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8191210140077751713934) (lf 9297870661063897497616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 117659958689846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1153029265873731592) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 8707800042780114944038) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 1062957271447437380) (lf 11074117765)) (node (lf 127554691580040) (lf 7895990176750040891422) (lf 127554691580040) (lf 127554691580040)) (node (lf 1663115) (lf 140747891376140) (lf 1663115) (lf 1663115)) (node (lf 17114718443) (lf 738668407972724750) (lf 17114718443) (lf 17114718443))) (node (node (lf 95117487743109) (lf 819747502097350696) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 9371846801737359360040) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 15570526312) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421719) (lf 6125057705276382412822) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12147925125) (lf 1135014321366990912) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 7896107279136445759534) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 138005219033176) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 891802890870915108) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 7822194185559232315408) (lf 1466531) (lf 1466531)) (node (lf 5704851525) (lf 9371900858127027437632) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 9003056017858387312648) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 16509747256) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 878288798419763216) (lf 1062958370959065158) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 7896071241543333707806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040730767) (lf 1130531059751780372) (lf 16040730767) (lf 16040730767)) (node (lf 16040960233) (lf 936826793724870670) (lf 16040960233) (lf 16040960233))) (node (node (lf 9731956875) (lf 819749701120606252) (lf 9731956875) (lf 9731956875)) (node (lf 1098977826827436180) (lf 9297942734051098345516) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 138001997414456) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 8707610882799672016918) (lf 2072827) (lf 2072827))) (node (node (lf 10671546515) (lf 14227767331) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 7896026217641687826484) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818520) (lf 78074452492296) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522833) (lf 1044925280483475492) (lf 3522833) (lf 3522833))) (node (node (lf 125906229502117) (lf 7084369458605781860368) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 139651399532616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 90169349013516) (lf 16040927463) (lf 16040927463)) (node (lf 3260743) (lf 130855843250256) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 108857557303352) (lf 1138821)) (node (lf 127005875364007) (lf 9371900831738748370960) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 1130494775062216712) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257833) (lf 17181016076) (lf 15638257833) (lf 15638257833))) (node (node (lf 11342520455) (lf 1143993478645571600) (lf 1099005860212703320) (lf 11342520455)) (node (lf 131403384971431) (lf 6715389554328785485864) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712329) (lf 137999715598372) (lf 1712329) (lf 1712329)) (node (lf 16443662547) (lf 747678907909849108) (lf 16443662547) (lf 16443662547))) (node (node (lf 1225023080250851336) (lf 819754099167117364) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107986125593821334) (lf 9371810775139363586092) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054346960968) (lf 1130538759554515012) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14093884496544365527102) (lf 1062931982679998486) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 7379562420672666271798) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 130851011411976) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 1062940778772758566) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 140753461166136) (lf 2483101701)) (node (lf 57727112224777) (lf 9297915704756752678942) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 738675560435449868) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484331) (lf 1153035863212032012) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 10603749406) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 98967321215016) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 1130531060959739942) (lf 16309182611) (lf 16309182611)) (node (lf 134705544077493) (lf 8560181044298291658772) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161207443) (lf 1135007169977540662) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751533025017898) (lf 98967723868206) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056403) (lf 138002668650576) (lf 2056403) (lf 2056403)) (node (lf 17249050817) (lf 11006312484) (lf 17249050817) (lf 17249050817))) (node (node (lf 1581201) (lf 6715371526736136437776) (lf 1581201) (lf 1581201)) (node (lf 17248559295) (lf 9371954895824997842998) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 8707754990291166740488) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 8707908129171172032550) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 8707908145663846449220) (lf 13221798021)) (node (lf 11745468587) (lf 9371729702649489375262) (lf 11745468587) (lf 11745468587)) (node (lf 7315480589) (lf 1130512367651176462) (lf 7315480589) (lf 7315480589)) (node (lf 1958119) (lf 8560027918612425900046) (lf 1958119) (lf 1958119))) (node (node (lf 94567664820362) (lf 954870334661230632) (lf 94567664820362) (lf 94567664820362)) (node (lf 93091568025198314593337380) (lf 8265105207707556298792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 15973179502) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323383) (lf 7305649325995941199894) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 954862087049461892) (lf 963880284506996808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150015983770) (lf 9371900848231422787630) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 1130533264412213352) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 1107975676205924388) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338053) (lf 6641611572038928285712) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571875973) (lf 9298167925027583557696) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 78074720927756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473729) (lf 13154058308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 878300893047848976) (lf 9003056051943247773766) (lf 13355786375)) (node (lf 103915460010125) (lf 109961766567966) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845511) (lf 1130493676490096662) (lf 16040845511) (lf 16040845511)) (node (lf 16040927441) (lf 8707908115977032499214) (lf 16040927441) (lf 16040927441))) (node (node (lf 11745239183) (lf 11543085091) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 7822230229749414133804) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 138004279394360) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 891795194289520662) (lf 2072701) (lf 2072701))) (node (node (lf 12282224791) (lf 1144030862041055299) (lf 12282224791) (lf 12282224791)) (node (lf 16980091061) (lf 7896071253637961613364) (lf 16980091061) (lf 16980091061)) (node (lf 17248821471) (lf 8707601867903835865096) (lf 17248821471) (lf 17248821471)) (node (lf 3211543) (lf 8707908128071660404772) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855906) (lf 100065222246416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 9298167936022699835476) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 738667310608580620) (lf 16577847527) (lf 16577847527)) (node (lf 3440973) (lf 15570108504) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1107994367903711288) (lf 1138823)) (node (lf 8486285992611741450374) (lf 138548129792016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 1130511267736879112) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638012073) (lf 140746884055052) (lf 15638012073) (lf 15638012073))) (node (node (lf 11342520453) (lf 774708756708950046) (lf 1099008059235991640) (lf 11342520453)) (node (lf 131403384938639) (lf 9371720700947792756776) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712273) (lf 1130537657895387172) (lf 1712273) (lf 1712273)) (node (lf 16309182643) (lf 114359142055956) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 12080930868) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558569) (lf 116559775957036) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 1130517868967493702) (lf 680011) (lf 680011)) (node (lf 141304358953151) (lf 9003056025554968707094) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 156134677839884) (lf 1144052856904466556) (lf 156134677839884) (lf 156134677839884)) (node (lf 17114325175) (lf 9298023804341949300790) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 936823494652919816) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 8560172046994641551398) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 9002902928456405270596) (lf 2483200005)) (node (lf 92919941079177) (lf 7084324430306089467934) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747652) (lf 882790748511567884) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484269) (lf 8707908114877520871436) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140957195) (lf 1135014319085289502) (lf 1140957195) (lf 1140957195)) (node (lf 16308953267) (lf 100066832859176) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 13154607172) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 1153035863748902932) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5704425491) (lf 963875879145463872) (lf 5704425491) (lf 5704425491)) (node (lf 1548443) (lf 7896026214343152943150) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130537660848177232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 11006574628) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 92368640737296) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 7822320312737077985344) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 8707800026287440527368) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 13153894456) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1153055658179723332) (lf 1543577607)) (node (lf 15772016811) (lf 9297969747952281223198) (lf 15772016811) (lf 15772016811)) (node (lf 7315431437) (lf 1130494775867523092) (lf 7315431437) (lf 7315431437)) (node (lf 1958063) (lf 114358739402766) (lf 1958063) (lf 1958063))) (node (node (lf 25840603766799) (lf 11275624488) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 9298167911833444024360) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 16510050422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1144050111280365750) (lf 9002749780780306956310) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30238650327047) (lf 13423370312) (lf 30238650327047) (lf 30238650327047)) (node (lf 532541) (lf 9371909855430677545006) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 1130537662861443182) (lf 17114587351) (lf 17114587351)) (node (lf 3260681) (lf 8560172045895129923620) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 95667175669776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 9372081002112122585152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 7231790286609372577804) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 17181474884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 900799095143686160) (lf 1044949469739286608) (lf 11208417415)) (node (lf 846771849111306380) (lf 9371900839435329765406) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978771065159878) (lf 85222217941014) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17248919761) (lf 7231799298206673846292) (lf 17248919761) (lf 17248919761))) (node (node (lf 96217938911367) (lf 1135014320024813612) (lf 96217938911367) (lf 96217938911367)) (node (lf 30239992635415) (lf 9371756731943835041836) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 891820488761327684) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711436586065690684) (lf 1107967979624529942) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14429905047) (lf 14362001475) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 9371810779537410097204) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 7231871349203642138632) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375389) (lf 11140530214) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 7822284257551779889168) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 123159664394326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1153011673955860492) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 134155988795496) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3293529) (lf 17181884534) (lf 90119)) (node (lf 88859811120685952352403462) (lf 7896107262643771342864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 139653010145376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 107761535320076) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9740061023700435124228) (lf 1008913528579162128) (lf 140751447720016) (lf 9740061023700435124228)) (node (lf 1062952877763625100) (lf 123155906297886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978770662473870) (lf 1130531059885998102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140753462198480) (lf 738671706507608084) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1187857) (lf 900827139535339566) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 9297978762848117375020) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 107762542116932) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131228) (lf 8560181045397803286550) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237141) (lf 15033172035) (lf 1237141) (lf 1237141)) (node (lf 4228309023) (lf 9371846808334429126708) (lf 4228309023) (lf 4228309023)) (node (lf 843811) (lf 9127264264) (lf 843811) (lf 843811)) (node (lf 3522845) (lf 127554489745446) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3309923) (lf 1098992666072973368) (lf 1335435)) (node (lf 22542605918217) (lf 6715371534432717832222) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 137997836812296) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 7674737324360576057356) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490266249) (lf 819744752982736926) (lf 8781713156148537688168) (lf 13490266249)) (node (lf 1071961176664227982) (lf 95668786282536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 137999849816102) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 81369766494228) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14026940553) (lf 864791194952532022) (lf 14026940553) (lf 14026940553)) (node (lf 1405158271937314856) (lf 9371909854331165917228) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 7305658340891777351716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288081174635470862) (lf 7379409277394614468624) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 8265096208204882935862) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 882780299661443080) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 1153030367398641702) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 9002947964452679057476) (lf 11074084997)) (node (lf 127554691580068) (lf 9297933719155262193694) (lf 127554691580068) (lf 127554691580068)) (node (lf 1044949476249731208) (lf 137998105247756) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438291503) (lf 82472901722126) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 106501) (lf 878296496611885096) (lf 106501) (lf 106501)) (node (lf 31339638579221) (lf 7896107275837910876200) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623812) (lf 16846028880) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 69826975162455) (lf 140747421188116) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12147925139) (lf 13087801408) (lf 12147925139) (lf 12147925139)) (node (lf 2056383) (lf 8265006131814288850990) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 138004547862616) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 135250937036836) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 6715389541134645952528) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 7896161332227578953792) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1098953083654438920) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 15838576696) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 9076734941847163109446) (lf 4764852231)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730823) (lf 1130511268542185492) (lf 16040730823) (lf 16040730823)) (node (lf 140203773452463) (lf 17181032462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961448981879765196810) (lf 783720904101576748) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 846776247694688404) (lf 7822203208151649861676) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426915254343) (lf 107762541953080) (lf 65426915254343) (lf 65426915254343)) (node (lf 1024123) (lf 7231871356900223533078) (lf 1024123) (lf 1024123))) (node (node (lf 10256777044239291965458) (lf 963886874261880899) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 499757) (lf 139649654702126) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 7674476113383164837896) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 8707755005684329529380) (lf 3408145) (lf 3408145))) (node (node (lf 99517145063557) (lf 98965710602256) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 9298122893429356281928) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 7231799293808627335180) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 13959364688) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 1062957271447273528) (lf 548883)) (node (lf 100616656707719) (lf 9371846788543219826704) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745223) (lf 1130484879457419272) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059530792) (lf 127552744914956) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9740205152083120300038) (lf 1134986279256612880) (lf 1153051260938453072) (lf 9740205152083120300038)) (node (lf 11142112669538808283150) (lf 139648580960286) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223377) (lf 11007123492) (lf 6510223377) (lf 6510223377)) (node (lf 7986896947) (lf 8560027921910960783380) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361882121) (lf 11678277678) (lf 44531361882121) (lf 44531361882121)) (node (lf 855784546461073558) (lf 8265006130714777223212) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054346977364) (lf 1130533261996294212) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9335178535360133824700) (lf 9076734915458884042774) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10067542152) (lf 16912769148) (lf 10067542152) (lf 10067542152)) (node (lf 8523341855) (lf 9298167918430513791028) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 9127526408) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 936839987327336486) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3260777) (lf 17180590136) (lf 1089541)) (node (lf 57727112241161) (lf 7895963155152276619294) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 1130534357481406472) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 936825694213242892) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 1008895937332641822) (lf 9597722763) (lf 9597722763)) (node (lf 3557187603) (lf 7379508369780556333096) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 1130512369261789222) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 882786896731209748) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422740499) (lf 12215148598) (lf 3422740499) (lf 3422740499)) (node (lf 516139) (lf 138550008840236) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 140750776918086) (lf 2056415) (lf 2056415)) (node (lf 17249067233) (lf 9002758795676143108132) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302673) (lf 9371657637358869921808) (lf 1302673) (lf 1302673)) (node (lf 175926223028284) (lf 9371909859828724056118) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 7674737322161552801800) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 1044926379995103270) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1071964470836396100) (lf 13221601413)) (node (lf 127554691563656) (lf 8264925058224903012382) (lf 127554691563656) (lf 127554691563656)) (node (lf 15772246155) (lf 747682759824424974) (lf 15772246155) (lf 15772246155)) (node (lf 1958123) (lf 7231862345302922264590) (lf 1958123) (lf 1958123))) (node (node (lf 774698310208405636) (lf 864783498371137576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 7896161319033439420456) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 16846225512) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310421687) (lf 90170020102166) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14295408773) (lf 1144019869408149568) (lf 14295408773) (lf 14295408773)) (node (lf 1400987) (lf 109962840309806) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 17181139032) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 90165859516452) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8265105220901695832128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1153049057083326472) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 2097208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 756694357259911184) (lf 1071965570348023878) (lf 9597689991)) (node (lf 95119232770189) (lf 105563719991326) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681671) (lf 1130534358286712852) (lf 16040681671) (lf 16040681671)) (node (lf 17248936173) (lf 1062927584633487374) (lf 17248936173) (lf 17248936173))) (node (node (lf 9731956871) (lf 864785697394393132) (lf 9731956871) (lf 9731956871)) (node (lf 9002857884217955877012) (lf 9371729710346070769708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 114359611818040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 10066788374) (lf 2089211) (lf 2089211))) (node (node (lf 12282159251) (lf 14228414548) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 8264961099116549947444) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 639585917635510280) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195157) (lf 1062939679261392932) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565637) (lf 7379517363785671557136) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052551) (lf 9372081006510169096264) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 738667308461096972) (lf 16577798375) (lf 16577798375)) (node (lf 3293511) (lf 134154378182736) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1044943972181000248) (lf 1204357)) (node (lf 127005338427527) (lf 117657408552976) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 10402988040) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 882782497342423052) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004103) (lf 1144021517400522768) (lf 1108013059601662040) (lf 13490004103)) (node (lf 131403384971407) (lf 7895981175048344272936) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027399313) (lf 891802896575283236) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 8560036929110215540756) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080250834952) (lf 864790095440904244) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107989974220062870) (lf 7822320301741961707564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778323) (lf 140750642962500) (lf 778323) (lf 778323)) (node (lf 115457101795695841518534718) (lf 1071939182068957206) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 19059081228) (lf 17046683715) (lf 19059081228) (lf 19059081228)) (node (lf 17114341567) (lf 7822284278442500816950) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 140748628885542) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3211631) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 57728185999369) (lf 9371702681051725103134) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 10403020812) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 1044912086343942156) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624270987) (lf 13087522846) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 7379517376979811090472) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 1130538757541249062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 9002902902068126203924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 900825483422752832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 9371756733043346669614) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1044949473161969744) (lf 1728667) (lf 1728667)) (node (lf 17248821441) (lf 107763145932836) (lf 17248821441) (lf 17248821441))) (node (node (lf 1843345) (lf 7084306408210998558736) (lf 1843345) (lf 1843345)) (node (lf 17248559293) (lf 138550679928886) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 1153030365385375752) (lf 7315693637) (lf 7315693637)) (node (lf 3277107) (lf 8781695105466144456742) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 9003056050843736145988) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 7379508364282998194206) (lf 11611234443) (lf 11611234443)) (node (lf 7315529797) (lf 1130485979774369812) (lf 7315529797) (lf 7315529797)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023))) (node (node (lf 94567463469188) (lf 963877533915988008) (lf 94567463469188) (lf 94567463469188)) (node (lf 93091568025198314593337364) (lf 117659019165736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 16846274670) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310192311) (lf 738672808166719510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 13422362659) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1130537662458789992) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 140748494667812) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 7084333429808762830864) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 9371954901322555981888) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 639588116658765836) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 127556503011396) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 864780748316999696) (lf 9076843028238220197958) (lf 10134610055)) (node (lf 130304812884133) (lf 9371846796239801221150) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966907023) (lf 1130494776001740822) (lf 14966907023) (lf 14966907023)) (node (lf 17248936145) (lf 6051207677487115059220) (lf 17248936145) (lf 17248936145))) (node (node (lf 96217938911371) (lf 11544059948) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 8264952087519248678956) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 138004682096696) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436586065756268) (lf 82469278122006) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14429708439) (lf 1144030866671910996) (lf 14429708439) (lf 14429708439)) (node (lf 16980091053) (lf 8265006135112823734324) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 9002749773083725561864) (lf 15101305041) (lf 15101305041)) (node (lf 3277079) (lf 9003056033251550101540) (lf 3277079) (lf 3277079))) (node (node (lf 8412490009117514285188) (lf 9297978747454954586128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 9371954912317672259668) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 8560027917512914272268) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 15838576728) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 140750776483896) (lf 1204359)) (node (lf 8486322021408760414342) (lf 139647641436176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 1130512367248523272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 7674728317161321299980) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13490004101) (lf 878296495940796446) (lf 140753326932056) (lf 13490004101)) (node (lf 855780147877691534) (lf 6715398561528040243240) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 1130538757407031332) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 9932832788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026940559) (lf 12080144436) (lf 14026940559) (lf 14026940559)) (node (lf 35737953542185) (lf 9298113870836938735660) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558312547588390986) (lf 108862053744710) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 9445881521099734106334) (lf 9076843001849941131286) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9371810780636921724982) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 74772696727560) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 9002893904764476096550) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 1153030369411907652) (lf 4630683653)) (node (lf 128104447402149) (lf 7822194193255813709854) (lf 128104447402149) (lf 128104447402149)) (node (lf 936859236700815496) (lf 1130511268005314572) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 1153055654421626892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 106507) (lf 1144003926154002462) (lf 106507) (lf 106507)) (node (lf 16308920467) (lf 9297978760649094119464) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 16845930564) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 1044916484390453268) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3556941829) (lf 1008911880586788928) (lf 3556941829) (lf 3556941829)) (node (lf 2056381) (lf 8264961095818015064110) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1130538760359821392) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 127554355527716) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 9297915697060171284496) (lf 303139) (lf 303139)) (node (lf 614467) (lf 7896107289032050409536) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 9002947931467330224136) (lf 6778560549) (lf 6778560549)) (node (lf 3178809) (lf 13288128568) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 936857580050448454) (lf 2617319431)) (node (lf 15771984011) (lf 9371756724247253647390) (lf 15771984011) (lf 15771984011)) (node (lf 1495239061718728716) (lf 10403086356) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 17114718443) (lf 9530179598) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603750411) (lf 13087604776) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915996881045) (lf 9371954888128416448552) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 16509788278) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050111280234678) (lf 9076536757075279380502) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47830836371463) (lf 1135017065582231619) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389140541) (lf 123156980039726) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 76974940848136) (lf 14967038111) (lf 14967038111)) (node (lf 3293449) (lf 8781532974780047196196) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044026257412) (lf 9371729694952907980816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 7896161336625625464904) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 7674512144379207122956) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 114362497499206) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 900827137522073616) (lf 1062963868517204048) (lf 13355901063)) (node (lf 1062952877763674276) (lf 8265105202209998159902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 999913480043151502) (lf 137998776074262) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17248886993) (lf 675621313871790100) (lf 17248886993) (lf 17248886993))) (node (node (lf 10671480967) (lf 1144008874291871788) (lf 10671480967) (lf 10671480967)) (node (lf 65424633258007) (lf 7084369473998944649260) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951382) (lf 891820486613844036) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719085) (lf 882787996242837526) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 7822320306140008218676) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 7674593206973476683784) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 107763280150566) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9371954913417183887446) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 91268860657676) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 17181769832) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 891820483057057848) (lf 155655)) (node (lf 100617059377319) (lf 8265042144118633463824) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 9372081019704308629600) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760168) (lf 108861046964236) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 9740205138888510980100) (lf 10939924496) (lf 8707908152260916215888) (lf 9740205138888510980100)) (node (lf 1433647) (lf 9298167906335885885470) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1130537656955863062) (lf 1712209) (lf 1712209)) (node (lf 140753462165712) (lf 7231862348601457147924) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9346855575561) (lf 1008901984982138926) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 138001863344196) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131196) (lf 8707754997987748134934) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10134659209) (lf 15033983072) (lf 10134659209) (lf 10134659209)) (node (lf 8523341879) (lf 116560312827956) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 107761266884616) (lf 942147) (lf 942147)) (node (lf 3359007) (lf 135251071254566) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3342691) (lf 127550328864824) (lf 1597579)) (node (lf 57727112241189) (lf 7084306415907579953182) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1044920334828765192) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 891789697939456012) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454313395251101828) (lf 864780749256523806) (lf 9003074085033454960744) (lf 7379454313395251101828)) (node (lf 8781505959233624260750) (lf 9297942731852075089960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 882796796832153638) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 1044916484390191124) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936828446616682632) (lf 963870386754863158) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516157) (lf 123156845821996) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1130537660177088582) (lf 1810587) (lf 1810587)) (node (lf 17249067261) (lf 747687704002871332) (lf 17249067261) (lf 17249067261))) (node (node (lf 10671546511) (lf 7822131135164449013776) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 116560447045686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 8560172030501967134728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 936839987864404006) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3342711) (lf 1153035866970128452) (lf 13221568645)) (node (lf 1044928033423917192) (lf 9371720695450234617886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 876619) (lf 1130531059214909452) (lf 876619) (lf 876619)) (node (lf 1648386740300103782) (lf 6125057700878335901710) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 368653) (lf 783718705078321192) (lf 368653) (lf 368653)) (node (lf 64324987412501) (lf 109962437656616) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544182333624451366932) (lf 1269848) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975031351) (lf 8707908119275567382548) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295408787) (lf 1135012670153392192) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 138004682096728) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 17181212708) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 116561118134336) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 140746615881736) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 15972810808) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 1335363) (lf 1153035867104346182) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 9297978755151535980574) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027382927) (lf 1130512368053829652) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 936826793187803150) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448981879765196806) (lf 878297596391964716) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1098981675319574692) (lf 8264925065921484406828) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106488855) (lf 138001863180344) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 747680007421476886) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044238822162438) (lf 963886881576763476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107757) (lf 9372080992216517935150) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 630578720528236552) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457297) (lf 9002902910864219226148) (lf 3457297) (lf 3457297))) (node (node (lf 125906229469349) (lf 9297969740255699828752) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 123158724870216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 7674521151578461880332) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 127557308317776) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 140750642249784) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 116557896908816) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 1130485978969063432) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353596925313064) (lf 130851279847436) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 9740205152083120300036) (lf 1135014318145765392) (lf 1153055658985029712) (lf 9740205152083120300036)) (node (lf 11142328850567594852366) (lf 9372080983420424912926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750363153) (lf 11006861348) (lf 53331750363153) (lf 53331750363153)) (node (lf 111830139851395719213236274) (lf 7231871355800711905300) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1224988445433233416) (lf 1135014320159031342) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161190) (lf 105564659515436) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549287205854937160) (lf 1130534361507938372) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2089087) (lf 1153035863883120662) (lf 2089087) (lf 2089087))) (node (node (lf 1302683) (lf 16912449603) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 138550545711156) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 127552476479496) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 91265371144230) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3309929) (lf 1062977062656868408) (lf 872488965)) (node (lf 31338833158153) (lf 8264898036627138740254) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 1130537656016338952) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501029) (lf 8560226075896518934540) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 1008913529518686238) (lf 11476770955) (lf 11476770955)) (node (lf 7717953587) (lf 7822230227550390878248) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 91269867700262) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 1153029266679037972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (node (lf 1007679) (lf 139649520484396) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 140754334302278) (lf 1826971) (lf 1826971)) (node (lf 17249067201) (lf 9076545771971115532324) (lf 17249067201) (lf 17249067201))) (node (node (lf 1581215) (lf 6346436645261274316816) (lf 1581215) (lf 1581215)) (node (lf 175926223028280) (lf 123157516910646) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 891787498916200456) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 1062940778773020710) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 1098986069003272260) (lf 11074183301)) (node (lf 1400875) (lf 95668115193886) (lf 1400875) (lf 1400875)) (node (lf 5436432397) (lf 10403037198) (lf 5436432397) (lf 5436432397)) (node (lf 16040943791) (lf 7305649321597894688782) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 878307491728326696) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987297813) (lf 116559507521576) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 15838961772) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 738672806019235862) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295670933) (lf 1144019866924638272) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 9371846805035894243374) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 17180876888) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 1044925280483213348) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 9297933711458680799248) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 117660629778496) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 1153051256106614792) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 108864805060676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 878296495001272336) (lf 1098987168514900038) (lf 10134560903)) (node (lf 130303739125925) (lf 9371810767442782191646) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624729743) (lf 1130537656821645332) (lf 13624729743) (lf 13624729743)) (node (lf 16040960209) (lf 1098956382189322254) (lf 16040960209) (lf 16040960209))) (node (node (lf 96217938927759) (lf 878307491996762156) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675319459988) (lf 7084360466799689891884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164807) (lf 10402594872) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 10067050518) (lf 2056435) (lf 2056435))) (node (node (lf 14429642899) (lf 14227767363) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 100067638165556) (lf 16980123837) (lf 16980123837)) (node (lf 193520556769360) (lf 90169080578056) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277077) (lf 1107975676206186532) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436549) (lf 7822239221555506102288) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503794375) (lf 117661971955796) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 7231862344203410636812) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 135253889826896) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1062958370958917688) (lf 1335429)) (node (lf 6715398561535624495238) (lf 123154966773776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 16845438984) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 936825693676175372) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731907717) (lf 756694358199435294) (lf 140753058463832) (lf 9731907717)) (node (lf 105015105872015) (lf 8264916056523206393896) (lf 105015105872015) (lf 105015105872015)) (node (lf 1843409) (lf 1130512369127571492) (lf 1843409) (lf 1843409)) (node (lf 16577880275) (lf 9002758786880050085908) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 900827139937992756) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 7896107278036934131756) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 140754334285892) (lf 778315) (lf 778315)) (node (lf 141304358953199) (lf 1098960780235833366) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 19059408916) (lf 17047249022) (lf 19059408916) (lf 19059408916)) (node (lf 12819292335) (lf 8265006136212335362102) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 17180983304) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 7674728331454972461094) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 891820484265033796) (lf 1409392645)) (node (lf 10920724715757726105608) (lf 6420241643651337650206) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595131529) (lf 16845471756) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 1062926485121859596) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 1134996726899245086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 7822239234749645635624) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 1269816) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980596) (lf 1153030366190682132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 7084369475098456277038) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130531063778312272) (lf 2056395) (lf 2056395)) (node (lf 1157564759124213952) (lf 108862657576996) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1843393) (lf 7379454313390888255504) (lf 1843393) (lf 1843393)) (node (lf 140750441922748) (lf 139650191573046) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 936823495189987336) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 9003056034351061729318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3473789) (lf 1153049061109858372) (lf 1105927)) (node (lf 15772000427) (lf 7822230222052832739358) (lf 15772000427) (lf 15772000427)) (node (lf 5436383245) (lf 1130493676355878932) (lf 5436383245) (lf 5436383245)) (node (lf 2089199) (lf 9529917454) (lf 2089199) (lf 2089199))) (node (node (lf 94567664820356) (lf 1008898686447255592) (lf 94567664820356) (lf 94567664820356)) (node (lf 99517816152213) (lf 9298122875837170237480) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 16375832692) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805189939383) (lf 8560027923010472411158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650327059) (lf 13423108168) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 117659421818926) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 1130538761970434152) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 7379481334988652527632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276696404162) (lf 138551351017536) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 6051198665889813790732) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 129755526299716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 864770297789153296) (lf 1153049061244076102) (lf 11208351879)) (node (lf 130303739076749) (lf 116558836432926) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 10403102742) (lf 16040648847) (lf 16040648847)) (node (lf 17248919785) (lf 6124994653782087483412) (lf 17248919785) (lf 17248919785))) (node (node (lf 10671480971) (lf 13087637548) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 98967589650476) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 138005084799032) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 1044917583901818902) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282159239) (lf 14362001443) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898681516) (lf 105565196386356) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821469) (lf 1153011673687425032) (lf 17248821469) (lf 17248821469)) (node (lf 3293463) (lf 9076843009546522525732) (lf 3293463) (lf 3293463))) (node (node (lf 8412526037914533249156) (lf 9371765723749927010320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430036103) (lf 138552693194836) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 8707601870102859120652) (lf 16040911015) (lf 16040911015)) (node (lf 3375445) (lf 15972810840) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 114355115524152) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9372080975723843518480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 936833943771676680) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 882782498684698636) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342585993) (lf 783715955963707422) (lf 140753461166168) (lf 11342585993)) (node (lf 1071961176664260774) (lf 7379481348182792060968) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085524113) (lf 11141341222) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 13087703092) (lf 9731940489) (lf 9731940489)) (node (lf 11511056563710617616424) (lf 9371900847131911159852) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827037) (lf 138001997561926) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 91270471270436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1288063580368977934) (lf 6346391609265000529936) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114325167) (lf 7896107283534492270646) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 140746615619592) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 1153029267886997542) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 936856480538820676) (lf 4630814725)) (node (lf 128104447402121) (lf 7895981169550786134046) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 936833944040112140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930598572) (lf 6051198666989325418510) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020038157) (lf 1144001175226966046) (lf 3020038157) (lf 3020038157)) (node (lf 8929043885775664726162) (lf 105564391079976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 13288824902) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041811574325428) (lf 1062930883168370708) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704425477) (lf 1008913531800387648) (lf 5704425477) (lf 5704425477)) (node (lf 1564851) (lf 100067235512366) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 140754334384208) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 129753378816036) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 9371702673355143708688) (lf 319523) (lf 319523)) (node (lf 680003) (lf 109964048269376) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1153035862943596552) (lf 15906709733) (lf 15906709733)) (node (lf 3211577) (lf 13959299128) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 8560226107782356140102) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 7822239229252087496734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415751) (lf 16845537300) (lf 14027415751) (lf 14027415751)) (node (lf 140203773485231) (lf 127552879132686) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25840603750407) (lf 1134999476013858856) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702859460773) (lf 138549740404776) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653250196) (lf 16846340214) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1112522164304265398) (lf 1153011674626949142) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447049751) (lf 1135017070347386952) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 9298167915131978907694) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 630578718380752904) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 1153029267752779812) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 7084360451406527102992) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276495052932) (lf 116561655005256) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986864231) (lf 666609716570521612) (lf 7986864231) (lf 7986864231)) (node (lf 3260741) (lf 13288276038) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 954842291477438480) (lf 1071971067906162768) (lf 13356032135)) (node (lf 1062944631225090188) (lf 117658348077086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071971074081079438) (lf 1130511268676403222) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1153052362330144976) (lf 9002686729286012026900) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 11745222791) (lf 1144021519279570988) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 7822239236948668891180) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 1130512371275055172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719069) (lf 1153029266813255702) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 100615985488007) (lf 1135024762163740739) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592287) (lf 7896107282434980642868) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 8707610875103090622472) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 108862791794726) (lf 3440925) (lf 3440925))) (node (node (lf 88858040197222780681601030) (lf 9298023783451228373008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 138552827412566) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 7231871351402665394188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178841) (lf 17181802604) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p36804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e621483daa43313bc29d47758ab214ea280c775107214023f2d1ad24321f9291bc5e107cd48d602480cea46721343ee920aa463017c2f24305860a0c241a951b18eba46c4323522f8afa466a423c7cd108d208642688210b1108760e3821ca45b17bc214922b8b8618728d8c8131075179e0df805d011f179c8d8408d811a000404752298d221bf435a52278efa1e22912c25b06a5467e8cf87dca44700d49055221837e17a410145e58776179427283e8a43f17341ed483190621e928f8c2f5059a1e748f8521d8bba0bd48f8919d2429486e904808aa433212c3ab808aa42f204c3d152158b56182a907d20f0c15484e305921187ce483e8c88828a41b167435a520b877216e425e83cca4131d7c3e687ef07cd0f961dd83e48a030eec3f583e489ff13fc2948500a40f12a427e52058d2217342d35203897e0f32900d1f902cd437e1e090dea3ff00d404551fd809246e28fdc2ff23e120c63e688310c0d058e1dd83e902c647e617787eaa3ef476402f882f011647d6409875c862b17e403983fa86270c4c19f8314a31706f48c551f38d6a0adc35c51f1837e47ba3b1c8450ec547be2ee8067040547b60df812b05ea080c0b387a18f420bbe41c877485d70bbc19b82eaa3d71b9c2a4838d0e2247a686481a2a3cf15641f684f8a22301fc88851e582ea157427e51e38abe195c38e511f873e447a8f0c5250a3e0e6c39051df838a012c0f846bf86fe152c8c046b98d7e163c35c51dd8dca030c8be863104d6215c3d6c83f0f59476e241847b016a040a8ecc5db0c15475e2e881f8a3ab133429d51d38d221ada8e8c6910b9a1ada10fc399073a087a8e7c3970619473642587e507cd07660de803904ca07628e5c691237d47260568102a38f02b406846e18dda1bac39b46dd8dba165c37051c5838e470e2fd821ea3830e4489043df878214f41ef47cb90ca0ccc3ec87ca8f7721243dd51bf8be61c5c36d51bd84fa0a1412a80cea3771b6c36c830b09f546e605680cea36f064c06751b589561a72421c84d108546ce0e482550055466e02f919aa3630bdc10151af803e169a8d6c5e907cf0eec1f351ab877601ac1f451a985660d4a8d3c1c70bee169a8d2d0db0ead468e2aa847ca34301b48c447958f2a467e4268758a33b436c414519b87760f9c04491998fca465e425875699ef33dc1648c6e8ff721243fd51958b4e1bbc34b853a90a31bd43a5c8510e96205c2b5519387760f8a8c8c84b0fc9463e17b8ab4a31b06f40ec46f78dca1bda37ac6e50de91a4e37786930a75462e16485b10076076a3dec5af0832182a3cec3210f3a212c3de518984a602cc08151878d621c228c2c1750aba06aa06bc56307421c8a069c0d30026035a8c1c48d022146068bc856aa2b30df48ac517f8d5a1a9c2d3517d86ce18c437d517b8ada45e61d69177903620743ea5175872a1c8a8b9c56b0982065a385c6eb0e121c2c34885c70b4d1cf602883d88e77003c39e873aa2e315b4389916f90ba20528b6c39f0e4945ae2d881d8a2d30e6c38f51678996133c29d51658aca06e28b1c755034145860598291020544f600480012279457e15d8352a2bb0f0c21685ef07f5456e159830ea2b30d741d647bf8f361efa401c37306ea07e23a1c7431006143a392c6ed0e491f0641c87c0a2af0f041ef515587820714029802aa2a70b6416f8352a2a3170c1eb514f8b920f5a8a6c5c907bd440e003800122051db6426876c9067212c419514b86d606e28a4c4f10a75451e3cd882aa28b174402983daa28715e40dc51038286440c287514190021e6e42687948e931d243cd40b7832602da89fc105037144f62d7860b21fe0f3289dc4a9030544e641691379072200a885c2cd170d1e1e8858786a25f119c89751358046060a892d1250f0d44ce32082a28eab1e1c3aa9131902a15b2897c465054544b6376821f0bee17ec392512b8bf60872894c1c7043d449e08082a2a24b217c40a5123828e0534015512184a60a8a88fc6ed0abe19a4391511d838e17f410f476f90721dba88dc6910d694466882850aa207440c3b651178cf619dc7f351158dd61c2a889c84d0fb944462fe821ca21f1df440b47ab90a61eaa886d0d3102d442e42f884e8ffb1c9c5eb474d8e9a1ff23f0c7e110261e62884c36d21e1441e28791058fba440e4268800a2031ee4424877e8e3f1bb438f50ff8fba21344154b4387020e2c5a148558f72212442a50fd84a60a7a87dc58b0db543e685d8858a1ef02e431690f0a1eb17cc36d50f38392072c1a950f184a60a0237cc6e50df10c061bd83008e9f1d3c3b38110a1df1f443bec8530ef91da687183a88ea31d443b450ed83be0dc413d47b790a61eda875c3c5078e14ea874c1370d3e1362873c2b321cb094c1b88352a1c7434c3e850e186fa0dec59c430185560c0286fc5cd07b943763c990db90961e7286cc8650faf0ea43a9c7530fad1ec641f87b08f5f217c3d750d7825e00aa86ac4a909b1434e4298850a1a30dfc1d690cf834a43363e790cb90be1e1a864c8630f1f20743c7485d90be2172863c37104f9431642e885f0f9d430e1be90c186b642fe1d680bf217b1f540cc90bb8ea21e0a85cc0bf033242de08890b58efa214c3b243b1818e03044e643af87620c9c1d750b386b6065a858c54b06fe068a857c62b069a14ea856c44908f5) (ReplayFast.packedGroup 6 0x3dac7b78f271bea3d3226fc061140e137c0848def1bda37e46fa8de8940f3ddc79482ff140d137e26f8f491d0a3d4c79083b90b5e0bfc76e44df89be3c8c7408f2f077216bc17c8edd89d2492226fc2f50456137c55a408f9dae3b3c7688edd1d9616bc031808e9beb16bc0474dd7a2d601cc85c8f5b1eb210547b54b9f8f221472503c4e9173d183e9578047031642bc90283db07b2173426c460d8c1e15f430647e989ce0f943f582ef247e3a0a070c18b0fd20424070809f140e3b2c7948f271e42461c93f4a0780ca46b43f787a51d9a3ccc9238f3c8fd337846fa8de91bae37b46f987a184560bd427387a081c3281450380e11d96139c79340e180ca46b43f787a501c2139c7a692471ed503863f4876300ca378476a80ab09ca038476f8edd23d61c5c50652b39e9a3dac1158f26a563134c86f52af80e6011c956c3fb0b160f6a955cbe302be2e82954c07321714a9e79b84071e754a962e183da992f158c0d54c95992a325c29d52a39e92115c6f64f5b883e104c7ad52a1a51a16bc01e882b22260f327b2d28b1ec94a7e2258480a51b16bc304527d8bea0fea931d1ad243f485c910521d8b920f6a902c5290a6211f28fbc44b0055477617886e2a3773cf48c3c22b1e3d45f62fb821aa2d745ac7b083ff1eb145ae20984071ead42be28f90aea25b1dbc00751118bfa0fea85cc5ef07f542be291847c90bf43ac93e48538782498a425c5fb23752126215921e82c701a40b14845882247da420c3652171023e2ee808e907f0174422483980d64442413c22b243920961b391dc9047071c896481d8de242ba40dc3c12409204e0de916a90231b948be480f8dd6461a3fec72f0ff907760de81dc83af06f40eb41db837a076a180c317060108160df820483ff06fc0ff43e987760fa2100c1bf04011c5637387148e231b9c38843eb87760faa37dc6e50df51c4e37387128fb3106494647918fb21e423c2c7d90f091dae3ec876a8f8f20743e347cd903a206a3a3c7cd0e8d1d7e3e6875e8e8b204c3a24805902620123f6c8130fd91dde40987768feb20fc3fa47a7907e1e9a3b3c83f0ecd1ee642487b88f6b214c3da474190a61d023f8c8530fe11a3e42f868e8f93217c3e442b190720ac239cc84b0e711a3e420868e8b13209c2c4480d904a1622405c8230b111476408851c9013203428e47c9901214723e3c80f0a391ed6405851c86671f2419947418f8e0cca158c7b50561003e3a0800e8e7f1cfc00747398e72003a3a2c745001d1d1e3a3800ea44301ac910431587860c52918c40f2461087e0e3821ea3af07148eb51b58dde46d20ecc5b703b1478e37691e2a35b01ac8d65185831e46128c5c23123151cf61e0873ca2eb1bb48ba4803838a200a8a7c3c1229d45361e0914ca2a30f048a8516180ee458209ac19102691a76377869c84bf072412f471d8dda1c72390c6ed0e411c8e37687228437071c10d4219838e08620fcc1c503f107de0e281f683e707140f941f5838a07d210bc1c7042d0f661e083d88c571bc431547098dd61c22383c6eb0e0d1c16375870487f70f0c1fd42bf83960afa25ac3c7096907c60e281f08357063c0d5470d8dd61c3294ec3690df10f6e1e083da87af0f041eb512b80f644aa94dc55f243149962fc926481af1bb406b511d80fe44728a2c3c122894a667928f570bba0a12907c34706820c3a1f1c5db0776483c1f15297895213e294ac16b00550a1620c919c84ff09fc19c8284a527148c240521f808e0f0c90f52918cb61a0a8f7c0dd02c11e8603381bf247e1e848f752038832480a947c3b90b5e1064924528d807a480a945c5c92485439e1cb90e68f071e0c199881d0f911e963e687a4a48f08ac92352898a4213e2939c5f324e547c631085a6a33b00f43de90ff2405211e11591f08ef3211c3bc408f8456023c8ce860aa257071c185912aa50f1cec3f352858a62140a92ad25502cd1fe642987f8a4070ee42d79202a50706740dc5281a1de0e9a93fc4e7158949a61dd92688ebb204c060875d011949f6349853b026612d293dc02302a54756098853a89a313448ea5279837e0a2c10043cd87720f3293bc46d0a75080e0df8202a48f06fc2ee9246a4eb0dcc1a952738e2e1b62938c1070111470e03d81c70616470a914c5c7245149be2ed83e6a4db00c4045526b81f200aa934c4e707d14846058853aa32f176c9084761a32e1d8290cc66922d913ce2799218a4cf11d429d5265878601f427b83faa3db019c8f6526380a20f6a8b8c54922e14986268818ca4bf0e3c18844838782170c02383da88ff11fc2958482908b08a417b879d011d20de42288368f8b217c3e28332a4bb04ac92dc4bf007a050a92cc5550af5494634886d8a46f494491b511189ce444292bc2cd0986050a3f2c0310fc944461dd9110a4a70dcc1725111845217a492982f5244127b60e3911089bf027c4f644db89b6148426f484d80d6213292ac7790f9a201a1eec3c107b9494e90b83e8a4a3038c3b187e8a49f14c429584f8a49b170430e524b8be208fc21b922aa49300f425f812b079a059c3ed877190961dc2923c2f50405491629884f8a4870f0402683daa4830a1c324484d8bca485c047c1bf011d1f763ee84bf109a2004289523f8256059a91ec5990b3600aa90bd2170fd948e61e185bf009a48e291dc05b0115)) (q (ReplayFast.packedGroup 6 0xe3438890c90349215642a82d4a5fb0d1c13e52fb8952135297cc34104f94bde3e38862a5eb0e4415152f38d8e1c42977d2ef08b94bc61af80c7033705040cd52ef8fea1e02976c4d925d71354028921ca5d3055436083109bef081c14e4d69818e18c46b48df7045e3862973c5c503e54b9606180db034a460c3b3878ca333017420785e9011646641f45107897e00f488383cca5c7171402281f4a55310c495452e1a5860b2c3df47e1807e4b0c3f0920aa4eb01d486b52038d761ad415992749e9301dc7a4519f806249b48cf9202a2a7004c059915303ed37b603b8deca5bf17743de48538b86214a923c0310836491a96ec04b03e94b6e3e783ac83af0b240eb52c78ba24b1a96cc3530d2a0afa96bc5d100a647e296ad1f501094b4e02785cf05c607da968c04d07b14b3e2e8805322ad466e017919aa59b097c1a946298c52097a2c6c59d0b1a1aea938c02f00b249c2965c0c101194b262139144a58f014c1ee4f659eca076a7adc28b1eb547368e68792a58b170c2199242a563014495848098fea2022909c23d24254ade2e192b6a4cf11bc93352c385964b0a8d2c5e3005e041c8d252c38b76076a960c5e1005e04348cd52bf829e0ba295ec2b306211efe3df83209ecb3d940a152bb809a4a9295cc5e300ba042c8d2c28b0112469410052b788520f6a95ac5fd04354ace2f0805f005e0434956c3e72332021a953c03d0592076a951c06705ea080a94cc5cf03ed451e01f840303b6451c8ec528f85660e5c18852878a3e13f293fc37121e149ce0a790d4a4d305bc09a525d848201140389212a49317140fa477589521dd23f1c03f0b7a491c16487e30e92076a923c4bf07994856273840707d1484e2f885c523f3087410d81f721ce07d28f7c5d103ed46ee1a08280a30f011c21a80a6a2fb17440fa516b8fd2139c3a1c7430fd543fe09580ab006e0eec94387e89eef01140f84f6f80e610c40534f658ede1e5a7b1c047086e029a7adc5dd045a08027abc05d045a49b27a9ca15142e3d362828a0e9e930a6c797c5f7225137b614d917c904f12cc34c81348fd301a4934460f902a15aa047ce490c1e37b411f80710be20874178808f07fa062c0c4882700ca3cec3f48ecc9e530e3c1db4e3f8ad61ed440b4ded9bda01941f0808f07fa10ec0238f3d1e76176c1f387eb232244dc4148e3f1e7e17248ab84b70312143c2738ecc9e4f0acc1724ed98bf6086a6f6cf371e76183c6f689ed05e2023c2158ed91e793c8612d85a69db3062c04783fd03123b6276fc2a3068e096401581351dbb14a429884809db33cd47998ecd1d0616bc03087d9251e1f7c88981630ede20ac7a3925d059a3d0c5a586050bae3d02073c21f1ca1039687f860c800b039c00280e49da714bc29c847c9d9f134c8ab4e858bb616bc9094e53863a2792728c5610355393e31480af04bd392e87f86048c1f392478f808f07fa06247288ecd0776062c30784370bd246b479a87e70fd61fbc17791370f4a393c2738e4b1d05394604781890c1e209e2188f368c1f0ff418a88271d9a183c78f48279e3e0c5403183fd1e763cdc21588271e79393e03181bf0312062c7a68ed51d160bd4095803d040a47bc39d4e4b897e143a723d1370fd537e62f284e51bf1390e29f87049c7f16ac3024df98fd644dc2884df580ce491a6f9c7c90ef51f763ee87d8904f183441490db0316177441392471da20a1473a4ded814a023a6f0c53d09ad05660ac873a96971a449394b3987fa1832413cf4f0bba2ce23d0c14902691cfe2d6860a8c1f37a479941639e7613a47a240e38ac20e640d540e181c2038a047cde10c1e023c020818902c61cfc7218e511c9e139c034818b023e38fc5de8e4b1c8e0bd42f4923f23f20fa239fc1631bc2183c04780410312062c08f8bbd1e6e3b3479d806509ce0f943f582ef1e663c7c74182f5247d058e6f0860f011e01040c4816300e21cfc7218e531ca2393c2ed84e700d20fa48c88829023e029c110860c8e7f058c0388de10c1e023c0208189023e029c1108f371d9a3cec03284e707ca464479e88290c19058e6f0860f011e06240c5811f02c6390c71f8e4b1ca6391c72887a11c9d058e23f873f1d9e3d2c7428f4d1e4217a4273812b140a058c06d865b16951cfe6f68061104e3c947948e811e4e139c2ed812b07ca28143f582ef247e0bc40b180db0cb61cfa413c06105ea209c959822b1ec63a348d684e71be31fac177923e904f0bd49318f631ec23a244138f65253137b676a8ed31cea3b5c765822b0bba46b414291911da220a494592151db137a617a92629bc301cc88890b9011e010408f8245014d375e2408dd18162033a59ccf491d0a3d3c1428f4c8e7f2ce40af8b4a8c1f3ce46eb860f0e7d2ef611f8071014d281e2f692508ec70d1c186473fa54e3ce2307c08f008201cc95644df857204d218ad1bb1e6503863b1873e811f183c79c808f1ba2115c726408f811e3ce43078dd70312281c954831500c2038427392a3177a137c5024bbd89ce062c04f81b3158a2ef418d87e881c33d5c22b8df0811f3ce40c4860f011e11fc26f80e1140f3d6422b8df289bf04246f540e19bae0c54030818b1e6e139c502809f012206d407085f7043a0bc43f443159bc2115c768408f9e72183c6eb818900e60c54888818b0626023c03084df1eb2) (q (ReplayFast.packedGroup 6 0x12fc65d49278a5e14d427d834306920c3463b896305ea331c65f84e7012a06440c98927125200aa4b1c5350a4e135c0c8819318b232bc6558963194d27c6110941117ba31845de80a700da01cc64f8c770a5e14d427d834906860c341a682f5053a331c65f8c4f09ce34844f84bdd98a22f745de8071023e1d725eecca317ba318608f80910eb931466778c6118f6064429785270a6a064c21b843109ae339427d8ce912c712fc273896712c602540154bdd98f6019c0df8cef18c214bc29a80a700da01cc62884fb19d2139c2f48bdd27d64a2c6768c39080e43fa5eeccef18c2149c29a84d719ca12fc2008bdca81f503ca08c01100821d72a07cccb281e327c1158cb6a81f01c43ae811f236d503621d80a6a7db06440c993eca81716840154f658b760b3c7b25409818e270aa03c34d0676064c06780d3009609f2a02c1210082029aa01c1910326071c03f802aa80309f406953ff846a02329f0c19103264f829fec3fd010d4fee2a881a4a7f316ac1168608a7ef0da437d4c8982be1b1c64452b580fe4ad29fac7ad0fa54fce0c781b8a7e30e940dc514381da049a896c18f2285050e8968142a333139c8cc53ef8bd20faa9f4c5e923d920e63ae834d0a5e0d0c29a8c351072313c0838c1500de01c40398c77053a32fc66384fb09ce348664f8c7706860d240c78cb7061a0bd453080db167520e6036807900ee01d460a8cbf193e31dc663840f107232da684cd091a42100c20c8d1c9a1333ec684840d1a0934869f48d20a7db16442c9802aa7d71724023843507b54fa62008d40a7cf0f0c23d53e58cb60a7a9f0c1c5008a00aa9eec34d0686064c0c7810308ee0a7a9edc0f3024d4bfe2a892fea7ab05ec0c64c33806600bc619539d809e4e724e0c0c713814b562ce863ea417017c1f451f18c42469a3aec75d186a4b546658cc7196e4f7460a802f046a1094965875923ea444c3cd882f23e20f041e18cbb197e176c3de51f1a7aa32ec2d7920b25be1ef49ed8cd7193e17542eb8cdb0b8e1a440e391f119a54f560c8819322aa4f54646802b0b62071c30585dd193d4f7696a8ccb196e30d41a6833b27ba07140e3827b191a091411880c711854f7696a8ccb198e32dc3ae93dd27c206440c9802b07820f0c65d8cbf0b5e062c0c48c5d18ee139c88353e1808e01140218cbb191a317411887e2a7bb10649ee93e0a7c70f041e18440a7c30ff420c93dfa43a32ea9eec04719754f6e2ec860aa7b316bc2d88cbb00a632329ebc1e904f54f560298051191a462c62e53d380be08bc04553d18452022a91ec191032648f29e7c5950c7d4b5696a875ca7970bdc55553bd8cd6334a96ac67719c11d769de8ccf186a4f2c65d8047182a014c646802d069a0d0c663875d081e10842128cbf1986332c23385ef225e313c02c810725aa0884112821b193d1d760238c1500a632349e6875d03b14f361178cb6a79730d422d8ccea793106c66353c787fa023296ac1d925aa1e623aec75d0f314f169e28d19084234729e2c40b081e34c241dc7ed10754f0e2a59382a78317c410d53bf878612129dec33b069a0a046678c35277a323413281910326116422d8cc319760f0401581c70b26327c1ed843508663054123822511854ef661a8ccf0322064c8aa845b19754eee051861b087d4ee62c8802aa76f0dfc1d5480f885610a412347438a820dcc40745e589ca1d0c2f253b58bfa01fc96b53b3818e06629d8c20704954ebe0a7818ca75b142450449d793b214244eb53ab878e0f0c27d53a98b92171c26a53a78de24e96313853aa74707240e3829ca743152437387b4a73f12a426b539d85c60a929cdc25905454e6631b86330b4d4e5e35486af0b4d4e562cb858b0d754e4e9be9391a21e15aa9c7d37d271b443c2b6538b8ade04443b5c76b103d4e260418114a70f18441f9843aa70b14c429584fca70706949c0d1250ad54dfe42e90cb071a4d4c0d2864101b21212942c559250a12129bec365017e06629bdc5490a9629ba9bcc20705414dde07683f708fd4dd62c585950c7e1a0a9a1c359268535ce6b98f73045a3caa152c5cf03f10a86152834105414dce079865b05454dc639693698cb24da29aac6d526a94dbe5c083171741400e35c9002a6db483c14f536b87361b7a9b4c39f0e454d9e8628710a6cb1ebc14653638bf608629b0c25110494d7e2588134a6bb0dbc88a535b8a4213f29acc077042d4d5e4f6847ea6ab05ec1885353871a15443895351828a052c015534f8ab645d29a6c44b016d4d2e2e581f4a60b04dc982513381b244ca9a4c55f22e907ce2e581f28f671e3c3d95347840e0a7a9a2c1f30b9e172c386534384a209aa9a0c6310ded21563518854a67f126c32d80f309014cf622580eb016d4cee10891cea6731b3436993378c7218d42d353358d3e4a72999c3810e214cc61b186a30df14cae065932aa65f094c079932d8cd20e7c151532b819200aa994c1df04854c9e15982e8a1c71da437c43a98752438c37d5325829e136242ac36310aa1be2991c5cd07b54c8610c911d0cc611fa98fc5f704314c7632c839f053e01dc151531b90ba1c4a98cc4ad02694c5e1128f84a62b0a04989c27b2623172c0fb530f86d218b437d530d8dfa09f2985c1df05cd4c2625484faa60f0fd42d353058d3e0ba2981c07700554c0631d9114a5ff) (ReplayFast.packedGroup 6 0x50ce0269156a8631a5c2d3542f80e2085a12fc0b304bd50b60f4827ea857158c1d08724a85319942d354278d9a169aa12d29d026e1a7c26d54238cb2508630d8682a83f02e4938541da7fe4562a0dc54f034950661bf81a4904b4ffc1d5432d86ba2044412885b065a505e3a983aca82b0e641a954138f5a4d0aa08c1df19ca0b92a07c2570c554bce30d92f2a8070ebc9ffc7d127f31df465753df82be4f762a781a2a7b304dc26d53d386f642fa9e8c7d1279b1df49be53c983ce09329e2d37d0f0a216c40853bd856605cc1885355a1f24df29a0d37d16554c2e1a38282a60b04dc0cb53038c9a194c2d352fd89261a1a979c0a525cb077c12652e38ab2120296fc37103d64b5e129827ca5930fb427f464f8c9e19542d351538326454a960c38925c945c6373917098c310946304c338bd230ca5eec23b17b94ace2ee93f887530d741d4523780ba4f428a3c40f27a5019603292369d0b16f48a347dd88321f72502c4031d0916ee2dd8a04a55b0e6c9aa52a784564b7a951c37126153d5e2128f5683af00ec0eb521588164aca7adc06924291ba602e8f5a8d1f1ba434742b183860ac2946c365276546be2a891aea31b0e1c8c6527186d2066262ec07318b9488e20d9222a4730d9c9a04ecf8ac23b3a651c5cb194531662e68c58a45f0f0ca01517d80a645f290bc24125c5120e21b8482a22301fc88851d780a6475a904c38d219621742a891af03461b040aa84fca3fb0eac87793b2a3f74514945827aa39b216c3a99158a35f0e3438851a586d21df48698197260a4a728cfc373029e1ac4174519b840e473a8c6c54d25e543fe2a890cb10ba068c17c87109d9f0e7408081aa9c9715242b54df7856a3382690c72f22e931162a3856a98873114621853a81c706040714d1986360eba0a1c0ab006e050a684c56b1a0b45bc3884cfb872e37da677c56307421c82676c17307320c32674c65701ad33961a3833703be09f2670c29f054602b49814cd786e24bf41734cd386e2077c97e930a99970304663c3691987066465fc78510b61bea655ccab090132ee3aa81a4995f03040cc4caba39201e423d4ca7873e196438f4c978742325a651c04b04ee07e263dc5c723e1211601a85af108931de08c91fc98c316bc725922298bb10bca024c5980a23b3a627c2f105ea0be472a8e63189b17ec10e4c398862120a61ac03f0b7a0f32619c7e9242e4a8a5eec0710bf64b5a3ccc19103261e62502c2cf03b5080603a818280af015c1008c14924f249c68e8d19082633ea493c9271a0a101c680492788020ffc698420198c2504410091b70eb9080604a8ccf0a5e14d4493875d107201cc03784fb0402332c65f8c77198e2f742738a0497bb34249f58cc30812107c68e4201924e1d74667866b00e60802493d411236d21ee0c484fc8eb300fc2de918c840314e4297806d0909056603c93dc811b00848d7405780ae330c6678c39011a32fc0ac8927040230d49608cd30cda3382100cccf1872023465f815900be249c0c98bdd01aa46dc1308277020a323404487590f3648bc8c64057999e19e402b415987fa10149ef408d9872333c0468cc70842106c6618c7b197502366198079189e0f0c61c940300fa31dc64f805d037e0204493818f040220e461a808d005e02ac8d2875919a6119409383f707e228144d2887b02b1080661983c31872500c03c8c9f00ba015c667892717ba022c3ab90db04024ef2619c3c31872500c64f805d00ae249c667819103261d740158bdd2472071465d8c8d0b7a4f2404587590f3630cc8c64c3980221d740268cbb279200443ae804918ba012c646804d1976249c65b87e3198d1cfe2de92a680af333c02b873f07fa4a2c62c473f8e7e332a3ccc1c5009600aa39fc0571872329c39f804d0092249c65d8c5d0f32313c02c919f198d1e6608c892708ee334c2eb928d10561e6c65180d28e7f30e41e19403194e015c493819301aa46dc13081050e7e204c3cc91f50112017402c811918991cfe66781930e7d329e02b8bdd199d30e602b8927199e064c65f805f0bb630e45ee80890eb247d43cd882f194603549ec86089947249c667826104ee204c6464bdd83262f7261cc05f0326041461c802d019d30e60828193019e04142ed8927009632340698261239a204a619c26101a92f7601680330e7f323413b80d480af1cfc65f875d00ae20e44938ccb0822176c8cd85db082248249ff8c388e7f1cfc3ae807f17ba01e40088927199e119463d8c33193d31ee213921c9867334c619875d00ae20e410087a323ea022462ccccb083a32ea100c5e304020a2c6274bdd8eba01e403f8057124e1cfc23292c919a632ec64f8c4f199630d420e91a48e7f1d7403c807f00fa007c4938ccf193e313c6658c3518ee330c2ee802f08464ae49388cd30eae47d431085f521b620bc22b91fb1976336c40d873f19ad249e6678bdd124e30525eecbdd18a3332c11a8cb697bb19ac669892704422f744b18c150eba314403f8cbf18b219e49e24c598bc2249c1108bdd12c6305461a802f0eba015c41c92ac98a3327c1148cb692c7012c4b14bdd924e30549e68c8c93e314e4297915d0901258e2e5827703e9249e0c4818b281e5044110852f0a6a2f744f88437086213ec4938cbf18ee14d429384d7198e064c0c88071038e00ac273896718ba)))) (q (q (ReplayFast.packedGroup 6 0x46caab6c3532ad701d48c450c984a60a7487e80d90c8243249fd55698e5e0edaab3d4510be20a7aab2cf8926b23992ab1c0711db15586151829d0bee557e038821caabb062c172555b9c1636340838e5caab31df40ca555787fa182aaaac24d048a01c48e24f2f80e23cbaaa9c3a5125543268649352aaa3094c893554f873a439296fc63925bd449e1ce9126aa9b0d1c172554b8ab20e6c36a9538aa874c7caa1554988b21beaaa3d20509f555169b1911d042e01ec27f5543a23a4d6423f55418fa24562097c2b5025e0b92a9fc27b2a7b0d1c176553b86ba1be2a9cc6570e4912ee520943d15cd11463738ba514c612ec22885510a39449e32d9126aa6f0d6c1c094deaa6b52a43e85533830a3b3aa98ce13020e3992a97c35b104954b61ad8198aa5717e42d355298ab24442a93c5390c5554960a782eaa90b077c13f492b925620f61ad94848ccb19948b647498e9220f2a91c70d272e548612d9460a713122c9c45453a8a613eaa8ec4492a371974315551987da10f217dd0cb01b60bec28c81a4a7ff0d6c9ff5517a44e32baa8ac54f21a12b4e5698aa2aa231bfc8759396a8ff43ac385547b83ca0baa94ac56328ba325c8759294a8af51fca3d942a9257545c495951b180924aea8b95110566515c49586eb06e6547408295150371536e32b94daaa2b0e6c0c7817301ae0d4c64b864b04bd515ea8b9511056604141b8892b0dd618ec38395150d521abca8c492b9256545c0829457180d547e1038cecaa3b2d848618b2aa7ff0df49ff55198372063c0b98ced07320d4c18885fb04ae023410d511f8e4e447aa88d5112a2e54628fec35b23f9546e08294ed0371546688f8c04aa2f24ac6028727180554561b981df0c7646f4672951382960b92a88d4452a1f0d6c9ff550d875e542e3e8877d2a130d6c657550785da54168a284daaa07013426b55019546036c51754ff83060632a7ed4b1037153ee0c493b0a83b0fb423f4df7867e0d1c6fb5403a3d246ba974d1af25d2068a495d41d020a500c49582b3040e53e667681b8a9ef4e6c01553d3829e0ad40b5492b92564f4aa7ac267039a0baa9e9d3d3164d500e495941d28060d74a4b94f50efa1f441d6837f150953d61ae94d706fe4ffaa79c7d10759500ea569402a9e3062464b81b8a9df072ca2f54ed8cb2035a899d35322664feaa58c1751d9d24ae49583812961528622d9008998702e46615483a1a61df493886fb017218b493f54638cd2518aa21c33f05c924aea0e892b29620dfc1bd8a89292e2eca495d41d0cb20e7c87e81c70dda53241299443020a0dc4a58837f06f6520c531892b031e50aca3790e50bf607a415b933704f9520e37693f321cd5076a0e948306ba53b41c094a0a9db2d848ac87d10efa4d02a41d41d06ba520c5b0948587024ffaa41d483290953ae378825706a5520e1be948285f7432c3d782fb0f8950f62a8943c8ea31d4408954e981b62a22a73d0ff0fad53960b89294a9c701b405354e1826e537ea4c8196a9bb062c175541d8cae5072a6cc37106a60b940f491b2a83b5364a0e54db8abe1c8aa0ed41d065a2b9aa0ec35d28395366a4286f3227e0dc41cd82b30dda063ca15817321e61b4c3668c9728fa077c95182e5028a052c0a794810b221ad2a5ac63129691d3e3a7878ca9af4df452054d5a6fa2b9a580d37d160105ae0b59318a90303f4a4054d382be153ca68c3a7219a068aa67c1df04892b4e51794b915a5533642484d6a9970e240d2526b81fe49aaa64c191056a4392a63c69f026e53161b494c3a96e065aa60c47708d610eaa5fc2b70d224a8aa37c0fb28dd52f60f4814b05d552ee72b93591ef552e606d8389283551f6676817328fa086a990d359264152de87c929ca96b02fc9be9343a68652ce3d68780a81f14aca0754b186ba4ffaa57c0d9192d52b656c831b175d52ae0f491b8a9531df40cb54a7a39200448e35493a66e524c2d354a589a20ba2a50c3ad0fa21df49be94a0a9070acc1ae9482a94746943c4536586fa456412893650f9d52861ae941d15cd527e35a82e8a7a70d749e98baea93b43340cf549ba92e06e2a4cd0ef0759525e0b98ecea92b43341d654938c2a1a0aa48c2eb22fa136aa47c057107252363169406a91705540c6548986fa0dfc526548786e20d1c16b827aa90b0d74a2293ffa7fe0eb2a41c3ad0fa20dc48d2548181ee00aaa3fd1c3104651f603b8c96a8f73d24411807b0355507ea0f9479868e4692a0fd41f050151de15991a4a8eb093c1a95473868e0ce41a68f20a8e30d1c19c82e6a8df03d4015546d83ce0294126546b828a00aa9dfc3c5277d51a615b869ca8cf0b9c174804f03e95196a0b885aa8c70e7c0809120a8c31124315545f856a00aaa2ec56302e206aaa2dc563030a06aaa2bc65728ad0bee14682fb033d32fe1b38cbf26f951661b386310df6216485d93b2a8af035c0dc54278da6509a3a8c7510fa9515634b86dea8a714c423d5451853e5124151544f8bf21b7aa26c04d08893c868798f2106a5512e1bf837b14c551161be9444a89301dc10e540386ba500a99cc6570abe0e6c99c8724a88f03046fe544586f62cf2a21c39f2241510615b8352a87f0f041e1843aa87b036c0d2543b96ba036c54254398b1e162c36f5437856e0bb2985d30b05d950d61a990f304ae169a9f3c3c527cd) (ReplayFast.packedGroup 6 0x56c61188f84ab371e14acd410f817e043aad7c38907162a22ad6c0db150e535ea5b94d6a9ab0e54a6a55ab84be0d4a966c537016a112496647b38f660a32ad4c5c70b8219fa573c69f08a22b9aad3c51f09ad565e299852509ad535639794da9adb04346b64b0196022ecc531877b0716432ca1e4ae796be2b9ca6a878510b648e2538c5eb2b2d197632e8a70ab27564c0dc55a5a39200448dc540393da121298bd4031e7a4c5c6c75403a80608b41198f1eab4718443414215a69a199c0158215054d56861fa9574ab2706146e9557f80da01c414e533b8ac243aa0bbc177267555761a382d904f924260838d8488a32b4c1b8890908a2077ca17c7330c764be697c83b6a80735bc1138d78a6c7455c967804d04f51146484845106e23f1e1c88733076d39861b881e92ae139667bd828b1f8d11460d7890906e211441ca8cc38e560eda538c663272d18f61b886af0c7a1c1a228c90908a228bc1b881050e6618ec1db8341071e09f41408a6303d2033c538801b042d114666184509c8315441c682b3061e567c59ec6c102aa500a228c90906e20414399863b0e860edc383834106f20e3c13e8281167a2ecc0f482e3259e036ca1e91b91c821e4473084511cb1330e56c82f12aba07ec88e8219263e4d8c9ac8217285e17c403d8cc301b655faabcc7330c761a02aaeca7112113956060819494e30dc408287330c760edc1a0827d050207a48dc8b5d03fa3952484c90914e20e441ce913e989b13fc0388c4caa0319049a94a71921229c41ca83a1227d53a61b481969cc70fbc23f4a7195a624241c794e906820cfc1b8810514e2077c87682e5246a006c894818b0be20932538c909071e53a488e81fb1806086498f936326b2085ca1785f10036004403d838f0726398c1bc83b314e1398e59e8ab914c6036c6614a718d0e04140678e6314e2330c517957915b929c6a8080db092629c406080831ab9398e5b08a4d2aca15443bd90cb0346057c73154e992120cfc1b8955d12120e4c1c78379180653a459e8a63176655e6a1e8cb70f1155d699b956da8c2169a72ad43b1ca955961b48caea9d324241c983b306f20cfc60183712b425594732956d29d22d82ab6c90907663e24484839306f20cfc601837103fa29342a89575234a0bfcabc556592120ecc1c780d92aca564c5b0556581b224241d98393071e0de4601956501b207f4ab655a1954628bc56e94a3287955760ef955d0485564e0fe9564aadb2934ac993fa9213242456954838cd20a9a8f4c38d0aa247a49a94cb786d24fe2484cc03196e24224c4c18b04992426ad089092b46084c0d78371076e071c60192df0e5e196c8e080d92ada22bca418988aadb55b437786f10b4d568ead08909035e094c60195a30cb6470406c8c05150a520e1c693fb29061e22ad1c669253617eca285593a196564aad0c9090cb643f2864c38d2191520e1b49482ab3f0acc186559da3120d4aacdc85b0ded54c6a988d96ab33033c13d54c390ba463291ec189048524264848ad29ba752047284ad3aaa62f42484cc03196e242238cc6df0e324c22484c909180606bc5694d6b9ad6374c0868e5a9c8b147c291848498a347dc2424ad386e20edca618e45056648f41888ad30bf6086c03b92b518a2563e33e8c9f8ce211fa628d43b1ad6327c72b4ad38d820acc5699501145e1b5497f8adc982b314460a523d8566530c1b8807b030a05ec0b6821b05ca2b4c2cc85f103d246cc91e956f06a555e63c481a2aadf305ca6cccb9046a3332722c1fb04324d8c10b93590be201ec7224e63a50a2d52722ce452876330a722cab92a023914a5d82f91cc5530ea178071056655e26c9cd6b1aba04246c54ce58d6a0b9a661cd6b2976327e11a8e5e92130dc41db890903be090c64f8244996f077c1b88369196e4a8c172869f026e530a65bc369068e3394876862d1985327e0ef837103160b9433b8ce4989f184c2d349099806313c159830f061a1b0464f81af149a242448382b306e205dc0c2816d05ca46940f48861005646bc0c98b610dda536264fcc4f180606bc08282b3061a06241878371076e05dc0c2817b02da0b941748b4b15a6327c65c8f7b1f8e0a2c65b4c9f83d60414ac795991b26327c72a956f01b622ba6c9c2291ad60a2c6c95599a2a6040aac7cca10452305a569d4a315a5313e6018c4f2b1e2d72ac9c36906e21dec427819724e24cd437d813701720ba431683470501563e0d78371076e563cac98baeab2f17b43925593a8762b640fe8f7b1caa01d45428ee105f24bfc3978c04ab1f06bc1b881052b1e2ae453180db2b26565472a8d6b0452395aacad18923920a02ac9c3690712036c31686fb109e216486590bb033e065cac8c1552aed563e0d7810528762b640fe8e552392511a627c1af0312313c036943b1cae391472a82f5175d313e0c481af2b1e50ec72b8e45189e2ebaac7c08118060364060810eab1b0fb4ac5c55908f556261a3827aab0f1564a2955858bf601dc10d557fa50a55faac1c5ed0db5560603680a70026040a85ac4b50a75043e93890b5021d55fe59e8b5516c22934abec54f071a46340af91e8aaf70b5c1a95579843617ec0c48310aaef04dc0c655758e22469443055738c821c8aab8c04104f51c563608714aadb0414a4790e6996f32dcab68e56aadf0dc41a994d90296)) (q (ReplayFast.packedGroup 6 0x5a61b483892a2d05960b4800702c958961f68442abcb0d6caf256238efa57ca87cd5f321f24cc2877c3ad21de57caaf6c77d2bd958860b98e5090cb0da4432561f83c2026c126486590c221943ebc7470fad58760e281c70489586e2358e50ac23124cb0842d582820b52b0cc041019d585e15c8310858f213c3bd8361032e0b1c94e43018d8e0c02b0ac3171715584e1bd8381176552661b294992765584630d8688827b091409e824aac1f1a4436d5517aa2e50f2b06c5ef0b4d42f685e83acac170df48fe56098e4e33a2ad6c1052b59581e34893950db51e0e3c193b2ac0b0e5c10396050f1e218c8d793530d8219049b65605871a154413581a301b20554b01ccfb068e466ab00c65b26f153eea7d919aa7a34f441d755ed8fa224fa3a3c3692bd918a615c919a852b0a5431442a581b233ea09ec045054904e609c813d0e8d57f62e595fc8423084414e55ff8b8a07daafec04503ed57ee865885d25d20d1c89955f984a643dc4308789226557de2e2827eabeb170c26d55f386c205040cb485582822152af8cecf225656e2af7c7d12b8943de1b4877d21a643da899c38d22654f7e1c293dea3df162c35b50f7a4e243dc37d47b980360044067477f80a647ba168c77f0f720b42af6c77d21a6065c166929cabd70d8c18b95e986f6438aaf3c5c10d6d579618b8824abc70d74871510187220eda16ad10105a9566e1b4959b24e15786140827d00964a62aefc025002e033aaeec04b00920b92a76c72729d950ee5d78c050d8e2feaa14d43b0f9d399e70b8d9b020e399a569c35904d1242670189091cad197e32f94288223044456955db80a20b92735ce6b1c5a041c6db55d986e600649cb95d785d2013c1734de39bfa0bd46f155d5803224aaae9ca0705d1574601380190199544e0f2951284c7098c3bd50ff870e43fc3bd55cf8aa20e340d155cd86e61ac42a0870cab970e3487f53fb83165722135c38d27f50446135839102221ccc1b983b6ab9324ac02282e4a807500c1534d838456360aae3d4410b4d57161bd83a6ab8717142e082eaab83485c17555bf87da551e2ac9546ab730404adc55bd8c82036415055b98cb60a829abd357054116562ce85950dbd56de0f782eaab6b17ec36f50d9a1b21c4aab4c259269954060e481c7053d51d693595b8a78b156c3924fc59f8a3ccc1328e02a44b08cc6c2492b85ca50540fa445184160a82088c11108a224ac58693c517a504460d7811095cf39043894a638de24892088d56902222b9c54382b304d60e441b59335180e4ba45314ae7a78a55a2531c77b2519098e42e95010dce0e14865885d27f60bf406c87c5049e0a8a088cc0304d655a4088865b06d609ac1c89335296e1a7c982822108a20414ada80d9238e20e434f83670dca09ac05f937d197e30dc85d88410c5a51d424382a9068e1a0c14f823d1bd6098cadb833282230dac13583912ad22b9c32d937d197e1e043168767017e09ac5318347053e0a8ca2880d90be20444243868294c709ac2288a6328ce093c2c59450ab7704047678d9300f60a72adcc2a12736084401542fd870e15448d782fd034556de6028387175d56d61b5839127460a8c150939b068e0ba40a5814515b208244c3802aa8831bbca2055af8092012c1754d9385460a742fb821c8c5302cc3144d6b9b2635ac083810b1c1156b60698e12ab27195c24052fd8c364bf2ab9c3590759554e0fd830ca9eb0ba4a0a94b38d261ad2a3dc1c503960b9a983c48108fe112498352dda82a4b7417252e98aa20e34865885d25d1505617285cf05d122be3608502915b01a41f547b3a69a00aa262c7f10ff2117428d84c48f5b0acca0a47a9a87a1e3c19942fb85ce172ca3342f3848a09340389128851f036c97f426b8f5a0a3c17d88af04d60dcc39388ad06ca02fc12887a90f660aa415982f321861f143738bd484d722bc17d87ad06e60a3c383862d04d622b2457c2fb115d51d6a3a87b2a87721748d7426b86ca02fc128937d296609aa9a0c1fb061d4c160a5947aa17f029430d824a8f5b554c3d6493f87020eb249ec14905d11eb6147845105f62f4c5a28b0d0dca0d9c9be80bf04a21dec3c087ad04ce0734175814b028a42fc1738335127a24fc0829592a17f0aa415987c507062e5a17dd4d506d62d740d782fa8f530d943bd87a9260a53d217dc28f08a256bcab4836504a2298c15482b305f5298e05f87b386ca0b9c17481cd29464c1217dc7b326822a2417d877a8f670d9437387c50f6522be4958b44851f0a3c56948ad88a224ac586465d86b60e0485f44bb8bf21b6a147c1af051d0bce1c1838b17650a3e25d956916ba0bcc14788ad115e1972147c72b072a094406d87b30712432c3d781a5051e1514ab942f3aad22d741b584510e660edc1c7810501a656bc1288365017e380ca1d937d0ef61ebc14682fb1512298c37382f30f890bee86582fb287a2eca32ec72b0cba4d2292fc2b324bd55a62288b26a9af17ec36d44bb835e12ea720d0bb10c52c0615992ac8f670d943d94ae78d3e52da3d9c77b195d12ee1b5869f08a22b9c99a95af2b5a2c04159838f09760944a5b8c07150e3904a1e81fb0f6552dea5b937ca66b0e54ab44b0195ce1a7c22895af16022c9c60194d706ce094417d884f2669528ea598266897711445948b2b294612eaad9c18505c9) (q (ReplayFast.packedGroup 6 0x6e41d081a701b2567c32380810ea22104b49464781b24c5c2dbc841153100e67058ff71fea3cec7f980390bae187c2db82650c8e1d240ee56f18aca150c87581c52dca5bacb73483b9fee3f4c7778ff51fe63f7c2eb861f00d2100c1f3883b0c8d21463188850addf0df4a4c56ed80e601140535125a24a068aa2bd2cf05d54ae632b94570aca1c9c2a1872f257206e2addd54b22214e062a5938103454ae62af8481089614e423f86ed074250aca2d8c970bf206240b984f70dbe169415b8691252a5a14ad782eb00a64c1419c95bb256a35acb638d8d1f823e0c11492b8add70114a7156e995fa4e4c4f556e7834e0632b72c14b028a5202b71c5cd0d694c2e1b8804d00a24c2ab70c6570abe552c1cd83fb0da61c92b6ec1eb0b82335a7c2d6dd1ef63e1411a8d78adbb5b746c7822b1b095b7611682291f8509a61348bcea8af1cbca2b9164ab8301e42fc875d2d3a0feaa9ec5a72a0259b2a49c145029649aaa3ed2cf242e10f2a2bc5650e4e150c2af865727ce1bb40c783a12856515c1b890f328fa1b44365969d266e42b434185a70b8a17048de827f04fa0124a9e547d87421bb40c7945706e243cca49855f28fa03f407b865728561594393854327ce1654a1c96dd08f614c41d086ed031e0dc4879942b034e52fc3419229297a00ac15a95c0a97f50e453886df297e1872a2bd4930abe51f40808657285603f407b818f0aca1c9c2a193e70dda515c0ba969d28a55b7e2d386b5038a0baab4ec4ef24cd515e1d0945728561654a1c863f0d0629c430e86df0b4a0adc34b966500565394ae0c1450269524e32b942b0742063ca3e855f27ce1bb42b295c106e243ccb4e83ed0da21b2c8569492ad3b0e84376818f06e243cc32b942b0e4e150c2af93e70b2a50e4b6e83710e4e195ca1594390742157c0d396df0dbe29c4b4e915708755b7e15b96d903165a12b6ec46f2329570632b855f2b820fb4ac685312db705d427d55c1a8fa195ca15818f0aca1c9c2a186ed0b2a50e431f86830c221b7c34b92672856165439394390c7e1a0c30886df0d22069cae04de39bc6380aae0d6d903165702b6cc43d031a052c8ab56d79fbe3fdc7f28e0b242a3632a3ec72f28fa4592a6ec07500ee567aa3ec1010cae157c1cd87250da60accaa593e7034e51f4acf81c72dae444485694270c2e079c341824d24525372b6bc39b0202195c2af87250da60acca3e80a52dab186cb58d6b1049922de45396b9116d5b46b688abeada712a43ba845f09f55b4698b89bb15be0cb454c544f8e4a5104a2756b3a1e6517ea2f8352a5733974b598e9d1fee36347c18fe500624ae2b5bc39f25365adc15156cf8f9a15b2b66d6c72d970fb4b64d3ad141d5b1e2b28f52ad435a842a5856cad8b5774ad791f30b8e170434156c385163fdab60c5970b161ad2672c1c503963392b5fc52308f55af668c8bb4ad7701d4036818cad730d74a32953aad6f0d1cb424b37966e4f0ab5aca7f0a0a29da7f7cfef1b163e0441f8fbe966f5a241c48385166d33962d2859319c95ace7f28d8d082e3f4ab58d2cf08895abe7fa8e0b08b23f92b56c7cf0fa2432c86996a10a960692b55cff51c16099479d514da29a1112b54c54b06fe32eab53cff31b1a10447ef56a58a964342b4ec09d2d395a8e5e38509177d5a86521881115155a7e18d8a64ad3b5a3c2378442ad230df41ac82512ae65a448c0569b87124f0ab4cc54b03415a5e7c182f51ddd5a562f191ecad272a6418d8b02ad231f3c28c87c4ad1f124cac6944f08f55a369d689caad17152c2a38a7e84d314145e3426786b209a4133845b08b23f42b44c54b06fe4e0ab43c53109095a161748691293d5a0e0d39481056a4c62a4fd415293d5a063e6856e8ea31d441d7567f943620444e6494b890a1204249926492071cbc3fe8b0f13fa4d845a348ef9296240c477936110f159f62d185990dbd44ce42e90cb04a60e5c899567b890214ec255864e95130e041bf8a88acf30fd4281563d86d21df486992710df602e4b1e4b3d85562cf2b3bc5cf0d6d59d61ed84daacdb554cb3685a6840300741005673808246e2b38c36d072a0edab29c0832ca50076011801d020550c687594310a7559be18e8bd0acdb02340138102acd70afc1a9566985960b2474f5667866a1c22b32c1e50136090ab31c699057d066e1b0819aacc30b247a3462982da18a2b2fc3f509fd49ee93d9234acbb0e2ca1e55fb872e57ea16ac2ab05a9596e1458f88acb31564904565786ae0eb2b2ac35d0df5594e6c68d8f081a36228cac5f923294d061c2838d17652cf6128835f0e811ec62c585cb05e51e361cb8207071a15448cd8b3d061d0a363c4878d0e821ec41549341051959461bf950eac9f4334ae2564d8e8e1e22b25c1330a7552be0408189295e044ab24c1e304fd591e2e686baac8b078c12256438c2e313a16ac36105a959062e6920285ab0b54af95553804a007c081433186620aa4aa9828cac7f0db41db563d8c5a09fa34ac6950d6d58ee2af85a7284e198c39256398daa481a34dc69b09620afab1bc63b2bc21c1aafcc39106da57e2b0acbd12c2a2ebab1ac2bb061d0b4e15582d2a527147c9495633840e0e5c87e50d987024362b18c4b30d3958be4328712ac5b175c630562b8dde0af41a95629a1962174899562786b60eb2a8bc361195d) (ReplayFast.packedGroup 6 0x1204225847f27ce027c093859d038e01fc41187b1073e4dcc19c96b6a2db52848114b59a51a2c3a4abc9570a1225b240cc657065a126c2ff855f0266120422584490a7214c423f93e70e4e2064039916d0d06025c5ac837100e61c9c0c4818b26c63394392802b067e04d25acc63f0b26172c2e38b58a2db01cc2f7861d0b2617142e08b59ade20baa40cc1330bfe195c196849b08fe20642af84810896112429c93e70e4e049c5ac868312c645b49b182c1262e3fbc2448ac6a6c718e4393871b0bf24d8a8b6c6570d0618fc06a85c72b5d2d6633b85ef0c3a17142e096ac8bff195c196849b026617fc051861b16b2049a2ffc32d0936028409981270cae17fc5acc6830d2e11122ffc32d0936028409981270172195c2af85ff0e4a0de423f83f122da4c841f683fd020a1cbc33b922d16b209a485ec35b21792d6638786468bff1c6c19680a1093604cc39381270cae11fc1f683f11cc6157c240844b089214e49f38b590dbe169434885ff10460baa5accb59030a208c0e3959e96b30acc36696852dbe0dc430a944d01a9208e024946a8f635b8488e459dacca4ca406a4133865a046c32b855f0b3a1c941cd83792df60cb409980eb01da03cc07880d909364f9c393872f0dda1594411847b215a14c427c8b590cee1ec412681df0c7d2d66341861322524ca412181e501aa2d64b6b4823868603b407985430936499c88e88230cee092a411c341066a1a0ca3086130c2e42e42578ce50b4d167638d96fb065a04cc07580ed0aca1c9c2a1855f0cae126c9f3872f0dda208c316867700ae1674856945502360932411c11b0936195c34186170c2603b407985650a86157c9f396ff1046570485694bf0d96169c0e28242a97f157c23d853901e603b441180eb01e24f9c36f82430bfe52fc06c96d72d465ad41bf8b58ab831bb408c95c0adff185c88d86130abe195c9f382b32dc21b34951847b215a5b7c29c92cd284e0b74b7ec1c704855bee196849b0266028cb6a56f98efa4a32b7bd05d20f610446db53218abe4c8476c839b0e495bd662c82e6a8ab07142e5945f0c7d167637696e10b3944b6922847a8bff169402580d500560dc4136962a8b3b499c2fc969d28a904ce196849b0cae44b4341859d229e18b402b80eb01da03cc2af93e70e4e046408d8133215a5bcc31f8371252a4c842ff56f38b26172c2e391b10056051417545ff8cae0cb424d855f0e4e03c407980ed01d644b42ce8119023604cc23d8531215a1a0c316805701b24f9c376863f06e24a54b7985970b3617fc35a871b28be51c413d545f86e209bc0f4945eade70dc431680570e4e1cbc9b1834106f21c6c13d81c5266e51a434f94332d463e14b4fd6b915bd50ce59b92b91f814d8e1b886ed0e4a43cc88d9337288209bca3852958dda0e6c87993388267159432b8683229e18b402b85430abe4f9c37692672b821c9419f8335068204cc1fd84b126c6164c2e59294a6c74d8c0e285a104f618fa099c59707ea12d4098813303194d8e1fd84af266e1ad417d4a29845a28a22cec32d225a15942ce46978b9250ca2cec49b01e61c9c2a1811b0886195c341862d00ae1c9c2af86ed08de4ad41f692670d2e1c9419a8341088a17248ab9363002a18fc2ce84b4a25b0cb432b849b0e4e19dc896969eade3010ca3556adab5e335c06a569fa2a203ac076855f27ce046408d969f0b2617148d8802b028a570ab4fc61d0b2e29c435a833f066a0d041409466ac6b17bc85c92670c3a12c42c985c5252b46c4015512d865a195c24d86110c2a44b494a52b994da5a7c518529581e603b4078811b0abe11ec29890ad04364f9c21e9157002e169c94a92b90d96479a95cc43d22ae00540c196d8a52b0e6c3669634a25b10c41f6922d08de0cb407980ed0c22086c30a83fd0cee03c406c85650e4e150c2af865709364f9c082872f0dda1c3c08c875d24ce44b413f86970e4a0de43238b5984d20d6c5ac46978cae157c38d86972d1e12d40b6959ea363052c02a512da45a15942a181c523621c3c323912d04d146c61b882810682095c8ca8724a25b49241ad8015096a1a5c392837916b35ab41d646479fee3fd47c18fd31b1a187c2f1803500ba46c4043432d8e5e1c9c95c867d0c8e124c19691649077501c3ae4819ab7627b2196c5650a86195c2af86ed031e0e84a15945b192e49940ba8173090a50e4225911b05d6071494a93050aca0e84a2d86572856157c64b817502e650e488d82eb031e1bb42a19265090a112c0e29295009607a40c4912b10325a8cb6389091f0a5a4c1968ade90330e840c786ed038a4a54025955b2d4e3e144db475186e252140ef92d72b49191e95c846108ce159439385430cfa19ec24984870e5e195c2af86ed0e1e06e40d3912d28560404875853b0c8e5874b72818d013652041ec82b509625a141aa833928c21d44175869f10765a8cb6394af0eca1d9c86987d310321be41d6856d06fa151c5ac475186aa1cbc2b2809b07b258740dc942b03ce509c3a896a32d8e52bc3b387d310320eb42b6837d06f6151c59d47518e1e20ea323c565037203dc0d386470e93586491a818c8c8f15940dc942b0dda150c2af90eb0742191c1b8828121e60d1cb7296848c8f15940dc942b020203f476c855f0dda1c3c16096f100725a8c1ad864713ae59fc1be94648c8f))))) (q (q (q (ReplayFast.packedGroup 6 0x126c2af865727ce053c59b847b215a14c4291945d09b2135c12686b30d56184c5134b3791be053c3d89665049600ac85c84ad128d028e2af865709364f9c051861b088a110c34183d1101e168401593af049605b488e480f8c5a015c0ef8b37223a203a511d28d133d243e33b86130c2e5484a9e48df838a5bf23b2c03911be19f43b280ad019e5864477c1e504991d9639388df08ce19f433d8487007204cc3978657290a1d923d0c54b22c51d9606c855f0aca06e40d3942b02024f4c0a793af2612587404d9481078223bcb3e84db0f421a7c0fd835b0aca06e43b294af139a21c49b2888e8ecb1d943b390d30fa654ec1d6837d121d237e46f8657007204cc393872f14452f960f28054945319dc30b94612a79289e1ed80170b4d288e2af93e704421bb42b281b9034e063c1d0942b020203dc0a793af2c32026cb4181c5039616940e385930b360bac6768a290dbe0f6c34f84e1038e0714511949509120ec47044a239fee3e0c7778e9d2d2a3f0246fc03902661cbc2b281b9034e02949d74271abba03520f7c507255500e632b855f0072126c0f784810a4614c423f813304e2237c341814f299a135c945812691bf17bc5f2861c84e31c9c099803903de195c2af849b0902112c22485230a6211fc9f38e6307e2237c34193a90c7e54fc32b855f0936120429c847f0a62148c1f688df0d0611249d4863f27ce2cdc1b880a1029e049c1389443289d237e9169294916f225cb4488cc8f430acc1cd830c85db0ad43d042679442289cb488a2283df1c9c32b80390936157c176847b026607bc2988523215a099c34193a90c7e51741b8811904f6053caa642ed8072046401c811b0072126c32b82670d061cbc393813303de157c9f388df0c7218d41b8814f116e09ec1a3834103920bb439286ab2a5522de09980390e5e126c0a786570e4e07bc13380ed0d061bb42af93e701d618b402b88df01e64c840e2945f228a0de426d869f116d237e316805708de03cc99080eb01da157c9f386ed0e360fec3ba811b11bd16862c985a10c7d237e38d83fb0952053c46f894705d61acc267863f00aa502a4a3c2b524d1237e0a7917d031a136c932869f0e4a0de445bcf852d3e2afa38dc58b279d099e0f786570072126c07580ed0abe4f9c099826708f614c42918be50c3a29c419f833528ba053c17242678bde48b430e85930d66136c0a8938a83df00e424d81ef04ce0d56050844284cf184409986570072126c2af81ef08f62f9433b87270a72148c29890ad01e64c8407880d927ce1cbc08c814f09b21a7c35585a7038a072c13f82672a96479c27d871b02aa4b341aa88b70a9606843c490cb21a61f3c37c88df2d7a251a45bc1c504fe4ae47e2889a84cf157c13386df0e4a0de445b854b2da20692133c1cb07360c340aa969904ce29b20f7c039023607baa9fc1c52dfe1aac99b41ef87de11bc01c80eb01da157c32b849b27ce04cc37681ef088a0f3c1e896fb0c5a015c26896f1023254fc0fa82eaaa7f0dc4a9f96ff8c5a015c37681c528be4cdc19f871b23695bee32b849b0d055bc626796df8996499a0f7c133007219dc393872f0c2a48b41f783ed08de195c24d80f301d603b407880d90abe4f9c08c814f09b61aac0c681ef0abe1b7c0c1872500520d04ab641ef82aa053c26d86ab0d3e1d7437682b3073605b4514969914da07bc8d8802b04cf22dc1be889e83df07340f78267049e18aab4cd6992da31e24865877d0f9e2d64b5bc35b0f570dfc1d6426794da290c1ad82670fa20eb41be8a4e84cf1eac13340398e5e159401c81b8ad5b4a344d7568f84fe09f48de83472bb951768a2945ca99b533426c55f1abba033aae0c35b0d7d52fe35982e6a96b1aac8da54b3867e46d2990c077264151ae8be945d89ae0b8c26a41ef838a45f42d386b303de136c9c5c1490055445e22283cf0c7d2f9629185310d66170c26a42e180260044081403982661c9c39786570abe0e84a1582e1092619ec33e95f10072516ca2e8c971db20624932918502e61214a1c85310a46135c8a29243262e09fcb68490381824e2a01cc65728560b84af880fd1db2119c33e867b092604cc2af870f0582208ca7191872dd650140a8827f09b61a7c01c83a10e4e1cbc0d3959f26122f942838903164628545ff94b516ad0b8632b942b074204cc2af82e1090211fca2d8c970a62148c38cc5f909ee05cc26c86ab0dbd0b862af865727ce0e8409986ed0e3251aca718047222e0b8423d511782661c64a3596eb29c605442af82eb0d561acc34f80470082005c32b872f01fa040499093e728561c9c2fc96e10b4e52cc19c9116a9670bac34f87270e5e195c1728347222f5184a50949509123f4420c9116a92b525479c8fbf1fa23a6c7c082230fc552867058fe508ae3f4a170c5230a62063c26b84d502a2052417090f3290151ae411813297cb52545df835b21c251ac8bd854717c95256a2a946b091a27e2a35d0e12d7151562468a0aa86b148c29884d6a6c71bec65789bc8e331c640995295829e135a59bc371252924f6355893c94530dc4a1a47198cae03f408093210abe4f9ca1583a1034e053c411809d2d06567c2d2859b2d1e11bc38c4823829e5b9a40cd495033d17fe59b8ff31f063f946c6842314510cb6a5982e682670cb439381330bfe206432b855f0936) (ReplayFast.packedGroup 6 0x565417095a500ea01dc8de8281068e0d34a7a82e31bd23e1470280c12d21514e3d896d102b25afc05183710e6633941d980d90072514c07f80f904a65b1413d875d03d25104a5087550ab24f9ca4994ef293d514e3d896d101460dc43998ce50766056406c80392de25bec341862d0c72015c3aa85592b4201d403c9452adf70dc406c86772dba1d44aca861d00ea01e42f684ff0eab5ad4b4596c726ca12343aa826aade35b44ad28159289d56862ac93e706e246248ed94412b415b460d787b0ad8b5b1406756ad8a9215b2b53c37101f2094c93f827d0096033a3d8c5650f6206e2b50c37103d252f4a1a82e4997f1b6c28147b18aca1b840518371031e06a487980fd00721cdc31d96e70f62052c63b8cbf0b2216648de94850cfa47e47c288dcaacf559c824840520d15a560e4827cac5b100c6d755678822107481b54559f8236341178f3a927f0d7449f4fef9fde3e144db51f389122832707c24b0d061c6c894432583ca544c98291b10b9a47ca051c3250e66159405181b9035203f4080818f06e61bac707867d04964d2c2cc859f2252097c8d4534b8372063c3d849478962251a965c37d2ae5383e9a5832492070d6449f43258146056401c8325090e19f42b28737049601dc12681e5238e1d740f3836b035e4584b5f80d907664ecca2086b5120638360608e059c1a383c7028d5d2c5a3842192c0a30aca00e439b836b2d2a06bc1d2822102b203649d996bf0582513c2468d8b1f7e38247e8841b25961d6c3e08324a89f5afca5053b3acfe16dc4cf956713a116de946877d0f0a205c42d856f10221224a2a40a382b2028c233867d08d2121c01c85650b6e1ccc0dc810101fa06a40d393b301b24af4a2753b38aca06e40d381a901b215bc40b877d12064af47c296aca57b4d6476c92bc8b6f03642b2873706d606bc67280d30a864aac07f875d276616dcb3f569995324df4b46c77d0f0a205c42d96a0acff59fcb46885921764a322dbc0d90b6e0364ab7965321d6524c0c681550f4229ca9d9c56f102a205c865877d1206288c9e1826b064e4ecc4e852ab81b25a64955944f9f0a2a644209690a5573e14a27890325555a6603b96a6ad234eb44dc5567871a4f0a051c0a326971ccc1b986eb0aca06e40c7856127ce1ec24ebd68d2dde275a6b4c17b2b3d32fe2b093e72dc9028e2b280390e6e0dac1d981af01461a0c316871b241a0bec1a382b328925144170934b262e2a644dd8cbf15bd028e2b280390e6e05640d783b306d65a5433b9691068e0accb4c95672d220accb5f82e126b2492405182db2da226dc246968d275a35a450856d19e725ac4b6840a3ab86028ab68cfd11f7e362c7f6841b0fc14526a7a832d069645224dbc489091a26dab53c21b0b2e5a9ab5fd14507ae1cf42e682eaad4f01dc10d93590b160acc35a94669bd33f047778f851f065a9c6f48fdead7b453c34156b19f7e362c1148f80ad3f184c894520d8b8e483431f56998d064544a505695ad8a471ab48d6830c3a519c2cb86b4ad0717042e282e6acfb1224504555d8b860f72aa6c05105d552be3638bcea19b43341c08a77034a432c3c787cf10c655cca578afea19b2ea41bd8a7b163e06948669572aa7f0304500552b86b64602a7bd499164953361b992cf05cd52be8c68bee82b3056430d84932d6152561c7839122394c2e029930aa8bf4d94a2dc56b2ab2205aa27caa92d3628d2a1ac3712ab949a603b959482b3124c0ac844324d2124c0ac940b8c2a455c21e52ab8a924aaa9e9c2b503054f3e9f394eea71725b42828978a6cb30042828bf8a4d30564249844324d207a41b8867704fe4b5613e80492a9949a60ac84930886159401c8159002e00642498a950cee184430a92692a42169c8b182b70e6e0dac96a805100a60b9296ac49302b210f2955c56b102a205c865877d04d6288a428c9ad143e27442a58850a4d3005c00c8a9505c2063c2b0847b215a169c15b91630e6e0dac1c992cca2c7005c00c914d86e64e5c3864a958a3e5afa549ca9315362a54abe8a20865b1c64a7a41f58a923422099c015026505662498565065a458c0ac86772299028e0fa80a282b3056439983ed00f211d423783c309261a0c30a926882b348bc0ac526986d60ecc0d7854319ca1c64a7a8145292600acaca80b328ce510435a5163865a159401c873706e61b8403c83c323721d743d8c1b903525b9c87996e4865b0fb403c847508de124c2b2814b22c60dac39996c50eba0cb43d882e500a61112196c6150659458e0a585652dce06e238cc2b50e3142d62909468901f163c96a47b1802a150c38c47658c6e455a196c0150a861c64a7a804f06591c661a582b7216904ce0298f270305028e49591f305d500e6099803901461c6404f86570abe126c240844b089211fc9df8127101e1d942ce88df0f61203e32b855f09361204224847f277e1c9c30d8683088a445c997880e8e331c6439780a30aca53c238cc55f0cae028c01c81330e32124c33e814f11be092c12681e5228a1ec4a1a84848f63053c2af8657277e01fc88887b10952251c1cf94f69d3b0d6c9db4c4fa38613e238cc55f0cae028c099872f0aca120423f85310a4606e41d0942b28b61c6464b4b37838a071c124476591be0794982824d0d661aac62740a38eca03ac07680f302361c9c09980390146)) (q (ReplayFast.packedGroup 6 0x6bc2b28039014608043b2866d0ac219ec2408531277e11fc39b86fd1212071c2fe807f01ce4e6493294689213028c10087650cee092c7c289b712111d9633685610cf6120422493bf0cee398c22285c90c7e1bf43b25437888a1d961b98765259e005c028943727314f3e1b28196a76715ac9c5c81726971df45ac531b86b645ea95ec3730e194aaeb6788629a0b34142b6524986b6537a922d31b10293fde2a493328f430d6c3d049d7873258820bfd31f04360e640bf8e5093630adc9814201835e26c4100867d049a079446f86750926028c01c85650e6e275c2b093bf1d9e0e749cd94e493af09340f2824b11be15849df89d705c612124ebd11d01c64442171c3730a46112c38694e505c606324d8c1af136126d692284849363080433e8493090e2426b5f80a30072034c4da9497073a46144d896a32d8e4d942a483810ada207c3a989092ae65a4a4dac9b12d46275c4da8f85256a594c5a690c3163126d65708a9f153126c67f98fc11b1a3f4c11a841d158d080605180390aca080446f89b10ce2196c329864d04964f240d78561031e1cdc3709511135e148485783c300fe469c07391c328d126c610088df0ac2063c05180390aca120423f86830a4614dc22485ef292626be1b98ff6840306bc100864d0ca6196c3388561014600e492490af01a64ad46b58f85136226d44df89af07165262924c5650e6e0dcc370818f21d61c3435786a92a22469c7c288daa27735ac4dd42018ac2028c240847f0d06148c29b8449035e17bc2b0818f014600e42b2873706e608048b1870d24921abca88861d07da4e2ca2a955b10d93fdea88870c953f0d94411c5490f430e048bd475585423fdc6c68fd31fe639747c1841d051608b454f42018cfa120423f8449089617bc8b180d08147028c336865b0ca6193410083710eaa208c3d08cd703d659b415b92be9047208c3aac0a3007219b433886750cb6194c326820122761ccc23c847708e206bc1b8959500ea15941708fef01b228a42a195a5237a110c1a6834f289e07ac3aa943109fd233e46780b311c5454e9678cd6a2771594051820106e21b8433892e51bda3e1446e934a9fdf0714b4a4a2986e209f4a55828084030804051864d0ca6196c33a86710cda00e4ae684770aca1cdc0d787a1088628a23d0c6b30d5659b2100c0a30c9a194c23b865b0cea19c401c820106d61ccc1d987a1294e0a5406c844327663fbc41c93c9288259b27f7cded1f0a26dc95547a1835e08062b281b90aca00e439b83730dc2028c14a84770cea19c40c781a90f5a51047a490f504960b042218fee81670e048b840a38166028c33d96a70166028c33d820088d3541466b40a3814656842b280b30ea200e439b846901fe0e440a78253053e4b7c1b896a70cee18d497287a104f60b948dc82b3056a01344f68a95031a44ec26b47a18c5a015c0a781e906e2514c1ed84db2b2e0b64872446981661594051875100721cdc23486770c5a015c31c86352b420eccad287a0946701dc95e47a1829e4b941708371031a5aeca29956b02060f6c13d84db2b2e454a234c0b30403028cad083712b2a053cb5d412f8a5a14dc23d40b3ab42028c01c812f090e124c234867b0cfa119cae685650e6e0dac05980ff0722053c069875d14521aac359869f01b206340aa87a104022a2c487824b049a458416c91452b2e0d4a487d691030612a427c884b1f0a4f3a100c14f056653ec172892b22fa0064acb8f2104263e144ce8a33296e2882059c5652b9a1cdc1b583b314520b8435983db0d561a7c0a795cd294e03640c696bb2b2e0554081875d121e1e840598201151651841a984a92cda0b6427c85fb049a4c5c9e7ca21296e2672514c14f2a0a0baa487c2b329ba040c0c980b306a504bead080a30aca04bc48781b906d61ccc1d9814f01f203fc3418a290319383eb488182945318b402b871b14520acc15a9701030609342ac81e5279d28a653194150c7d1ec6a1f87b0921f1594051812f2b4206e41b587330766053cb5d8103016606340aa86830c5a015c48782e101b21c6c90e96fd2b2e136c1fd835302f60b647079359262e26dc3d08a30921f053c221818d222e0fb4378862523520802097c5650072028c33b95cd0e6e0ecc1b595a1145203fca90953d01a61d74aea814f01fe4ebcb829161047a081ca20812f0306243c2ac93e6ae0b0a7c1218347228a0ba4355890f078e0f0cb81ca9509ad57560a795c32d2218742f785f10bda2a5414f915b068e0b94a2e913b031954f6308861528425c04a3386ab029e5754a9e5701868e0acca284a298aca00e405186772b9a1cdc1d995a105c2053cae197010c360f6c309814f09b65aecb7e86ab02060f0c0598a28ae03028cad08565029e570c33b95cd05c200e439b836b12560d1c15b94612cda18442f783db2df95bfe246967cadfb2a54b5d84d70a52476ab7dc36916215bc688e824aada30e04a4c5691802a0ad40a4892aab43208c05154f5838a072413d54b58ea2524e0d78736a5ab033c0f492d4a8a7110c9f1807907de4624a20953c85db12b41764e05856e52d26f4c41d207d1ec6222911707a21bc431296b28f5b063c3d647518c765732230c48910f905661e385a30b321b6c27c40a38f621ccc051837102b21594b5f96d10a86514c234867b0cfa119c23096a70ea2) (q (ReplayFast.packedGroup 6 0x469440b856c88c70c9433e8675014600a455f91c125ca4ad47c2845f08c60f0c33d92eb03d207ac399856507660dc47f78493090e150c3238137028a1c64a2a83f707ea00ac8d987b12ae91c662b795a1102e02e4aac4647831a01f441d9148865b156427d4325864a00a40bf80a300722afc1d986470c8219b432d86530c9a1c644289205215e4b941b892eb28ba0cb401383c500424b5423e821b0ab25752196d2eb03d60dc47f792e50b4e0adc196821b043201ec00d83110d9e4b54b1693652d925ad424694b4865b4b9419648518052196c32092e502fe00e495a832d9f0a0cb457047b18326510238cc0290c8e19b419293e3088a0dc47f7864d0ca64bac0f592cf0b4e053c35582008c8f0c940148abf25ca0ecc399817f014600e423f868323824ad43168f8500ae191c38c89b715c215242b68815102e432c3be90d326c60c9c1b489bd151650f4553471988fe0f0c1b88e63088a4cdc15b944104de0b9462c94708c8f0dc401281c5039653d491a82e4864b00a405186710cee11fc2f783252dba1874312c1df25d50c962b2817f0052028c338929308fe0f0c2f781b90766470439983710cee3fbc76e83fd07da0fc430a84290c3627c4a2787b3256a510494a825506e25b1497581e92366051409a8155286e556c4d49381071a191a099c179277e3142014c17f014600e41928029090e124c33a867b0cfa57340a7818d02aa159439b836b0766034c09985590952251c0bc817b277e189472284f909b25174360869f0d5609344258f8515c247ac4878a8a8c4b15643128b37049a092c0f2911d2ad200aa312c9ed1f0a2b842a4856d102a205c904877d133a4df451041338f6239141e784d909ae1acc1ed801102650f3e294968680530c942b28039014605fc312866d2b9a1934329865b0ce2053c0c6873706d60ecc1e7802902f205ec8948f8504962b84320832d936e45c45188389154900a619690af240a136426b86b30d562d2c1e0808d234e169c8ad802903050f3e0a7818d08864f8c22283ed07e20f3c1e88719166e092c98186ab27a51c66b48892b0566060a312c14f031a11fc9498edd078601f426c84d70d621acc355873706d60ecc31287190f624b8c1fa8449144d1ec6932807d2222092c8ad8e0e8e3311fc1e190b9245a156446f93068c4b11fc1e1842907a2034c34186250eba008c3d8432d80fa0fea192c3250cea2c740bf80a30aca06e41b58733065a5afc06994a11ad659fa196c6750aca110c22283ed07e211cc23692cf01a6150c3ae832d0e325bd2192d53d2a9a121c58e817f014600e42b281b906d61ccc1d98e0d0ab24efc192813710a23954b3f4851826e034ca49955b2d1e0b5c12689ba864b3394069818d128e05540bc817b2c421a7c428967f2d1a5b04b498325049600acab49128ad27445c10e8f84a22f4df454c485181a6556c4d4911710a15886069875d05d60ba41a3834b269a5acc0f296211f0a5684b4c967e9c1b383434f969302aa063409b82db2d1e5b1c72ad68d1ca95a4e06996532ab615bc40b88510efa445c5115653ad6a4d94b45838d224b44942b64e0d81a65754b5f9653049a4f4c09b82d71c1a5a3e069955b0ade205c8d2877d279e273a9e9c18d05d201ec15993d2aca7034cb5f962d1c1b3834b63562da9265682b10c18d05d201ec1a382b31b26085aaeacf8504965154ad0d55b13755536a9e8b1d02fe028c2b2954d03721ccc069847f07865afcad092e307ee112422596f30c7d56868888f8504965154a50556d8bfa169aaa6cb1d0d0554f658e817f0aca124c22281b90e661a0c2e492cf22ae4834aa654fb86fe55ca88bc38d27012c760bf80a30aca19f4338911703721ccc23f96bf01a65284b66848d2d1a0304938937d032a387425f8b1ca22f19c4051867d08fe19dc1f680d3222e50de6b596c6a22f034cb5747b3839650da312d1170b4218943d954b5871a45c2a55d2e307f5529622592e2a86f0d1c15b956ca2a744ac27c4abf82fe45924d8ce63286d0b8e12e862a84030dc47f78cd705d207ac4d8417f85c619c4051865b0ca60804972817f1f0a454c0d7865b0c8200e44db8ae1154a2afc1be9170a2a70b8c10083710cda3fbc33a86710ac2063c222844327c611b48a983cf26061bbc15b86ab2949454e17186710aca00e4100866d0ca6193433a84450ac2063c0d783711fde1b8439b951122a5529e7ea84051fc1524e7f98d8d046a3f023aacf850eaa5156a2a8ac30a0a2b12a2ac5090a0e2b32568cacb0a122b42985d30b07b1513e2d382572ae90b8e10080390aca52d417152eb86e25a3a171c1af014615849df820106e200e42b287370c764bac242844b05c64b5413f42e3838a07a417152eb8146063c2b082010aca1b8401c8737287e4bacb5f863b0d06121c97289d713da3e14a27918506f21d54b518ae106b6514e2a4917aa89f1d54b5193650f4315243d0543f8c760dc433e85ef09023fbc2918449135d4c966d2962d1b814bae0518561040200e42b284931cc6120429185370892112c0d783710ac2063c39b863b135e458c06794f48ecb162c1fd420181461584100876525d600e42b29492a5d7573435885410cf619b4240853125d624223b2c201014600e42b28764921314c429184d88ecb06bc24985610e6e573435885410cda120429893248403) (ReplayFast.packedGroup 6 0x1df41b98fef0c9a194c9cb82fb040102361b98fef074623749cb914d19ae149c85781eb04da0232154c3731fde193432983f884cf00a424d80a3024e196c7278039035a19c433686530c9a15940d9873704363e1423195cd06e61b8432085390026006c0118025004e064c9cb914d0a42147c13382b312560d4ca668137030a0de422283130d820aa456896a30e26390485944638a92152c51a42a98ad6342440b96f91535099e72785650e6e0dcc37080b90c820e8c1a99441055246fc1338137030a13f45138a9328be1b9c2ff82692d6a0d641c0846326a609443e545ff946215ac8b7935284cf02e40c682670306589456896a3153215241ac838115ce066229cc37304e2035419f85388437071c10d92b5004242bc8a6459d866a0c4229cc3730032005c026916300964e5c29385d32b8d12d64688489119d099e96e82a904ce152c2b58815102e21743be9353251a2a6a1fcd39704010fc61b296fa85f704dc0ca41338266254c282895085b707a417242b5828a05b40c6408d87865acca2083f9011907bea2a85fe82ff006c00880d48267141c284896682634a040cc40a38aca00e4553873706e61b84014849b035a2d2c05182b30266036407680eb02321d74098855902f611d4ac383ed27ce0634b5f814b0056071c4ab947b11be22dc16d8f84826300a42b28039154e1cdc5a580a3056604cc07681190eba0dcc370849b026218ec13f82810d0607a41a09213061a483c0c295d2826300a42b28039154e1cdc5a580a3056604cc07681190eba03ac07980d9035a0dcc24d81ef0d0604c446f96d52a2642e454a92bd140e05fc0c682e502aa05b411e802b22b60de458e965304bf12244ad417f856604dc0a2818500560c441bc817e8263159439b837305665a0c37094670d521bfc12f846f0261097e159968328ce281c12f947d087a3164172425f8c3a17c4189915b2dae05541bc82692d6a594c858848921961f3cab98b1883df03642b2873706e61b8431986fd04be51ec17d82e9260a0d4c09b814506f200ac0bfcb1d04d24d94b5a826b244e42ca099c3730936049caee813301aa52940bf4133826618ec341417f86e6577423f83c32526035401280af02fe19dc2f79461229905fe23f83c306e61a0c37e82fb1362444412540a38052159401c8aa70e6e2d2c0f781ad093605fc33b80a30c26237cb6a82b501b203b4075811922525214b3283f10ab24f9c0158475828a251a1f8d0b92dae5a8c9b296b504d6432c3e7838d144e4334ab985050a122c5a15ac47f2526049c1e1911d229a28842ce40a382fe19dc5a580290aca00e4553873703de06b41b9849b014604ccb6e8fef01b203b408c935904fe0a0496781e9068e095ca1982b50c2210f41e183ed2366169c9cb86dd2c610ad60d685650dc21cdc1f896a328aa4d94b5a96a904d6432c3e78aa11a32104c5d040a382fe19dc5538029035a00e42b28737169607bc1d183730dc2126c15a855927ce0fc41f6958d0c22185405185390f664b321f8c55927ce4ddc1b996bf0e0203ac08c875d05b64af454a85ef0c3a570cb41814b29dd0b6e2ac93e70b821bfc30e96350bda44b215ac17f0cee2d2c0148aa7035a00e42b2873703de0e8c1b986e109361d54308861507e203b408c875d056a4af4a33851f27ce1eca15ac3730d521bfc23a82b505b653fa23ad2cd026251f4ad996d8826311d4933885f096a04c40c643f188fe049c1e183f10f6627c413880af06a51d5651396bf0e0203649ac94332d465154b5a96a915424334209850517c51c0623f92930bde493495e417f954e00a40d680390aca1cdc5a581ef07460dcc370849b0d0618b431986fd0c76015c0bf824b260a447423f80ed01d6097c89485992d6505fe2b280390e6e0dcc014849b0d061bf4a3d86370c7618cc3709467056e05fc2ac954527ce4c1c7c285a701b20fd422185ff15325a8cb688ae082ff0dcc014849b0d0618dc37e863b28ce0adc15a862d00ae1c0425a817f08864f8c93389b082ff5afc3aa80d926b205fc2ff475588fe44743aa41ef86e6126c07982a108fe4a4c0939357038e17f41e195230cee1bf431d89b1260a444406a802303dd2d2e014856500722a9c39b849b029e1ac42a084db09b212b476e80ed01d645541754b1d944e4e0c45a4abf9b1608947c04aa7836600a2550cd871efa08a47dd4a278a92152c2a38a8294431124057862a937b17348ab490f81b65a6a428c5490a9626b241dc77d24e202e41b8947905011ec615b86ab0d391c66888847e88d3036ca65446395422aa4abe8a9c864b237c30e41ef87864b8c1fb91f682ff3e14a2a413386e219f433b958f252605fc7f783c30bde1cdc099914d069a549a0bfc52d0a6e1202099c67d0ce24a4c2f78677078650fca07914c8147124c64f8442805300a41b8817f014600e41928487092619d433d867d25ca2afc39983b325d6118c72283cf28ba04cc09b818505ae0cb4234965326ca5a2cb5a856d102a205c97491a503de2ffa234c56f102e1df4b1680b9032904ce9758e45079e51740f483711fde06340aa81332ca611a2099c559128e04ca234d2eb25ca0dc4b16940725aa09b400d80232882060c159949e88c70c9424980290cf62afc39986750146470433e92e506e2121c01c92b51f0a118c0a78469286a191e5708adf0a92)))) (q (q (ReplayFast.packedGroup 6 0x45bc0379163190201c4656806d18a6024449485370a5a0d141a58edf035608ac17a830d1366289406d8a9d0cb612123ced16f058201bc0389199081a3b7c6588c8305ea08ac3ce4edfa2c63b7a8ccd16f00da14b48b18537233233348d3c5eb090946668b780210de21bbc0e28d050b4e171468591978802350a8b7c929008a0ff4053812507fa458c8a28d1ba2de346c68f83ff1a65346e20984011a3545be67f8d03080e341a8b1c3fd22c6451465e5163991610646644f9f82721622645cccd175707142e28fa492532eac494823d1f3e45bc2fe8d0522c6465c6458c28a32f107420c8c24a2c7306c68584251a0d403e33a8d2e9f3f3e7c6609163201e24a411e8221038a456c2e78ccd006a33643068cc9246620aa8b1ccbd1f3e24a40e29162a2df3e7c66051638ba233048adc6f10dde0f0cab64f9f97563e7c60b514989ca464a7cfc929047a33341108f9ea28f1bbc37685fb06161b8a896c6ef0dda17ec36c44bb8dde1bb425d4c219842107c6124929975624a412547e580ba1f94635502d8dde1bb436c86db09c20bc481649298c2624a2866d36f177d42d62bc8d32925307142e28fa512521bc437785a7216a337c37690cd132e14b429986c709f225f2866c34b068a0c3c49850b58dde1bb436c817b0db540b690f8aa6a01f2eac60b4fa58de21bbc1e1960c9f3f1044306841100be465a7bec82b0c193dc68fa8f69905e183272ac425196134262fa8d051ca930b62328c2c996b10748ff4c8b8836350a303c5ab0c0d24a65d5824b0c2607141a58345061a2eac12585c51a121bc43778d050b4e0f0c1a58345061a08844948c19194a31f46788ceb1ed2339a494c52d0a660f0c2818c8b18ea32b46588cb509ca0be44944c8b8786383c7b88c8b190621346404f7185ea24c27b4c0352331393e3638cf9196a0bd46454e0f9c1e309468f84051a0d383e7078c1b081e33fa707c40108363072684c6f10dde14b437685ed0dc64eac2d34bab9a12383c5d58e4f0bf234147afccc9083232f2727ce4f19813b7e678840d19d52eae0c48e0f1a1208ec76f852d0a66140c1a58345061a393c68f8ceb195a320469482f509d22eaa76fc23b0312383c68480450442071476f8cc5083e332276fc3fd00e614b429984fd07f6162c2ea83c3069e14dc1a58467031604d401580b72486332420c8d1318fe32a46738c6509d247b272ac4651a05393e2068cc89c833904201840d1a0d390668f841919fd383e1208ccc9a1309046848ccc9a3306246424d099a1208ec1108d189bef33ac0358ca49a33436c6508cb90bba37d463c8d1919be0bdc9108cc1008a33246fb8cbd0ba2383621583da9bef0a140c38c5e9a33436c65c8df518f24644378853706a214b429281c5235a33041e185f924ca4654682842f0b9632f4662845519a134261208221105218346664d058de21bbc0e283c10ba2169a2d7c5af0b5a3442670c071008a08ec0534cd78b9a228a65dc5eb0bee091a64fc37f0a9645ea628c54b19752d2e3e887d5162f1df486987cd108745cc94e46a58d4a210c4004ae795ce2c5c6da4b3780a22c76023818c8f3b1e749104a9b9536419c81e841320e12c5e81e841b20e12b9e5738dc7080a4142573c401081e36aa54dca9b20a20ffc8424a9b87c2101c54d4ad184463e22553c5e923552a8680e8401201d2a6e823840120cd2a4e2828c4494430e042a69367127d27c63be94e8936315249559332935f14f426a49679f4a10047cf49578a62148c26a49538aa64c22294c5290af5251e2a48d0491c740b47b8822f1b8d23761b692f88ad3443c2b448cf9ed210047af48b786de1c1a451c53d21a9217e15992be8f970adc3278df68e3f0e7c38f47b38c261a0a331c6630abe11ea3aac361032d1c0603b93c08dff52ac23f4661871607d22ffd4a7083a10447e745bb8066451a1f8c35b07e105ae0a3816a8a7300ec2dd452781f255a225ac6612a4111e61a680570c5a0cec1404463a7463b7a1fcd50119c10bee2a8937e85db0f44176802a82630d6c09842b5832258aa154c38b11450a562a492450ad5099e1c0837d06f62d0210dd5672dee08066d284151b8107be17392b105c904ce72e96c31f05028e1b28198811b028c338808d02664b946f68f8506e219b47f78029093611dc22180eb01da190401c856503661cdc25a9351055104ce014849b014619c40468477088611e407580ed01e2036414a81ef166e092c1268f4903ca0acc15a81b30056168c1e3864d0ca619c433680390aca1cdc370884b06e6573427c853902662c743ae837906a507be014808d0232028c338808d1bda3e1414a8029093611dc221847901d603b407880d90c9a194c32d866d007215943ae81b30e6e1b84ae681ef05660ad41008957116d08061b995112bb24ee4a3341ef8aca1cdcae683730dc2110c1d181ef288243cc8df9289135d02360518029093600e42b2812703660234338824d03ca196c9728e4f2792092c59b864d0ca619b439b86e1040203541b98027032645342d39397060a42d2100c6530cb605fc894408d8052126c0518127017206b40d9864d0ca6196c338866d0072159439b86e106e6573410d8f8508c6099c7f780c90196023415982b5040215ac46e9397229a00aca6690af088a0fdca2a42018c82205442e820111324d4c4714201902e) (q (ReplayFast.packedGroup 6 0x17b42f884330c1233e46fb92c7096e1792426c5f712520f9c68285d522fa014c3ce843527d62fbcb7680a7258e33ac03784b722d631f2333c92907ce17443ce81c51832199c675915b084e32941168ac68ccf0f9c60c85f70f3a017c3338cf90bca20d625b92ce8ccf24a426192d307ce318c2fb8d050f3a199a371c3e7093a4512333c5fb194a3d5c1168f708bef24a426192d318d20f9c6788d050baa1e748a284350866109c6128d431a3e00c411a805f2435130e1f384c3259d16e63f48c7c898724a41f3877f067a0d2c95f408987ce341404485f9090e17cc097408987ce022424384c3228a10ac09744c389860f9c682879d0bea17dc6648cc1197232844268cde898702241f387df086e3332044c08911a2322c66040898cce0f9c68289290112130c6688ccd12c617ac61b921519a9130e1f08487098630a2044cc170c02199c494879d00be53647b886e3011200bc2dc46e38cce24a408685b88ccf20d460b892907ce45f4316834f067a0a0424386e3140a0f9c68289290efe014c1e085370a5a0d2c29981c508fa199c0368117015a040c8aa96e529ca04d2371c6e3140b0f9c46ac42b2289234e27d86dc909b08ac4264835890e0f9c6828081228a184441a48d1890e0f9c68286010fbe20d61f784428fbf45141f346e3890e04ba1f3ccbd0dc633441f3892912c632f422b8c368dc711541f3c3e711a918266758345069617b42f88d291c1e32b21f3cbab199a0f9c30486e319fe342468746e38c12331437188350fbe30b2371c609198a1b8c41ac3e7201e3492371c609198a119467a82350786351c3ce89290de21bbc0e286e30b9e4b4c2d38c6d0baa4672371cd471ab603949114609998a1b8c2d586010f3a175c46988d5197a305c65c956f006a20d43049113105e47d46648c610fb248dc66c8929038a173c96988d0906b175c30f85ab0f3a24a441588350c124acc11a8ca524824ad246ac3e71981234e1f38cc10fbf24a43ef48d1a2b6316a3efc42f024a5bb2371ccd10cf6338a2d7c34f068a44bc95a43e78b5e331437183e70ce2338a1f3ccbd1252115422b83e71aa6258c62343e78dc632f422b85af07c214dc296847d125237b461b8ca100960f9c2d783e1125208b460b806d022e50323b7d16f19411b8e1f085af025d130e2f5812e87cf32f41f384550b5e33121f3c3e70b5e1e742618d390fbe34dc2ed92a1097e34ca261c76f07ce04dcacb85af07c21e7449486e30c0210ec56184bf09863522371c3e7026e565c3ce892908ae23442618ac311a6334449486f10dde07144b185cb188e18442d343e79252149429983e725a6135437148d1925235644b18c488dc71b8c1f385af12524b4c69d8d33097a2b3a3efc6771a7d1b8e22a8457125216e661b896319a10f9e6348c630b5e0f843ce8929067a1bac1a581c52b2e0f9c2e785c5282a31bc21d8e4087cf0f84296853307ce13e463884e515a90f9e2dc84e707ce31542f4912b18b516e61f086f10dde14b429985b909f644ac62d86e3154e31ac3f6882f254d1b8e2f6902c8b73235456285a70bda10ea1f3c6ef0dda13842738c552256316c03583e724c61fb4178882f0dc64a9c2f68c6a8b5f1e744948cc90b721f7c2ed85af25a623443de8285105246443f48c55140a31c489591ad18b528162ed914891a316bc2e786ef199224a496987df0bb616e41f0879d0de214b429981c518ca339c46884fb18fe01a427387e9186623543f58ca90b4e0bbc2fd923f05f2344a468c5af0b9e332449492d3038a1e7462985b918ca06241f084411836017c9368757232223449188d128b5f1f7c2ed85b91992314c1f0879d12521bbc29286eb0dda14cc0e284d50b5e2814688860b105220b48c887c10fd231fc55784c118ca061c2208c1b1c8248c490582c11a26138467388d10642162c8ee4aaf9a2214cc29284d50f3a24a419e834b158611040c38c65155e339a502c7df0b72332442285db0f3a281425e84bf185e31bc0c387bd190e20a48c887e8940b1f7c2dc879d0bb644f450247df8b72332462983e10f3a24a429685250a66342c3ef84d51aaa12f456184411902061c27d8c8509ce2b32640ccf31aaa0cf41a58c6b155f0ba41668aae8fbf314c68585b919920f843ce892925a6565c63584bf15863464220476f8b9e32022dccc532ade24a42dc92d3197a317c3ce892918a6332402285b925a64a641608d190fb21f6c8c887df0ede496c003926e9a33342c63584bf03123214273916b0afa441a54ec4e5220617922dcccc918a61e7454e8d0b1aaa34642dc84e7220e062c6354a9d99b22a7476f8cc90f3a176c8b1916f845632e28b1cca9097a45aa76fca9d031231d663a822b18f92a762d78edf153a337a76fc5db19921e74494912b1dbe1fa463c4edf8bb61e743f6882f0c0923468c886f10dde23442d385fb235a32a2720cac915861a8c5564e0f861e08a48c74a9d8a66149426a852d07c21b0427c8cbd19922a7466c45e78452179a640c9290dde1bac96995970d69314e33e8ce297df0d3c19e8c52953b12f42728bee8f3b0ff48b1879d228a383a3ced163125201143ce95ff0efe2a747208d2298a704841404a9da2c624a43ce877f008a57fc54e8403232d2a767208d0a8f3b45bc036852d0042458c37885370dde07143ce8a9d1a4617148d385a6953b) (ReplayFast.packedGroup 6 0x2a862a08a9b8e6618ec9ae4a058c764b5a4c8c7330e8525a61b5932692cf190406c86c1250925462ae96da924f443c2b74917818e23c2467c38103e9222e18e83ae910312342b645b782aa42c224ec49d0a7e127e0ac8990893b127c24e88810aaa16dc338857a910b09040fb47298a7e155c394857a91030f0c1e0849f0ae3124421d449f8242127c0db8936893f048444088850ae21bac24f895e910b15e40108019004e221443e80cf0182312a442c1230eb922061e183c50aaa11f406c85b702420084013835b036a06c445581030cd225842a890d090ab05644af479d8556215239fc55309f51b8e7f18f3704ca381a090c1210f3a101c39f86e307823f42371c1210f3a103439f83c11faa19f4371479d8e7e0f0c1e08fce8e7f0484200841311161b8c090841908020f0c33e8fe08dc71b8c1fe80210032221444081210f3a245c11081210dc60f0c1e08927207a10640c4818b20ee3c2475b8241047e233c4b382c90e7e0bd43df492784420f0c1e08401081a415c0c4818b047e3bfc75793e912cd245e1e183c115411e7609085070f3a261a442c3c307822a6a090c3c1110a048448b48738a7e07662a9857a8243249c3718873047e22141108fc11f0604843c990db24420624b4b41218782249c37188731fa6090479d89511fea08843ac81d904c2382c09095d090e7221443984031fe5254633c867b212e0f04442840320a1249e1e18fdf0782249c7f984031fa5249e1e0891707fa008437183c1280a19e47058fd308b63fd248bcfe507fe3f4a440c125014d1b8e37183c1078622042ff867d15cd220637189270cfa220448b492787820f0c573488187860f0444087e5880210346d346e38dc61f9248bc3c307824c92440cda1083236c22b8c3c5078e15c23f2c3c307821f946d28daf07fe36da3f2c3c307821f941e183c1207e101482e484d8a960e1489245b78aaa4f9a0acc1590b6e1e763ce83c3078222044268927090e15e456684011a5522063ce83c30782346c243857915861004697484d87860f141e083c7140a2a6c2b8c5750ae214ea3cec3c3078a0f041e3879d090e2a6c2bb85731a36249c29d45b787820f0c2db8881109a056444584131f9d222e1e18fdc909b05641e0840708023f42371c6e307860f04426488190e6056444083ff110b0f0c7ef48818b6e3f92439c3c11fa5213641d8da1080e368a41dc413080236b23f2c417081640da371c41b0dc516de4c3849b0b6e121c37980190782009c06787e50a862204ab280c10efa20ec61e8c3b102e43ac2a2856c8fcb0064013849b019e1f9441d8369195e222a41dc48702b20f0c3be8785102e216c2b793f70832100422d8e290cfa38aa3f2c4870fca205c2b6851711161fd654e95648fcb0f044a847df8382070c3a045b78936121c0ac87df0a1215bc40b877d21f21f9486993f70c5a05641fe86f3196e16dc41d886e8fcb559443947dfa1f2126c442415992b605643f2849f12d243e448c8884893f256c3ef83c30782127c48b47df92b61f943fa884d0032009c0678aaf17561f7c44080c1093a15dc7194bab8aea15dc8424aaf8fea213455787df15862b342aa90ea959b34c42bc8d4c958742d46a84aaf8032009c4ad80cf0fca213444080c1093a30fc7198c410ae643aa3f2c7e502b2261a48cc3c3078224620acc7f502b2205c3be90d324e2116c9fb4159909a256c2b685450a96151c2a48159154f0f0c1e28493107d05660ac8980953b030497747f5909a1e744c387f5109a2a743ce898712b6164400c80c1018e222c47b8aa701e222d42a5856d102e434cb1e93f703ee18b441d4aa787860f049dd47f5a4e21e043be87f5102e15b428b845c953b124c4ad479d953a15e42ba879c953b0f048238d031a02281248cc495122d03c61e183c50ac203c423e484d92b6121c1e183c1087a2464050884c935f0e041d5484d9116006401380cf078203044268e23187615cc4d7491992c6261a442c885022224624d7c3c11c4630f44d74a058ae626be2bb90ea82b34eac1e18159030223024b1c48707860f0421e848d0142222a4a8c77d21a65094a74492987820f0c48bc0a1087923461b4877d21a6217eaa49270909b115c22a8cc6907f195c23d47e587820f1c29e87e5298e135a3f2c3c1078e26ba3efc4bd097e53123cec3c11a2a345c2b890ea8dc70f0c1e08421081e40d2333c95f12a243e448b464780825132042c10701090196055810700c9182625495a7261117de358885e8bcb171c37e91d28987135c99184d887cf00fc1e6435180a6022491793b48113022466283e70fbe109c30483510bca1b8c2fb892907ce1dfc26192d3011234142e880530f3a455c160833d0dd61bb41a584b70cce191c56c4667846a08ac6068c1d18262a742fd8c308c130d4449483e722fa014c3ce852d068a0d2c21a93eb17de5bac67096ed014e4b1c0378ac726120c3463a81ab17c62e840af8a7286a324a41f385d122fa0d3c19e8351086a4fac921828086a3179449483e70efe0b0468285d107821e74378853706a214b429281c50cce18245d5915b232a30a4659883f1aad182660e8d2308661822333c3e7259e17942fb892907ce1dfc26192d31a0a0b043ce84b70fbe10cc6358c29153a355c2fd8cb304521f922f2c5f712520f9c682879d109a30643338cf31756))) (q (ReplayFast.packedGroup 6 0x28c4abe8aba897714b437685330976234a462c6ed15960d141a5830d156a14b429984fd1c9e2b12460c6ef0a4a1bac29986b70d72173426b48bb8d72474426b48b599e20b2c6a448ab9a4e0b2c67546bd86960d141878cf119621af46a54879986202246088c19068a0d2c609830f0d7b088c9e5412f999a1af409743258032237cb21412f99c614cc37586ef064a579c292812f0b86135433e8cc919b2331443c8cbd182e12f42108b7c864b0cf41a59683025f0c947d2812e864b166c1924879811232e464882cb19b11af666680890dde0cf41a286eb069606240c582e50d7a010408f8bbd061a0f1c43c95e7107d21e6299852d09fa02241a5833d05ca32e4664834506960c3463c8cdf05f213a45b546bd81120d2c19e82e519c60d3c292853304f619dc3fd848309ae1af42e0883f15e22bcc1e58d071a221304632483f811220fa35ec5330a4a135c375808906960cf417286ef0d7a19f443c883f907e324c64d82cd18ad21e657888e91f4a346a41fccf705960b3c63147fb8112324461b826519a1168e5f68b8521f22f822cfc5f1047e557a2ccc089193a0b24638459180be103c6fc449f8af21b8224ecc2108461094699412f8ce219f409743c78dde1bb4ac143c58b161b621e1c37f2179084600c839704a60acc87394c9032611e4aee802b29ba08421e0c34706720b921c9c0190f321d72090c121072638b422a8e1e8727116422d903e824341f471b8457209503c624a8444816757cc51e4019893a261c41f80190242256a00cc01901e20e041c980b30b3e16642c883c3078a168c249958d08fe11ec09780d90a5e2464b3683c704d64bfc86588790f9e0f0447b83ad21ce0d5c48f43c7872622d21e0c903003103c66458393118212741e083c701e212744c3801901660f0c1e285592b1a30cc24243c780320e4c460837f093a261c62a83c6878300641ad8c8b01420e4c460849d130e00641e183c1087a121c64f4393893e0e4c0c786eb0a824cea1e3c01906b602cc1e183c1078e537c8bd8137090e5c0a1c9c1b1130e2eac1c981ad03621fec5d580f1130e006444ece4b103e1d4c447c3812c4d03c64c3898112ea14144c380f1221e3112078c01906b603c40cc47fb8362223a3f9c7fb0fe5006600c89449133392c8bb887c911f20fc4c3487d86b626ba438c39518a521be732965b2001009e1c890fc8033127c00c80270c761ccc5668aaf06da06cc96a886ba3760eda42ac36d22011ea62a4888088c31cac8ba40219e7a363c1178fc2803306cc0d78461090e12744c3801910de21ac2a58c608033008400c4159a79a205a00cc49d130e11842438019035e215444e80bf26fa1e042498767271222aa010c1af08c2121c24e8987004220fc3d4402188c2121c24e89870a9615b440b877d102a432c00c81b32cba05641c890cb04d603640598599004258a4150834725d2087242ac89910aa152c9c64855a6fa23123d4c8ff1182152c9c74315846a08c46bb425f862a097c11195b0872725c4282897c82b321c49be88e6803300842cc801902b20e3c89481b3093a0e4c85f85990b3e168c2c8966d130e02cc1e183c5090a1514090887c82b306cc2308487093a261c0d787a9076e0dbc0ac47a988c2121c24e89870e66056645d854b02b1199e373838d0f5105660ac938d111d006600c84610cfa0e442308487093a261c059910106720dbc0d793491176266c2a59629226100662c8801910aa44041b7836b0ccd21562c880190e662154333c1f9049a16442d186b70ccd2156399849d0366245c052812110a9245e014898691e303cc1504461893a261c49488f103661182478c8f11fd2257c49486770242006401380d5122e38ca478c9290c5a02cc3428733024223c24b1c2651fd125860608e0892bf02cc2cf85910d0e1a0c399863e9253127c1b783c30166167c2cc8591078a168c23d847f0ac224a47e3966c91e323c4318895e92631d2c37d4895869e31aa43cc931132e1b1c4be42a9957e3ce212fcf7b044e3f0a078c0c1112902ce059849d130d02ce320896104be03c415480b30a9245c42b6832718b502ce05988788553097c4b08641189503c664280f10cb6097c4b085490c824aac9a982a90e25097e4b1825e88c312342304961990a3124338883f07860f04650843b12c132861e183c109123f9c7e884031fb9312641f83c119421234244889512c231243358fff08aa3f6a624c0a1189132867f88c85907e32142498c8b82422582642c641090e3214625c1af0366312a642c487107e19044a280b3132d32066d58db50806373263ac0d90172049a636c37d075931ae044827c98c34e349464c5ba7f2205a4cdc159133531562a4854b1181314e1b78cc2989715248b8856d064e0e3440b93f910d531261e183c1092a10fa623c35d2301310618b83572c9e4f7a2b4c5692be530fe1ad8c9e987b0d7435f4c3b8cb24de2619c0d9090e5aa247dd1770755223e447937d11f52a9e01c94da926f5be440b483f893e1c9c49b83a50aca33a40dc849b107d24de2af8657154e348409089368ccf0f04052818b0242136c3334c2da47a0c3245dc159117520fe1e183c50abe20fa482d443076d21f643e88f111564b044824c29811247e25f7c39927792eae1e183c712a12b361ba863b0e0d2b0e1ba9300955f16442d186b70d76) (q (ReplayFast.packedGroup 6 0x4b92010c021152208c49124a919ade08d479949af87220d2c316805721ca0dac87980490f950d2e1b5834b0dd61bbc04482e7152222542e386b506d60d2c04482e507220d3c548827b2bba0edc0a489ae952306cc069836b0696022417282e7007e1bbc375818b029e1ad4b4185c728da55bc3fd8a98935f02241a7889504f619b41fc499b8dca1ed228dc45d0a36131a4cbd54708fe26260aa864123d1261e2e0911a93032414390497d8da21b2c24e49758a9611a23a5c5490e964cc24b8c3ed0659257e1ad953510f9256e09b89f0928b432c858471d8ab61c72498c49124b124a63be90d329d243a437c426f84de09d41a9491f85f20bd47c342f79de20bdc7704095813a02540154919a40a479a00cc0ad0092006248bc6b121a924162f991150c42127a2ddc5bb0c421a9c31f40858c4217d424e402f80b200bc0424143a9d2050c93849038aa64a5a47fc6910dbd006600c92748f9700643e542ed80320bb247bc019289d23a600c914c91cf0064a7748d380325b9245ac0192d6522ae00c967a910b0064a724879803258ea425c01928e9197e00c865e842b006410a484580324c0a41fc0191ba51f8e00c926a8fc30064a404799803251ba3b7c0191e411c2e00c94728d7b0064a13464f80324ce21fcc01907f1182e00c87988bab00648f845bb803231ea2dcc019266d16c600c864e8b5f00649f045a78032448a2ccc019273114b600c93968a4b006499544638032118a287c019236512ee00c917e893f0064385449d8032169a015c01900550f9e1b58904863f011c7064285808a2212097c549126101ee02383d8807f00fc04486ef067a1bac1a5807b0b9a4ac417286b680f7006401f831f01120d2c19e82e7170220fc028849d038e0a14097807b21ad04be18f808906960cf41738b810dda2fac097852d068a14cc1f384fd06222f8c5d086c7063233e21f3c31f0a5a02241a5833d05ce2e0441f81370dd62fa43768beb025e088424e86ef0a66212c89692b51d9e0f9c5394285803200fc18f808906960cf41738b81107e014409b86eb17d21bb45f5849d038e14b41a28533004606146e98a73050a44b41f3d2090ef653a2142c345063e14b43768beb069614cc27e831117c655f45d041db9db20c4410b412f807e12740e381db22b6173418f808906960cf4173812f170220fc29991110a5a061427e412f825e00fc24e81c703b6456c2e6808906960cf41738cc9063e2e049329111038e456c2e682850c1a20bc8fa83e7190e0b2c63e43e7907e0f9c24f82cb031630ba24fc83f031630621f3c03324750a1641f808906960cf417384e10c021bac64d82850a1e0f8e4028f68850b12dc4c48e4083b7127466481db0a6614dc044852d0a4a3254142831f07c61b0427c8be287c7006424e8cc903b614cc29b80890a5a149464a8285025e0c7c0e386f10dde32742fd85a70b520f8a142c08909c213942738c9d228e31ca0edc019025e127401f831f038e022437886ef067a14b4376834b0a6616c414285cd2562169c17285d50bf6182c27c882b0f360f9c5568b8516fe076c107803b16d21b1c63843e7803204bc2d8849d063e1bbc37881c7007e0a142e685a7256217ec66483e7093e13941f1449f99d60b2463343e78b3233e2142c12f0b62332418f8285115620fc2ed91d9105220bc8c891f50fd20f9c0c28c7c87cf0b2c2dd8c87030e30ba142c08906960cf4173831f170100fe664831f025e00fc07285b1050a339c67f82310bb647644158829105e1e6c8c891f523161fa42dd8c6518fe061c60d42858b620f9c67585db050a08cc60c86050bb620ac414911323221f643f48c63030e31f2142c5db0b6221148ec8285183220a46318187232216e21f3c2310fc2127c1f3884519810f9e2d886eb183a30bc74291d9058220ac88983e7096e1ae224fc2310fc6062c62f40e58112324201fc089192232e418f812f0c020224118803f049a2b1a01fc12f046212740e3915b0b520c7c65e803f01ca076c3cd8f7c81cb04bc118831f093a071c8ad849f197a1f8c16080e5031631ba072c03f046216a437586b9096e03941e6449f81120cf4292834b0a661a7c16587e105ce13545be84c10316319218fc12f1ebe338c097849d19921034660841f063e33142328cd4863f071c8ad85c919a2107c2128c1719723314044834f0bfa175c30083450b5e44bc11082f30c0e20b43e0818b01120d2c19e82e505e2088424f83a5063e230441f449d825e18046718089069e0cf41a5876f09760924469849d10f222d435e88e918223094617841918361734958867b24860b946068c2b18160a0c47348e981120d3c29b833d0a5a14941a58533084a107464c8d491a0e1734958867b24860b946348d450506310c473c2c904ca2a4245accf1084a306243cce5518251af6044834b067a1a7c173860104921dbc1a286bd18223094165840d10f23074932830d181e0bd455546bd81120d2c19e869f05ce1dbc21284111932347c01988b525861af43c9926521b637d464148d3825e180404484bb04921dbc56344bb8312234c09784bb19c523162ee91ec89770d141a5830d01121804122876f0a5a1bb429986e1097615e427e88c515c22aec56a86c71a96107c69e48d3825e06240d780890c0209143b7852d068a1bb41a58533061a12ec27e8ad515c2) (ReplayFast.packedGroup 6 0x9ba48bc541122d2af60c7954e956b05ecb1c46078bae181a557c08917b92ab6044921283b314f40ec4aab8a7a24c21fcc72707f128b629e92fa8bef0dcc2fb4a058b82474a1a7c341069d2606044925c850b17141424895867a2252198c6eb28fd0cae1958330842b166c10a484baa02212a49ec14b2d4124568a7930a91ef211447b4879873621e2489c375285d1c2e15b893c869f0d3c38547218ab625f4390446186de0e5423048fb85761a72470c4a912e11186395898108c1235e47d856a8fcb0d6c3f248cd86b60dfc2a58c3f075a042486748cb86b643ba3a7c37514090a0e060874e8187030c1ba81050392071431d95df0505030e0828017004a033406148c9811a0442463c549271d225e39394da8f7f0e04a97429d8f7e245418d891281870a3c14e818b112e030c06088c3838e07146f58dfd0446380a061c1c5118623240618deb1bb20b24701489783960714929429d851e099400f875d0ed6041437581c70392071446580c1037237646f5889711ae2334461848d10820364470833506e60a7446488c70592582a470d0f305860de447048cb945a232a470c8d7119a230c470835928a5232e14781c7030a2aac46588c30186378a555c0c1112d28b6132876b020a071c0e594f892330fb448c4a259cb2395a3b5c7310ed528864968317123524461c0837d12211d3e4ba80db0e9d264e0e581c506e20b924bcc36912b70c6c1d548df90ca3fda452c507188921f62a395490ad916ce1ad837b2b8a16cc871486d8d3e21f2363d35b0af506ee0dd8867131a1b1c2c985a50d6e0d6c1d696b90fa224943be88de90cf26340e381bb10da0cd46b481b1114a1b660e2835b075a16ccb5c41bb83761cb42cd85a523c64daca6d46c786fe06c445845b38d3e1f444ad82ea876b1f4449f430f826e52a20ddc59b0b4a1b643638993070225e42a6830f0a9a2634433838106b606ec0d888b1276e53441d490e312be04c43e7815502ba16cc865885d076a06948d79353123602ac36286c30c3e3e7a187c98d038e072c189830f02aa0cd41cc886d1162246cb2681a28d8f264c4c68979125a1b1c5104a198aae4dc24f8c35d2bd10ed60e381cb038a567c19a83b48587063c161491f86b623f2486c26b2b7a4d4a47ec54b075604c43e787d50172432c3e681a50ada03642438126914b0dfc1bd88a491bf53a443ec1371145199e1458f8081df071c0e4839d01dd182e2a487128a5739f478b82cf1da90b0e37683a121e50a3e0e3801f0396071401288df0316226c0c4887d0a5633b461683132336182c19a839b02060b94443828f06b222c448689931236094433380db1c920b0c72b452b910e0624295892c8f070e7c3c1452b838e27c42958de290fb09944a04783838e07249f2435fa85221f2132c78306be09941c78395066a166c2d281cb038a1b6cad981c705ef23f448f82f71dd9247e17f891f1ef523f67e5891f1de121be081847e8f071e0c13247fb838e07147a38ad11f991e0e1c7892c8b431904437435f91ea09941ca838f07220de448d8993125a24341af86e7055609443c1426584ca23d40d986eb002e009406685a10ff521b60e581c5076b0b940a78ce484cb07240e5826506de2862132c8f510da09940e4801f03960d4c4f8875c84cb0ed443688fd13e2384c0e282651e8d27c600b8025023e0332436c8fd11be23d44f881b710d927c647a8017004a27c444b81b3019927c60e381c504ca27c244bc1c7038a37f46ae82251bd521b60e381c911ae06cc436937d0ef6432c0d788970a9611a49f288c694330d4c0d988e4924b2634492891a81df03bc14e49f19ade26be79982291e3d25b67998d85044a3dea492c6a312d923f602b90f30b420ed47ff48e5802e007c01280cd0eb922f61b680170392071401295989137027c46f43af862e0eba41dc9f10fa11f9618b963d2bdd1f2e1bf838111791efe18c831d12491dae29f8669892e4962305c59b038e16940e5830d06260e6c36c45ff85921efc8c5428f8d82071c0e58ced11364ab40bd88fd239e0a3c47245d5866a0c32295c0bf11e90fe631983f90e46147c2959115067218aa1fcc33506824454291862a86971af48b443498da21c7216ac31705a90b5e04d81e1048508463589272805300a423c834b07225324129836b069257741fc83b705ae0ba417281df0ce2182cabf85ff038a08448e58cdb182a50543348ae1239614bc29a818f0baa289436384f914591756320852f0a6a47a4afc81550a061dac64485d515791dae56b85d58d5216c2014c34b0722094c1b590f321ca1dac3e587e50ed60e441a5825306d6510416b94c9076e09dc17585c70baa046433683f91cc200a22eac2a30baa0a723e5d0c703d6012c3e547e58ed602e41c8825306d651041a590f329920edc399873525be16c408891c107f20464ad78a2914321a7c316959a8ed70d2c873839121ca094c1b590ed04f607a43f288e701f2364a089c1130ed615b23f2c36b04a609ec1c8834b24fe172ca2090f30b62470403b802685af094c1a5836b07220b5ca43847906a517fe03c807f05390b5e1c882530bfe431c1b5834b05ae0d4c0ef81931fde084496a8c7702460a744f68ed28bff0d2c316805721ce0e4412989af0b1631dc14e8aab043a06cc3dc421b8bfe086c41d87e51b412aae4d785bf0316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c23044c7886e41a222ec45d0fe6131a404c1b5036e224c40c8809129e21dc3fa8949092e1ca240cc1b71126206449a848b111920260db86e71126206449a81b5036221dc454848b0aa20ee41df83bd018220223fac3b9077a1fd245ecdf329d121b6869877d29d221b494e48b98aa6481a453c87f114313a48d7489f87b628b2449c819036a2564444848b11251da63b488108ecb0f641eb80110ec920660da889f103206c444188b8913f229c44f883d114e206445e889f103206c4a848a190efa550445048bd836222fa1e9c3ed065a561caa384af096219c4a60849f07a60b9a458c521065922ae1f68950914f20640d88868913f06dc40c81b11151224e1dc83bd153a5422446c1b510ed206640c88838a7e1cc449848099012117243fc3bf077a14743c881a290f3493cac64819903221e443f88bd110521fe441855110fe06d4b28889290ff06d4441837f0e5a20ec555950f10fd20ee1ae96b9075a130441d48858b7213642e6939e9107220c37283bf077a06d40db8877111a253c44288ab0a9e24ec24883ed1262195c54a4885836e2214446c6e5077e0ef42a887c90ef6213ca7484c12539220e44f8883155606dc442c72d129d220e2a888b090f306d40db888d2ca2252240cc81910f220640da96511119206644283b90776206429e8555114e220c1f68d1f2612347481b877502f205bc1e8844b003d20664428819036e250a40cc49107720eec46d90f911060fb481b907111d223ac06c88192592561c38b899490330dfc1b48155103123ae1f689192a8e11fc967817b030a1c5c8e582eb124523a61df83bd0aa2265c4cd80d911cb1e24135488386fe06d4a87888291b725941f683bb11b615dc83848db926206d443f88db0aa21cb44b948db8dca0efc1de851d0f0a5422469c137118702840c648bd86fe0d7437283bf077a505c28e48a7914e22c637283bf077a06d40db8877115714743c29564914f06741dc83bb0a8a15442488aab036a06dc49d894f09520fb48f39309206e1c5c0bc816f07a211fc19891da913f06dc49c489b81b2221e1f68996910b153c1df83bd131e1b9428e8785036a55944444879836e252243ac55d2611219e1b591a8908b157ca9c483f83c6185c12642c38d5600920d5c2c30355206e8188dcd04523ee23fdc7fb20ae101483b47fb883a104481e47e98f521f8e88795168fc3077caaa47b5877a0efc3da407980f242e23edcb8b17e21a8c60147998a92152c53d47838ada15242a58a8c8e43195c24d863b0d091b666cb82291f111af627484e51de50bfe7d882ff1e31197e7798efb09ca3bd200bc01715a1118600b84608c9f005c3904019802e00621a5c0170695025600b8094810b005c04245b9802e25f22d9c017120916c600b8fa485db005c17645a7802e23da2d2c01711d1166e00b94308b33005c4694593802e22aa296c0171109149600b88788977005c32f449f802e211224ec017107d0cc600b87e285cf005c3f042c3802e1e6214ec0170d790a3e00b833084cb005c32741cb802e16e20e4c0170b61071e00b85a6838b005c2cc41bb802e14b2077c0170a49033600b881a8187005c25d402b802e127a012c0170939007e0158017838e072c13280ef002e03341b9801f19da2634458837f0db1007e147801704ca0c6c4964017802e071c14781c504be08842cd8593181a028430e4017838e0a3c0e2825f0442005c00f85a5110e030c01295e7019a30347998f7b1f923dbc7b180a711363eec1fe8fc10bd212f461a87db23221fa4776818709b62492066c26518260a3a012c887018603bc13283a5051e071c00b81cb038a00941b88867019a230c0dc80bf19da23e4475831b0b6503be13282e7018606ec17380c310ea07140e481c7051e097c3fd867704fa239433880ef04ca0e9437090f30e6e1e0c1cd82c3053a227c48395531449227e1cd87fb11ea0992173c875110d03be13283a5038a164c2d281cb05ca0b9c09b814f0d6a0d6c06180ef29bd21d613283a5038a072c08280ef06b621d4a7082e490eb09940e3828f038a097c110859b0b2618740508c131819099613281b31281099613288bd128109961478017004a099447680cd10ea02fc46140ef81de0df41bf87830586227a3fdc7fb051d226e14781c7038a3cdc7bf82231f792246260803b16d50a3e46d828f038e0714121818b1326226c448891a9137229c46d828f038a19dc13f889b2bbd229eb0e88da8f2b1e5429c4891838a3f34b308ea08f970d5c41140ef914e0e043e5891101de2242453c875129a0e341c588a701de240260cc03919d114be6b9852f1f6608946e4452f8466089c6bf4343868614bc3914c17863a47f260ac0c726864a32609c31d123530461118fb8944340c47ca82271ea9217e42f856c91eb00e451093d111e922be0aa88ae981f5be43e84c0d838e07144b6404fa2fa013c26d4c0b89a20f549f64bed841203fc1504be393da454a5f0c6870c421a225eec071008a173c6144bbd860e0c0c1a94bab8256018439c40e180c202ac0704b8585724d7a5bfc5c50bde10c430e4aad80fe2ab25bec053256d2dae0958f6496d317042df870495e309cc136830495af04ac17c816695a306442928478958b0e042a4962e957f0dfca95493f8f9e24fa55ac55b1569258e4b18e0890970e5c425426f8112) (ReplayFast.packedGroup 6 0x28cc67641d58a4e007a0e9c1d303aa225a3dac7b52a1d2336177800e917f57ec3bd430584a61bb41cf865906a643f442283050d3256d2395c72b17fd22ce1b081989043443ca84480992ea432c40a854b11011cae39581b70e5628544108a19179e06c4404950e90431cac5e781b10f6a22ca395c72b074a2082459d50f14291cae39581b8901b525c406472b9166554439548bd8c2e23d49d8477987021de2459c821142a543c1be8b56906f0bbc0b24821906e20845fd8a15117a123450a81af116615b440b877d26fa2c8a45eca15091a0db40d788b30e0a15b2459c545144e229e3979368912f1d143e44821942a20dc5e6882128b22c2a410c48d2aa229ac2a58820912b0e7c553488d8ada44344084821904215b2444c8210f5121fe3be941e90ef123c9c74869a44e4df242fc2351b0520de50a8bcf035e217c41b8b5526c22c8241bd4d5106d217e50a836d266a20dc5aa8a7d02d22ff241bc48d10421ea45418b5b0182036c3d54821996e205a3fac649106e1fd2406c38106f62eb2405c6ef22bd20261c0837f150500260048baa81c3002407041438012050a09cc0090271003e004800e8e73002439c47f58012202a3e4c00910191f1e00488208b1300242c4474580121d1239dc0090e751ed61bf837d14951eae85b92708f230e6c39694da8c8f3b74256833081a3191c06891c7253d1e362bc90508ef30df45ad472ba8b22c8a391c8cd07851c1687b8816851b0e34373965d01b6094497f86c105191b263188c148b0f0df48bd458383920a8a28ecacd0c7618f4354849f0b4e184433f42fd871a1b9c865885d05fa1f1227bc2b30f1913d6129839721ce4324a2088950426072a1dfc36f1f8d0ef61b5910087770e3409890ff2a590ee61a092e886530cd4974400d8f1221848d795cf0d82055492f400990ee00240d688892c1200344c74327895222aa042c77b102a213c42f4009801222ca006c8f9091a1fd2004c00d11f2152c1df83bd00120ee437283690a3a1f1c3da878510b2205c94e9173010a535449c400980121b941dc4009877a0efc47c854b0f8e216400483270d3e4a741dc400991f2152c1de83bf0a3a1e140048137117a1d540a78920864f23e42a583bd077e14743c8800d0012136c194832706b60d841b4887f129224840aa896912664f7c4bf84a90ab60634a9288d509f50ca619483bd077e23e42a587c710b218b49fb83b98012263a194c8f90a960ef41df84db12121ed440b856d090e1f1c42c800d00120ca49fb848912ba157c32b8683085211ea194c8f90a960ef41df851d0f0a06643da881708b215b2042c3bd077e23e42a5851d0ea61eaa006c00911f2152c43483bf077a266437283690a3a1f1c3da878510b2205c42f4009865200242548541001a21dc2ad832f27520ee438486a7010a1c741a4828e810b16cc04284f88773156c19a833b0e464e9c327432f8ab612a42a086eb0e0a445435683350676193c9d28722801b21a4393899480130cbc006800906b61caa006c32f06fe1caa004c32f065223e42a5819d10120ee41dd888d0e560e940dc800d0142225c2b684870012160c0aa84f709ea21fc67e84430b8621dc2dc87172159160e404819d065e223439583a5001a06e405085832aee065a2c1c8f90a960ca4197888d0e56003444b856d090e1dec86581a501b256fa004c32f0e560ca427088f90a960efc1de85830ef61df486587c90fa2068c1d5800919b9160e0cb813710120674197888d0e560e940dc800d0142522c2c1400d801a25622c1c32f0e5623e485890cb0f9e1eaa006c8f90a1225ba004c8690b0e0034004858305f21de4364472b92861cac43b488d91f2152c19787331119225e40b877d102a432c44b488d914e23e2197c8f9065e353c4464897833a23e440483a5216242cc0dc815511a50cbe47c854b112e1ed440b856d077a0efc28e8753065e5adc4a1432f83660cba454c5cd07ad225e1dd8d2d065223e44b7850907da256243bc86913290cbe47c848d11110ca647c8329117e23e44bd8869132a152c1df83bd112e147443b832f067e0e541cd8943125e23dc18b919f1239225e4bd8869132a1e449ef892f073621de434889713290ca647c888d0652152c1978869132a21dc453d181128521de3958d4e90d323e41df83bd0dce152471f8869114e25ec1df83bd11f24e844308869235e1b043c495cf02aa4d4c2a488170ada09ac06c864111d521a643b88f9077e0ef49d08817035e06cc3d48868911f4d4c13595cf235e1904482487791f20efc1de93a10fa221dc44788f90a920efc1de93a1102e15b424386e71c7e1e2443088a926a6229c13595cf235e190449d890581b2055436088e890ef06b447c8549077e0ef49d088170ada21dc47c83bf077a4e843e8888e920312a4b2c48bd877e0ef445e48f99012261247bc35b29a51c96393966729b5192e1cd86cd0e490d0e2579468851f1bb43918343066a0a3c29d862322290fe632583f88ef31de40b348f5813618a4049801e91db12242b643c789520cb40bc817b0ab213e40c381c72a32110c0c9844b078e1342475c48711d34e14971487987da1c4c38886410d8221e246dc3f7065922fe4bd850512dd229e1df83bd25ee0e344534877891a21da449c651069122361df83bd0a9638fa40cc3a123091fce106801e88c3)) (q (ReplayFast.packedGroup 6 0x110a456c56503721e8445648df87ae173448a48ad8aca1cdc13396c90372039c0c087cd0d8224e450e47cd8c7605d48f2893509fe12bc95e83f50d5e169a3e5c3ed2b0d1ec625484f900fa481a2ccc559095213e41fa87b10b4d0d261b8865700722a9c1a4871d067e1b2c2d381eb297d12760c084a906e206a40a7817523ca21d42fc86db2c1e0adca8342678aca099c0dc42db87020dec5344267aaa21e84073950b04ce060607185990301099e1ad8267075906061b882b3073206049af82db09391e8660c80e68cff30640d4c49307da52c40ba92f312a256fcac384ff2b0a12bc0d48d6921e9140636a8312864f0dd41ce874f122207b48c241658e8e205a073c5650372059419385650372039c3d08165115a27f45ec888917ad039e0c7803f02ca156433f80e70a8205d4b6940e78cfe121c3d081652aa215642b2873702ea4c241fa83f708ce039c28089db0b422482280c5010f964ffc5b2467f831e00fc0b284a90ab205d498483f507ee28942ac816502ea4c241fb83f5095247943d085650e6e19fc3d0816509521f348f286c12aa2099c50d89e511be2872490ca1b13ca2b1450e47cd82ca1f34456c63b0a820dd438686ad0d4e169c1fa817510e91f363d08165095215642b2873702ea479498483f507ee1f3433fc0e30d9e03dc23b85a70396071c33f95a92be91f362ac817526120fd425491e50d82554488e87cd2c1e1b6c34c816b115a1a1449082d705cd24862ac918509020cd41a091fb12ad22b688e8477230a0cd41a088ad0cd647ec26d818b049522b6344827d1157090441bcff11cca042c6cb47a18cae50ac36886cb0b4e206407b80fd0c6a05943d086e1038e5b9cb758a328f43119c49746e18c2e1a0a280d3ff166505962b2816503710bde2ac89a9143a25bc4c4890683db012c8dc416582ca58240f6850107da05d44a882f70a422b0a280d6c90a0227ec4ef89f90912249caf94501ad92287472588170efa14044ca45a3abe6283a280c4890f4107b60b285011586148445581ec8a0307b40ba82f683db07b4b51848d0ade205c3be951716ed07b60b296092aa207b4246856f0f42205c3be897b2be629f20f6c48d0a021e844be41658aca06e40f68ce92aa20594499898f10c2205c2a4856b0ada5b2424389db13fa0df443c41658b46124c0f68ce9091a0fb41fe819d09c2419c0ba89511e1e13fcac384af02ca0bc487a45a383da1ae42d189432d4642822d1d55103da33a424685a3033a1384370908505e20e640718181115a3c6441b87ea915b3c64b0d8467213e41c42f088ac8b47123428087a10b451b865308501124107b62b281b90aca1cdc32b86e10a86063c40c942b2d3a07b4249958d0a6225420f6c5650a861b840c787371032195ca15969d0da21b2c2d386350d7205d40f6492194c2123c2b78817103e1df486987531242292caf98b8e949745649988b3292432fdc8ac8b5083db063c490958703da19f45254a61a19a0d6c87083ab0fa21df48698a6117be4cc45c04a558716123452a91710a1207d484286c109fe0fdc2338e7101ce0a2c7d847cd9506152499988630f9a2202541c26714fa54bc9ff831d155129f69ff8b3494d722245e44a61aa2e2e0a52ac8891781292e13f92d10ba5263e4c78a129467586413f4a258a82280c29d4a0b808e4872501c5410892112c06181c709b124ce3be90d312662844af989e69333283c4cbc9e521f2286a4caca032be627824c9d5f313bd263e4f490f9143d140624796a30a122e1c3e58bf882cb05940348500931b14245d3884d14ed25fe4bf898594ea21345d1497f8a9215b440a92090fd229523cec3170f3925f65e193ff169d25ee5e593ff16a525d64d189a721f226aa2c3c3570b0d25ce7d382f5203d25be43896c892d319f47c249658cae124c54a495da40a140a4acc2bd26bd21c624983ed10e1253e47c8a76929b186c05296249293077c863494396ee2f5c3518bc68c6b0e8431a86390b72193c336942a857f0afc2cb821c92830e0440a94e7103d24ee5088a0b07961424244903e9137226c97f493983ea233c1c389ea926b1484943493393ca4cc4507492f834e21d23a5ca1b13ca1d2c507485f90be206a496d49f2d0a12bc2814925895e43d2491c0892af5248617384b124ce0cb20d5c39d0355247625784fc8ff71fec640469d895e1a7248dc3cf065924660bd928e91eb05e447a49118c7643c2483c559033a13fc19686c10a624bfc17d80d9102a551c2438782920b094c13d48f98d46296247ac16f003d235650f933113d121c68ed81792b0d2036249887885ef124c1e9421791aa1cac182836f1e5244044758871142a203450a88d50e5623ac47a88710dba0c14566863b06de50d41db834105021ee4af882170046060c17b8b3b10122982438c72b10e20c1247ac8eb0e560c1446a863b06de2854b1f8341072a09f40ef880d891a20343c148eb835e0c1246ac72b0e660c12469d6290ef6545a406c8170efa545c5c4476b87824c3417543058e561dac1828bfa8f6b11240614305979e0c141e18a148ef3443c3d443c3891a1e82182cbcf0e56285418280c10ef2447c59283c3218220345414779942a1cac3da96090ef253da182c72b142a234c3da872b0c760dd48789407060a3002469d6092aa24ffc5ad489785662af44eb81730732) (q (ReplayFast.packedGroup 6 0x24bc01083ed016a1234b5887010885121607380b5091a2952010c4850042121c07380b514660db433d81af2b2a20e403b8968804329ac247856501ce02d42428a3311920db40d782e1158e29f40108f85262249a253ec6772bfe46f2535c0e7016a12145198559035e20e4b5892b51bda01dc8ed4a698e5e039a530cded264119d62c790fa890b02d4242818914c219ec33a891b18ba5bb413f4a61816a12140738189035e551c95a80732dda029c020827f0cee097c4db8838890b02d4073892f090e19d452a8969256a121252ac1af107124be24680b51f7e24bcb588a55256a563c7f3492f816a24ba52ac2351b1524be4978838946706bcac04839954a0a0c51845d3891a16bc2a4856d102a205c904877d24e22a2a2d7ca8d05062d9205ac0e706da0ecc2d780b500da06bc0528189003a46848e4803f107243b413d823b14aa19842e945698dae0c4a05ac5af01ce0ecc1b68565016a12a40d7883f119228cc2b4817b104d28ce30d88ad892658922b4c01d05c212a401f95a507b620e4193c5d3030a55ac53084da841f12bc36d40b581ce0db405a83ed0c360c9a05ac5af01ce0ecc1b681af2b4a20e441f80b502f628cc49c824b231256541078a68816b039c2b2836d076616bc0d795a510721ccc46485430ab20b8401f856911ea55ac05a88ac94d3202c0e54a338cee184c5198280944b077c1e090ec8ad320fc00e88c90ba615a43308613127246222e9c55909fa236cb31959c8b5f174c2d780e714d202941b6818909520ecc04d818b144a147c2614a258136481c36786d70396289411d91bc94d3174c2d780e70c131cbc25480a50136024c0c4818b0fc20f4c1ed84d709b6182449a85f92c1d298646092d89443011c02184d6937b01bc0399308924f063446d81c68ba716bc2e9883f02f612a4413c559065a13f41fa86cf0b4d174e2e9861b124d174e4de80e70ba600fc6b588270f72033c338861301621bfa2e9c01103c20934b4f82428b5f174c07383b306da15942d7817b1442026c33d91bd04762952519c34704ae0c443678024924f249c1264a218e6619f441f88c90d72092c10785a7095e28822d7c5d301ce0ecc1b68565146602940498189007e1f84399867d0cea0f4ca6782450a8616bc48d855907ea117c2b4853a9467174c4dec67d0cea092c88e84858ab212141e7924f238613ea413c7b90496209c2cb9128904f0ecc1b6961f049a4b948db80cf04da008cb3545d381ce1ccc1d98565104e28cc4de8041014a58648db803f25a2095405888670d724b8c530866d0ce2078c2e949bd937a19dc13b824c9467209c07387b90e6615945198041014a0624b0c803f0fc202c41e98a618ab24b8c4bd84af093d28ce0738827076629a45198a6094d31ee43f0818d05ae4ca493d4a61807e039c399836d0aca05bc3dc8559119229848db850f0cc225ea530d61f05ae4474ac74a5586261b5c5124a338c365bc4519482781ce0ecc1b68d6b0312062c413954707ea289411d827f0cda072c36788e8944b0f4c18682bb0b4d209e6b5809b012620e43f083d32a8e0fd451285a70cda19dc47494cf048a209cb31826e94970fb48574a33887a110c026861922ad05f60be8b84944b09fc14081df03c60d1c28785690269288636788fa937b0db40bd818d009248d48de802303be054a4c4c6710495091e1238cbb225125f62ac847d0896586245dc8bb09b125ee2a180cf236e48420f6d10903da09f24b9cf3b1f06089c7f9471d8e3a45c4554496fab4a0b8498a4113891a044a4a8c0471379217e5108951045608c4798481b9036217c6cf822d1f29255e79c89570462088c7d44957a042089c7c6495198223de249cc07700da092a499c25306da4c4c884492f835e039a493c24b0ab20fb422092cf09524c248e191e690871e24865877d21a6205442149219596222456448cf94ba43e454748ad8cc214ea3f0d11d238a13fa38ec283146a1a6e1c585a18b4245c233fc2810b9609ea330c5330d360d4a29bc5372b1a00fa2b4c4af0d3653ac012449d85c235aa1e9c6172c89099e1fc85b9004a194438e41a98a1215a20c0c4250832368a073c565037219fc073818119d212720c0c26713fa1594a7e8565037219fc67480e70302156413381a902ea19845668ac307a61aa429086db07ea0cb2330d6a302ea33a45ec8b470cc229ac360965f14a91e861b487a08f9b0254b7341ab8aba05d40d5467f8cfe1594a7e47a190c22c5c431467f81ce159401c867f0ea21cda33fc26713fa159407380390e6e18ec04682670372062c0c4818103520bfc33f95432d46123446f8f0b12e61e8481f42118a8208423d0cb9507962e4a3b5c43b008e110a31ac55b26d10c9e22184410cf64b3c13f804d2379099e2b281b904ce039c24e85650f4206e2133c565037205d407384750aba4fcc1b8826704a64b7c1ce81ab064e4614a20814b1452072435a863521fa4c1499389ed29ae13fa1e9c63d159a2b0c35485212cf2169a17fc3712821099e1e9849307a615940dc826701ce5b2460c81810cfe0bfc36088cf14390bfe2b280e7037206040ba84ff2146447417f89f28cff30640ba855d06e2159433e8675011a1cdc0c587cd0ed61f84b7696eb079e13ea1e9c5650372039c33f83d304ce5b24b3e908487a715940dc817507a622b248ac5f90bda) (ReplayFast.packedGroup 6 0x2d40d784a903c625c424983ed23ce21c40bc83c70be6583c26c8a4b231225ba010c0b50952039c1b6801d1e52097cb1f90bf016a0de425480e706da0074794825f004206bca6a8a1d2cfa078406c8c51135100762ac80e7016a007414a8475011a26f402180a70a1e007c24983ed0e0225f49a6429581ce02d40f18aa1095225c424983ed02f20f1c3808a4b14a9078e01080e7035e535442880b5143a078c48089a883c72054b3e856c803b039c05a84a903c6097c00e94cf029e19dc17f41e3895205ec413863903c60ad441f401d816a12a412f90bf0039097e2ac911d068a0cb200ec0e7035e02d401f82d707a60f6c12f801d2b4a11e41d981af09520db4193425f81ce0f4c05a82d707b618242ac84a90496262433e958f09024a4c1fb844b038e135a0f0c5a113b506a640b80f9a1a60e1a05ac0e706da02d40d780f9076e0d040d48a9b0c762b3431e851f14522524354849f10e20bca0d4c0e706da02d407c83b706f20d0401085af035e3ca450e82f713520a540fa938127861904360815501b206a44dd8559250a551443883f70a6e398405341a9804216bc07381af10a20bdc2b5881721a60db405a80f9076e0d0419f92f305ca2524951951321be19e4316869f0dea24ea07cc0210b5e039c0d7836d016a097c1db83412c6e0db47948a1d0c7603e4428963f2c22244c1a096c92cfa0784140856b23721ee440b91290efa1a6c4ca89d90352274a12fc0210b5e039c0d78851141e0bdc2b5881721a61d2c46a40b58ba602d433e86710cee24f404681890316561c17f8f6e816b19840c5818901ce0db42e982e507661ccc2ac80b51ad20acc95a892c816b039c01081af0b5e19840c4836d0ba60b944dd8a1d016a097c4d4890707da5bb217bd6cb05ed198604685d285cb4b940ef94cf03160b9415980b48ba7008407387330b5e263c0d789750ba60fb4b64874a8ba70e3407381af004216bc17b9381052a07d49e1815512cd010e0228043078239822d7d4d501cd14de36c8fcc88e3011c8ab446b9d7a08ac7494387a61e21fa1a2d11d189d0ad61b6827d04fe0954b0c40b580e206243f04021804202d442a80e6850b39740858d8c8433086498f85f10d010a0e11588c4819f05e446d40b5891a0a1407381af0042033c15a95a501b20db47949545269e16bc41c80b505060e1c6288a4e850b0ad42ac80e7035e21c41b680211e52033caa2934f072a121c14282f395362b34abc8e450b820bca142c5af0d3611aa067c0e7035e0084b1f83790682156415a934f06da033c06c95a504f643b4140834503120a1431d8687090e119c628930909fe1b044a388cf14f50d16073836d035e0084b1f8341019e569413d80d906f2156415a8345049624e4a4a91db090e21c48a287fb18a229ca1a2c0e7035e0084b1f834106da033cad282810cf212347f840cf81ce1594010963f068a0d0419f855906da3ca415a934f019e06240c58093014a026c9af891b0fc2007c1fa934d07a6169c92184af09fa583c56684db12f5033e07380212c7e0db479482b52a621ee42389329019d11c62ac9495238a26d2067c0e7056a0084a98883f0ab206bc438836d1e52523c9a7824b05ae184c06785a7089612bc29b8aa108e213f441b848702aa3fe44c6897e8a6f02e407381af00420ad49a785d288e32b344b4960688d722245b143958d0e1a1423f85bf07da0bce1fa861c841f083c27f42e191ea25c215fc61700490ad615a802101ce0db42358477035e0b8415f82f3146601b48d091c92b2a19fc335843b22ae062447042f381ce0ad40d782e108ee11ac1b682f308865464335861522ae56540bc88e085e7039c01082b5057e06bc17985eb0c3a569446442f388e2039c01082b5057e0db47948f49035e0b8423b846b0d12487431d8f850436248215fc36d1e523d240d782e108ee0edc1a0839523720a04335824b03120bca15ac2b50bd6523c01080e706da15641db8341068a19cc33588dd05021714025849f019e12bc225853b149622ac30e42b581ce0db40108f290ab200840738471056a194c15f853708ca062427f892509f514de1b68689039612bc1db81890682551cadf88db2dda55c405342bf856a551423880e7035e00841b682bf090e0edc7c283792a8a190438e42f389fe249419642b58ab20084073836d076e587c19f83410ca60bcc0f1849f095e0ad40c5818901264d7c27d801f08ca11b405b82770d110ad6329824b22521ee415a866f1ad511c607380212ce10afe0108836856b0db443540ff871e202a07cd1150e0e15049ca402181ce00841c8825306da523c07c817b101615a453e81cb03d903e60738021291e15945348a7d03da1ccc33680278c7219ec013807703da00a41c8825306da03e429b83530d2a03fc29185432b1a071c8fd84da81ff0db40148253072219842ac92670a7611c401380ff23720054b3184f881ff03fc07c855900520e44129836d04f60afc198893311ea0ad41058cbe94fb039c0108a6b8cb647022b4c2130ad10afe00a81e1057d07b6129836d03d9295625488bb23cd25a637585410ee924beb42925e850707f4a2340b5967e0a0c5324021816a124c01048c98b7e57da242c347026a143a05ac02101ce02d4242806d0e01121605a848500411c062ac836d035e21c43369594890b0624adf40b5890a)))) (q (q (ReplayFast.packedGroup 6 0x1b866dc96f7081a36b2100c2011b6d1a366e19091045a3eba327d2b514c211fa301c0cb2859076e0ed830c84cf0d043b1400f8366099c31d804b001e2f422eac50f0b4b024424d914281db126c31d847501de03b41fb9377215e193432985a4801f003c11b41238c76252404f812319a5012e3a785d30096126c428458d8c7615041dc83d30d5a0cba1dcc5410d4e0f4a197c5a7093e1eca192c09f2bf900ae01585fb0541078e32b81e285ef196c47842d582fe03540e3950285a703a49cd42b9866e1752158c2b9028e4c62133c1b304ce2f4214ac6e110c10a3e34f9304827f04ac09f80e085170e9412bc9391715070e12892cb27ea2b4a007c267001e17fc5ae835b020a2e2c60295ed130642cca968009026e02e45128ad882474b9412b86a90649003e1608267001e58540918237159a1a7c561854106ae18ec24d85ff0d0a19040e1855121b1070e5d982d517e9048e160800f2c2a099c11b8727288a0d5c1ba863b033a04c449680b90f9e1f4413f82810efa1edc0e6824f2be6048c17e8bae82472ecc5fa82d30a821a7c1e9400f84ce070c0d68a8515861504566863b06ea0dfc091828b051e2b640078bf085170a2c5fa800f15b9048e561854105822b342c6863b02450a2e160809f107e1aec34891e11809070e133823706ae0dd431d8105033a0dfc14586e7051e24e4098892d01721f3c140824f0f8a070c5ae800915b10a3e373837f06ae027c14795ed2a5a42cc05c82c509360a04093824f01b21d04472428f86fe0674098892d01721f3c1dc828085171c9c6024267964e08dc11cc37f293100ae1fc8ca726d2147c0154237835a2a120e8c3f90e4e07420f1c7270936157c8f18edd252611fc2fc828e83a30cbc133864f0b721a9ca5940c58e4e224c17b40bd87f21c9c14a91e10da6078a043c0b9026e2892007c35b120d00261ad855107021b9c1d695ed0f9e1f443e9952d2166432c42e87a7017a0314ae781a526a646bc095806100121914321828905161d1400787570e820bf434687c90562074418e8239046e180c04343b9868e0ee24adc2572a3924f63ed90029277024400f4939acde2b620a2c1450296007a197c4a9065d1e1e3c393de84ab095499e481d804a112440e493381b21a52496d3b707560df452649298382070c3e248578c622044a09885688d3489c23444f586e213d2492c37d12b5248e1b48928924318b41d4491b839e37ea489c55105c524468a791510d1122fe45f928c920f57cc18e928091ef0db47e348dd818e528c94648d7892254623dac6eb0f6a459a2c9c46d0b252356820907b083636e245cc0eb003d0d2e0958142853b055445c42958e4e0fe414a858b0695078e366829d038a078a1a5c6510695048e8f081230539233e32d884a9193082cadc4681a44e2d62319c36f0a824d7438486370c661a9c34080c2918b18fca1141238b9e170409145f3a7be2bf206bc727159a0fe467780d70be606ea457c6ed073e53241298371265a4c74074801701de4f5c45a48ab87362a9a405c2591015223e58392cb168122361a3833905d1221694689c690ff52bc5cc4871a31a2992435c6870d0618ec39b4867a1960212428c0f30cb611fc94885bb054105660ac856e8b6704042d9432f8a824ea4197483986b20d5c4e148378c2e18fa32ac48d1119114632a8450904f124c171480b872e46a238ec0f30e391fee89980848fc31c9c31a474b8ab616e490c472181e6580238ec49b26ad1c562b684870e0303cc2d9c65b26ad0e56079865b09360e52042c36901090b961f68389034a068c06c815508fe292c2d982e48deb122424689c88dc30e2c3738b3c8d03127c34046af8d66136a34dcb6710222bb217dc3ed05f51a5624a95be824709fc09186888ccf09348a287fa82a33fac3338e5a82671acc0a895b6823b047409946818c221a1a17dc85d2196156417d95cf235e14c4457467f837651a233dc0c1138101d625486570ab20fb4ac6941d12ca42b403a4679891a47ca28ec4930a3919ce1c288f68cdf02245784661807a495a31ec6390dc1099e393826685bb0b7449144c78856131a304c38f10cd17fe3938720847708ec5ee42db86fe0b6a2e9c3751221085e00e82168b7748bc55645af820a523a2d0c24116fd16661bf94d08a6f0da45a5421586620852281c37b12f111e611885fe87e3171c2dd43e784624b821e9c3750c761c3203ac44b00e90f1e1be837f149d0e1e1be838106fe294a1a2c37d0702277217bc72707f20bda193c35d11ad0bde1b98295037614843838637038a16e4a3442f390c21e2444742e3871a0b8a03ac3ed0ab2238403a81c7110a13e2172c55912b90b8e1f68559219621740d281a301b20554a0e92050c821c5428142b5a36a071214ac37303761c220f6c0d908fe44743338fea83d71254a0e41e986e203e20f1c3730d5e1c1a0f0c44d05c5039e1f88198804f475c2204021a8c2009200ec0e706da00741c883b701ce00741c8825306da0084013817b101615a405ac1cb03da29aa013c0e7003a159401087330e5e196c8e0802703d9008602b948d08f1007607380b5035e12a41b6855929aa00747948021029e0edc1f3833f06f207ac0f482e90b321aacb0786c121ea0fd42f68871065a1a1c1ed81550312121c57389471309008601080e706da007479494d50ab2) (ReplayFast.packedGroup 6 0x5242468d4b1035e0c142b7c56f0d93205c3be881510ba1b248c68b99153e2c0a45ac81510ba28748c689f28ec3205c3be881510ba445c468471d860a15949b282690a0a0e047a990c1163519fe32d871c896727b462640998496093410483930132092c00f88e7116a082c531834f096619fa38bc39f0e2e1b2c3b0493ba952205a477c40b20d10a161428fe48ec30d3ca2840659b3e39a480e80651c3500163b0800481330264477406580ca40ca496cf0b09d64172485c347125a0d3a161c6b30d560722099d5d702660b0a472c8170efa205442e937d24e22c148c68b3091a326cc8c689be91270e740c78a6303760ba241dc21324a1028e93880a3139d05260a4801e841f083c27d46c991ca2872305c6510c3900e601c890b018a00e449980d703662854a6a8a2710120f0c51f40c5807206cc06b89330d920314a6a801d0712152c4048893139e27441b48085219621740d281a3235e182c14481550d820bf441d48939012218ea2c8a1a818b00743648733018a0032421c61b088500360698809143a00344e6483ba4be2712006c0c7251a386c3bd877d2b9600344f947d5a7224a32364c1b30d920074a6a82e30a921e3c4cf888914891e3ea2c83c313551b260d980c5003a175440b877d251a290a2eac783091a26a21a4c0971275072e0e59392807300e4182893301ae0d2453f85d50a960df43db8bfe8bab04142ea81230ea217fc4ba936512ee002456a45d5adde2c8a1a4c039179d0b8e5479459148d03b65ed9459162500e6076834912660e242a5880905c6175410b849b00721edc043c35b1812262caf680092a5a42cc0438ade8bab0e242a596ef05cb1edc59642e388ea0dcc17185d5042d0b8e108880905c6570417296ef120d0b9624d80c506e60e242a580a1011a0b94865878f0f9e218c965880d165d0b8e10880c50a9625d4b6489cd143a124c96582e30f9d0d2636480ed0a961f5441d8349010a24045ec483b8faa516458747d584222f5a3d9c01d0f6511f61b4847c8d9324cc07683890a96159436486f3178e2024421945913fa06940d18b0f01b2055424d8695007216945df46c988ea2f5c1b980c510122f644fe849b05e61df42ea8b588b4b1cdc2448ff08353023428e40ed81ae24cc4c180ed0b4a259c10b81a905c20d245398a8d09125ab20d4c3710351180e3e887d511a25a022d2c0ed06fa16944b38603107629da301cc47093600e40e5c549151900e601c865723c6224c34286cb0395169600e86c9148503b6545898508ea259c31d860301da09542d2801e8bab18ec07686030baa0a024c2c01d12cd260e06b8a6c90870da4421497f97f214245f54979815a007a4afc84f10b2432c85d81a32b2253a223ec54b27024f0c2b5895f102d0b86254855907da1254050843d07a20b8422580eb08f925d61c4897492cf5bbc521495f8efa065a499c0f91665242e0d9821690ff052c0c64827a3864eba32ac5050d7d14de2a388f0827f0dfc2a58815102e432c3be92492162069409f952c81f303e441380d7149e06cc1b589db0caa2ba410b854b0a6e220232ac9db0b6f152c32a4537902a205c86591a527be0acc59f450386d212349c68cae81f3035c52780f9168d0d2e46187890b6d03e6413834b15d203e45a8835d1216152c2818b4d010a122486596a90ada207c3c281972161140e0a7872313b6152c04290cb0b6e230a07cc72313b60dc461e837f0a961414284853716ae2d349798aa501f2140c3c48b3f034a05ec499434ba8b2209a0cbc0610696065a413c0d710fe293c5b1854b12be06cc4c889db16a214142848b57042e2d34062896716ca209c3bd495f83661ccc2a5836b0ad6205440b90cb0efa276c4b38f29042e4f7c59f487f81ae25e45278b6310fe2d5c2828b51127217dc5b2957d167d21fe5a380c50422152c5a88b650a122d3443f84a10142257c59f817b031a04dc859897d85c61dea4afc10516ca242c1c380e10f9e3a74ab9831b15d2048c55240e18a96432cae590b1034a04c44af815701c121fe2a5801d10fe2ba454f87cf12f7121c171497981ae293cae08b4690ff007443f49758a9654aa4b7c17b0dae0c4c2fe84fe90ff53ec57440e1806e038206bc87f01ae06bc5a34967a6fa2ba24aec59723dd21fe0d7887f01ae2dda4a3c817152521fe60c887e92731c9c3a1492d83ce52fa43fc1ad10fd225e5e78507177d21fe06b81af13fa2f641c5892d003a225c3608bef10fd24b62468549271e2c3a478c5052725225e24689468f67271ca2c89fe878712349c740d7835a035c59983c301ae276a1e1c0d718320f0c5b240d781ae4ffc4f240d7a7fe23c406b88968c4b0df4a9540d7874a00743a886eb0c76189406b830506fa0d6c3d9489786fa0ec485e46258c4a225a483cb1b0a122c62478d3ff14360df447882170a8e1ede1ae87b7075923c650d837d06ba0eb43e8877d076254b2472d37d165d21469be8b2c8fa74df43be88170a8e22023e4cb3126fa287a3dbc7d111a245ea3d9c547075a46043e7850510ba1e9e509918d13dd0cae0b69616845b03641954225844a35d47ba822d1e5908060c082008ec700540088182844b089411382331b0108967db82251b951d163a287630462088c7d947639ee608ac7954745a05e3d441138f9283031d140c088d48e8b104c20f84211b4d)) (q (ReplayFast.packedGroup 6 0x11d401b810f0119050e03080050aca06e401b881721a61df440a80fb062a053c16c813310221f22099c39106d621748659629121a082c0994061862a152c030856d028622544e68889165d068624689d0828712344e7406181f60c542a5881521960184395814302af0acc1cb82070c5205dc1869665003e055412c82a50341050e9ef8b0280c3205c3be831501f60b0401b83bb165a018416c81aa80c3205c3be88152196152c25b8143070a068c0d288f300c1050e4808b0680c301840ab814283572c44ab289c68267242c355888c809f299c547918d150100de0d585b7035600dc2c18907039604cc02782c3161e2c0c4e6837f06b6028447e831b1532196c25a40378356072c099854b0ad6205486580370fc202f455f85f2806f152c2b588170efa2054865813306e600dc58790b1216607040aa813705fa2c0a01bc54b0ad6205c3be8815219604cc2708b0f2d1242c4859952d0382018409580370156059c3b988f30e7507061ad8941165d06ae0e081cb0356001438f96b50fc2013c16d8a8d251a15243bd877d10ba205c3c18489101a29ca0d5c005112a1b22027c3730dd606ac99386a9056650547938177072e05ec2b4804e8d931b24546471f826629b2364c5490fa913de53681b3135112d604692fc838308e40e042fd85660e5c993928f10760c32015c6590e4e00ac38f41c18382072c09980050aca0bf4b518269037204cc2a584a112fa2d6217ec1330a964eca0e0c1cb038204cc5ec41c18a961f8416c82690fa90386391837f01c2070417e43bb872e12d20e5c0050776290c1dd8b1b05820a1c0e583bb0d9213dc3b0813f06fe152c3d0854b120e2cbc40685828ec3273438bc1b3161d13de36483bb03960b0416c8287161e04fc4e682d9161e0dfc1b48659073e152c48380a10942257c37d862d0b061a0c580855b14e213da2f9c5f3161504fe1bf83690dca152c2b596892702205c3be87df027e065a364c3bb165918d61c0952a87770eec00285b3a8b22a2a2a2d5fb25b513de2ad92190c6a196427b43bb912a072ca2c8a1b03662f5c60480c7117e0eec5da44f7a8461a0c30a871685b30dac16c4215ad462f6424a88868397041410a81ca877b0514a0a4215842a04142a284f7120e0b0c052808d077913de0898215800a2a2ca2c8a428397072c2a59393042912d61038d68842b072c2a5856b102e434c3be8815219616cc1c8836b01f613dc3958475165a0da48d2927129d24a7437d8347056e02e409b869f0c5a4c1417584b5042a079c01244f781f60ef49ef872f165e13dc58145b38396152c2b5881f0ea60b0ca7d85b28397001436485490ec222540e54761912a291a364d393148519e62a587d48b07160c59142c38e462c3a0cec72304d104ce1b98fc681f70c5407d410f8d92156448088a70cf103ee08780fb10c5043e4e680fb821e03ec089c54b0785043e2a2814f033a02042db813306d60e4408796912922572434f834705861d8439584a90ab2034c4de8527003e2884291940301b2152c0894761965a2c0c3c3929c8b6f001452145458a8a06742db8bf70a0a1424395876117d116de0ce854501f616dc2c1872b120e1d8623a86c9919202522c1c5051635043e1b58583033903ee2b7819d010200145368a8b14860dac1c894b7021e1a7c06c8189031603ec44695608a8b151443189cc8a8b15142a5856f033a16cc364836b27f60e149e180d905e20e441a395608d930e441b5854b0ad620549c98b0305664ba4ae48b2f0dda06aa2d9d393161d15162b780050a8a29b22c1c2b327f51516521939303961514453456f874a04ca296c69f292112ee2828ace873b27b410e85f108850c562b2800522963f1c0dc42dfa6ca5ad4282957d174d06ae15981770356051216cc72f22010a9eb41861c8357064c405419d800a15948a58133011a4402099c565000a06e207dc39705664a3c0bb91cf04264c9c79394150d220224027c3930edd00160d68005009e06bc2b2810129e1019628380648147214450d404f800a53b402740658a0a2f7a027c005009e028c03280fb192e06140998451265a23fc4464133800a03ec64b818500ca013c051859528720e748959483068e0ce41e0888d12565a143488133097617e418a40fb81ea03ec0a296e681470acc0b98177192e5b9c07a8144809f158c90c4005a92e013c76780d30a4e14b4982953303122f942e681e5078252c408082210b6606bc1ce819d050e0014355858280cb05d443f81aa809f034c0d78ecf296254cc2938189060a14b42a3806505d6013c45a86c90ad901960d794b1060a151c36e8ecf02e254cc08085b30aca1cdc069839d050e028c16182d907820a9c4f6821d0be211fc243876111c6141c03242d9835e52c405182c30d561acc18285471d9e05c408085b30aca1cdc1ce818f01120b7c16c876f062a0fbc4f690b9103626dc3b04315879e3914a3540a3860a22d438e856e80cb238c03283152156139483b4005860a151c2b287370e3a028c7388dc7020e001401741ab88ea06aa051c56b102e1df447280a28ec31d842b6409d813a06322d9c6eb06e616cc159817302ee1eb48e782590426051444948c981a6149a2d9c5b306e654cc89388c9068e224a2d9c8d1090e16ca45ac3050a8e1c742b5848d116923460d794b111a21c74473c14f0d62) (q (ReplayFast.packedGroup 6 0x2640d68a0f163643041bd9497174d026604c80e3035e03ec09990f92c122f5a07dc09906b603ec06b95f321f21df43e88c6d2c122d8a0a1c9db021f4b2c4e640fba962038e0d680e311d6151c54988170efa57cc07d40e381c606b41d2830510422a4a071c1ad000a285454988170efa038c0d7899281c706b450a8a93102e1df400288392be650240cc409981c606bc0a180d701321fa40878bca8133050c04c81af01c606b44ec89cb142627ec1c592cb0a921f3ca95931b10ba121c43c96c8828752c404cc09901c6050c0d7800517961fa45b841438132038c0d680e9835e27ea04cc0e3035a0e941ad83050a8e03a406b8099021e0e0432e80b715ca2bfc636817307321f3c924931b1ca2217409b848f01ee3fdc0c68b150d820cac04a410f963e430c5a9409981d2035c1ad80e3035a27641a289cb14264b2c12880990dce1f3c3e281730732275c3d7822c81d3038c00280e9021e197457980b7292e2bfa087cb1f21820deca4b8ba881d3038c0d680051426278c05b949713dd038e0d680e901c6152408795f30ef61df442e8817152615ac2b68509090e04fc47581af091a27544fc838b10f104fea5888ea821f038c0878133a962035a087c54901f706bc002830513be23c457740e3800a03ec3c0877d0ece205c5498133021e23ac0d780e314022c4c06c80bf2305043e00280fb0efa205c08783610ef606bc5a48a0116262e7412882ab07061f1428c8880826752c400280fb0efa205c54988ea821f06bc5bd40e9835a03a406b81412a6e0e9406b95f30efa205c54983050fa20ebc0a0835b111e038c06c810f18da2bb42468840821f0d1492440e9835a0e9407480050a8e141454988170efa18d407dd5f313d24df457d40e9a9620c1205bd18d218a0eba04cca1313de0a543d340618ec605fc89a80d4806f2f6cabe8b9a801b0ca4a3b4005801a00dc160800501ae16cc030400d801a00dc160800501ae03e44b3899114d901861608061006f0b040028099006e03e405b94592dde2f5a05bc2c1000a00e404c803701f20e242a38b2d0f6e2c3a04cc1b3006e0b04002803901f2026405b8862813320244e640378582001407c800d00721ac4ae6862d006e026407481c3039a5492074c5f717321a049ef40998582001401c800d0bee2c0cabe8939165d00de4c8800d8582001401c84e101ae00dcb5a8c45102e1df4006928d0582001401c854701ae03e40d98625147500de160800501f200e42708037013203a4b77826881d306cc0064099806e0b040028039126e311201bc2c1000a003401c84e10b060b04002803901f20e242a381b32a562c3a006c2c1000a00e42a384e101ae0034b5a80370582018600280d71485003600682c1000a00e427080d701f20e2403082b3013202dcb638c452702205c40f81550efa1d4c9e792cb026e27f41b5892e816f21a4a5c409989c2160c48789cc80c30e2427080612d8e4e040af89f280c313840308098801b0b0400280390a8e138406b800d2d6a290c01bd3931351003601b80bd0582001401c84e101f2003404c871d12ea27f201bc2c1000a00e427080d7006e5ad462288170efa288c9be8a42806f0b0400280390a8e138407c8389006e003404c96c7188a4e0440f815f0ea64b2cb744099833a243a006c73329aa0b04002800d01f10186270890f29aa0b7a01bc38909c2160c487938102be2712002c061000a00dc2d980e8806f03ec05b83a500c200dc00285f70422290c532837b01324ae48fe40fb8ade02de0308005016e041427b40b7816e018400283150e56151c3c780e980c216da05bc895016e00dc1088061000a1e3c2a482e2816f00dc1088061000a291451d899f05b22224523406180c208e40994061826600dc03080b70bee03a407d40b7826600dc05b80fb11ce00da05bc0b702660d6c1bf8061020a152c01b84b7050e0b0404c8b2d027e043c37d862d03562c0c5918155109a55f42838487165e508c58c40b78266018401b80b70472050a05bc3bb016d050e03082c1006e04cc2a58211032e42c40aa81ab096e050c38a41ab813e4eba0cbd0cb010a2cb2099c03700c204cc0cb9459036617dc5eb41978e2e0182099c13300c206cc0cb8b0e821f213c42c90cb2176043a0cbc54b126e1c52099c03700c206cc58781330132055ea2c8bd6813303a404f86eb06e61d0cae68939233e19b433b86370dba0cfc1698098826700dc03081b3013e03a4587814f042206340aa94590a962e6c1c281a32df21e2207dc35b06fe152c160814f096e524434f8b2d0df204cc07d884e82870d6c1bf854b102a205c865877d2162069459688f3032d03ee07d89448267053c3c2885b0a5a54ea05bc475029e0acc1cb817702f624642b49491031a1b3c359811f012e046c1a78025003e0a8c31380b6821f068c07dd0cb0dca0694494819681d30acc103862902ee599400f80e904b233ea030c0050aca4fc4002856503720b641c8836b062a043c395814300c203ec2a58037029e15b424381330ef6213c051923906ce1a7c37d952505d2223431681e7056e0724341823d053d04ce0a790cb0266055c9ef8bb6821f00142b281b906d600dc0a1806101f6152c0a7856d090e06ac1b3810f109e48e437d869f0c5a549417484db03ce0adc8a281c9284106ae18a810f0ef6028a087c36b2202) (ReplayFast.packedGroup 6 0x7060b68015135106860118733002a00140c7811313c9063e0698005134602fc0acc493091a38ca099c16d002a04cc9d6850914e6152cb7f938e826705b400a80050266063c2468158831f26944f0817f86ca065a099c16d031e0054002813302fd065e0a0816a8267031c0a08132831f123c0ac417f8cf2268a0baca932c46205a0b8cf99209237d477e416d8366008a0b5c54b127615aa0abd6290c1d04fe5e383cb177d04ce24483cb0a1204cc40b85670a2e145422e41338fe21fe428d40c38a9615ac3c196c912f62872011c13f0266008c06c80f302d6152c061815726962b8c3c494ca818705c401180d9026603cc0b5816d0a96126c2a081d107f21c9c3928b0f23c6030c3ea85f90bda0d5444b417182d6008c06c813317b21a04135416d8a9600140b8877b219606941c48b4682d704cc0ba4153871a0e245a4413f802a4592099c0150aca06e41ad802301b25a9400a8a43002a008c0798c0f2596293a073c16d0561037e2a5802b891a04fa011c0150aca06e4015802303c6055c587402380560054002937b0046126c0ba8bd9161e0e343738365251a1dec3be90cb10ba24a440b82f304d6573c8d793530ad62d1c06f80dd0bbe0a2432184e90f8a23745b982ad02a500ae01580e70266152c1bf816b2dde078c172416b86fe152c11c81e30f6e2baa099c0e7005600544b38a3728b204ca073c02b020a00541c3849b02fe0d6c0b596ef165e1b9caf6952d0172039c1d687cf1252002454c416b82d62ba20bfc01512ce0e1ca4c8a3682d700541c3949882a70abc0e9402b8056008c1cf8659265a4e6c150825b09363b74949815301420b540934153873e4e6c23f807f038e4a4c76e929b24ca444423185b907aa135a011c02b0aca054c05084a1024e196c1708e631dba4a4c16a801300460b4c425833f0e02186c97e92910e6e1b7437e82b482a700ac2b2849b05ee196c23f8edd252617f4888807f25c6112c50182d50e6e039c1ca41439472516452d40e386b61664274835e805700ac0ba854b02a6038c584928d28b21dec3be8bc92196217440b856d090e12245dd81e31796221cae791af09d22f12071c153005605d4002850502861e1442d816b01c643e45eb416b83c608545e74153805605d42a5856b102e1df40b5802b02a605d600a8a6c82d74a3458441538a9615ac40b877d000a050e946816a821f432c42e80ed9142573a015c02b047202cc04e8b1a8167001457b409d86fe232a015c015013a02cc076810f005628f2087c09d028600ae282802a81db02cc00a80ed147a29ecb778381149247f460b831714561c8452f40ed8166005452195f30efa1f4428492cb149e196cb5a81eb14e502ce00a800514b1027604e80ed016631140a9802ba1f200ac4b3813281db05d4087402b81da00ac2ad8a8082eb57cc3be88171c962a320b8d28d161205aeaf98aee82a728f40a1d45903c629e2099c1e314a103b69b48727151502ce40b80ed0efa02ca087c7990ad6207c3c2928d147902760028a39013a5bbca2c893314b600ae9968339005503b640b881f0efa1d4caf983af11164b2c52f8a2b18762922073c09f024d0276002889d14b902660a9819123a900560d780ed0cae58240d68099000a034c1bb8143034e039c24380150f965bfa00ac3a1108a069c07e80f7038e582400a809d05ce05ac15882bd28721b7c8e983ef1212198a00ac3a1108a04040d380fd01ee071c32b96090ac61bb40c7801505625b841738a9508f605c42988a20802b50e409991d3002a59d2073c005013206b4076814307422114b04810101ae03f407b81c70cae536c08780e711d61b2c0ba85e52bce1a0a0bac00501a6136c8eb8f39076237741678e3081cf151c2b6881707621df4073410f800a02640d680ed0286582408081a701ae124c233887511d6043c283889707622d345f48857163105c632b88450dda005409996e10da61b3454a847b215a009429883d509ba173c02a410f8a8e159c40b877d2a2e043a0a1c65707422114b04856313ae206464b9439030a474c484894a821f151c2b6881f0ea6205c3be8885021e19ec07341338b2a598cad540ed835e03b409981ad01320c142ae8175240e050c24686c10a9215b44d8938a8287026409981ad060a05d4470967d013204cc0d68305031e12a42ae817509f6481c2fc88db02e21b0407689b10f6503b60d78143026606b418294b101da2c4c9ff8aec81db063c04c8133035a0c14254855d02ea13ec90385f911b605c4a58814326fa1e1442d80ed27fe1a6a0b8c4a9140625a20a1c1ad000a07044e84133835a05fc09981a1091a06b437a81af013200140d689c3138e02dc0cb89c4826705fc24681af02fe121c0d68099000a12240b8928d02661df43e889fd13e6525c0a1417181ae2784080865b0ac23b3ca2c84811dba398c0b88a0313cd07064f481af14024a34b77877d13ba1f44a4b819d875e27da0cbc17313ae0ac407b80fd038e1f320bfc17f0a8e06b4002819715ee1fa44e64197800a274409f8afa82ff151c630415f93fe02dc4fa413f8fc615b2099ca1d016e27f207dc507141103a6786908309ce4192071cb7910222bba04cc09901c606bc5e340e381c602640d68a0f01d24ffc57240e9a1862d42071c09901c603a40d78b0881d306b409f81ad0132038c3e980e881c7))))) (q (q (q (ReplayFast.packedGroup 6 0x244c3bd4087802a037c070838900461254050891f01e2021c2ff80bd0186195c1c4854b002a4bcc046864f0d0a1b643168adf12be5952061c0df01c20e242a58023171e2dbc04290cb216206949ef815501b21a545c4408781e200540708023092a037c0508105023a021c062803901864bccae0850509764d944b58008818b0d6c5c88b8f193e57b48e695492a59021e01180a101be03841c4835b002a041417080c50246021c0a781e90695048e2a58b91171e2e240878084823b0d6c0d4804b17222e1c35f8c9f2bda1954a9690b31712113c25c93a105e503c608e80230142037c00a80e10712247c18e809d159e186c41f961f22ae03c208ec0230142037c00a80e10712247c18b831d0a961254013804b0f6e2b7c5da861b01ce092cb0f87f281c303840d98b4681c300544998023004e037c050837f123e0c7418b8aa5167e186c125961f041a027400f80e716a1037e0d981ad149e037c01c8547002a008c0d68a6d06fa02840d4812281bf06b45278a6d06fa04fc06f835b002a008c24a81ad0bfe02f45458a6501c21e741d7831714ee1f44098807521a621f453f40df827e06b45278015004612540d68a6d151a152406f80270142050c025811d2d6a032c08c88f50d29050e546854914da0df4091c7b715150476025863b2d6a09fc967951881c30d8440b87d7103d037e1be8361230103160b59591270102f632b855f04ca192c4ad86830c2a1492051c84f10b2432c85d81a518ea22ca025c63b0a820ee41e986ad0b4e127cad14023802a012c99780a300462d340118015009617fc5f481b3177e0e242a587b68147008c0d68a728047012c00a932f0366012c00a80230072028c0d685470a0e229440a8817219602f406293df03d222ac5da40c594da047454540bd817a0382011c04b018a2d1c0d68a6d0712126c32b848900463142062c04b0246152c1bf80df018a1edc5c740c5818a048e02580df024604fe0d68a588247005402581230a0e142409f81ad1516299453b95eb0fca0ebc34f87d10efa1d5409b9504827f06b453f8ab514ed048e0258123035a2a2c5328603075d04f618b8aba824706b41e38a8b21f229dc55a8a7f0a8e22940b28326823b0df462340e18c760fe43938acd024606ec09e82190ca2047206fc5ff002901962a48156809706cc03280df00962fac0d682870a9229cc5df8be906b604fc5d080e1010904fe00a81ad14e615243fd404b802a037c31d804a81bf06cc0328beb00ca037c2a48b43177e1edc5f440df80ca2fac03281ad002a041424d8a73169a25545df800906b62b1caf681230b1a42cc5c0814117bd019600a8565035a126c03282530cb60bdc0799373036621ac23f8edd067e0cd41cb859f22220fdc4f69529024e03bc11e80b902de4b5c3a781350c5a04dc0a38cc7032a2a2c3bd854b241225fca2d40658366019424d85650b49031624480de80cb005424d81ad0c760314032813f02a62a3209fc153028501965bb80392b9a122403288df027e40fa0a1c9330716152453681432a5503160d680c5151a2f640a9c489187d03160d6854902a603140ac881711d905663738361002a18ec1ba849b0efa22cc3aa80b9050209fc12791450e820b14244916c82a70d8453684891045050e283803914b1008e06c802308fe56ec0a8413d86ea18ec39387070d121a142e0860a81f3126c32d80f322420e5c380861b10d5037e1ab8c9e81930e5c9b64075892601d2062c37f02a5030e27080c480730b0401c40a3858203e2013c0c904a9008e14381ec802b009c0118015014605b406f80c30a96140c4e640c3a9aa030a06fc005148a273c06f8af88147009c01180a302da04f424387330c661bd209ec02702da008c051854108c20054061854b0ada205c3be8005139a545c57b40c3800a28e452387e9133d009e013854b0786030c0b688628187008c05180c30e66124c31940c3804e152c051802302da030c1e18679251a03ec3bd8a1529aa240450640c3a8b2009c2a5887702da04f40618a1a827b009c2a5887702da286c013854b10ee05b401180a3000a0dbc3998541268a034c4f289bb0762246a061c023004e028c002836f0e6615041db870926ba0de435381c50c2604f42fe83f10cce1a1c0c5848727d6135c1e780d918a102ce4b18f38804f008ca6a816d004e02cc00a8a8d0fd226a2059c015000a050a013c0a30166008c002836f0e661504384935d0d4e071430880c3217e02942fe80270499030e0b680230146005406380d301661ccc0c7854106de00149a28dfb039e26743f48a34816705b400a80b329aa008a059c9a914e62a3424788c68147028c00a80b3147a05b44e5854b000a00ac57940b38146030c0b6854b016627341d8819b026712349c641138a0a0d840cb40c3802a290c051c005014604cc00a802302da044c061413382da028c50740c3934e295c3f494d514f5028e0ac80c3026605fc0d080a326aa4cc2051c16d0266030c0ac8023002a2a2c051877b29aa0bec60441a18046005400281a103824df43bd94d505f62e420e0c8f9296d06860028b8e82ff030c002816d132d0566061816d02b200144cb41598a6e1caa061c1590a960f0c0ac816d02660684011801502fe141450a92f10ef61df440b94d5018505fe0bf81a082b305b409981c1004602fc069873302b1) (ReplayFast.packedGroup 6 0x83c3299586821f1ae434e40fd8c725922056c0ad022e586207dc6870d0a112441b40f98036112c60540f78da21992078c1c9069e0a8a076c6ef0de20092071c7370071037e03983fa8147028c0da8005001e516460140dda8b25bbc5b140a3800a03b400280e3014603740da8b27180a001411b800518822ebc24d80050736300c422865704ca1b3436986830b4e171431e963d0116037a071c00501c503b60da8bfa81c706d45c540a3800a1c3c06e81b50e6e03846018237000a2fec2a6838110ca4d4c320849b0d0a18b41d493f70116027c05140e1800a2e2a06fc7d11d39037600281b5001d035e2ad839f24320a7c12d85b8818b08040c080c511aa105c82440c5884637a2061cd851f7e043470140b79f823f0c7dd8419000a3f047e18fbb1d321f6425f91188117001412b4085800a285a032c00517cd013e4a78a8a8073001449e402b800a2f42014c0050221008e0028111142d00761fe808a802b50ec002c0d7002a0014aa880150046001406b802922c90056011801d01ae00540628547005623dc01c81af009e57e428189a2809f00745c740398056035c00a88f7009d00ae03280390ef200740154065803a279201cc0d7002a007401c89e916f61c8caa88a5c80572ddca8489e4803b008c015801d009e031400a87e90a8e035c50d8085021e55444d4404f807228740618c08805700ac00a88f701ad00ae0118065009e00ac06280b70fd227ca032c023003a031400a8375009e035c032854107a60ee406e86ad039101963f48f4c809f008c0278039176e2f6450e837b2bc9013e08980d70072525c546401d8046038403280d700720054062801d04a6311440a885d01c603b41c880df2c52013a076c0c5188a205442e80e3231a205c3be80ed0e8e2264a8b89ea81db031462280e3102e1df4a8b815e81c70314622881510ba432c00a801d0072038c06f8bb927be013a071c0c5188a205c3be881f0ea60d846578039033a280206fc0d7042e0db43828c4480cb037c06b839701c20054062825306da06bc1b08c45102e1df487b80e300ca1fa44d540e3807232bc50f40e181ae00540628c45102e1df445980b90ba5013e0d7804e81bf035c2b2949a81bb18ec1e982532c66578206bc0e101ba035c3f480df00722d92070c02301be276a062c0230189037e07180e101ba035c3f480de81c3037c07080ed071615243db40ed81c203b406f838b0046005410b854901ba021442e8711231a1b044f5839913ae05cc07380fd01ee0c4417381c7066e0d1c0c69619008a09ea076c0dd01ae037c1c585490f6e03b2070c023002a085c06f80dd01ae03844fe80b70a92286c4f9863b07720dd42a089d701ce1c3417386ad0b4e03c4725856d01f6121c30883ef0ed503c61ab838b22f10386011801501c2085a076c023002a085c0ba89fa8187008c06140df81ba035c0118015042e151c06f80ed0046048a076c48d0b0d038e0d780dc81bf00e40118015042e151c06e80d701be06bc01c80232a7e04cc45940df835e280206ec02301ba037c4d0803901e2294a06fc0df01c6030e00a80c3042d038e06e89a881bf037400a80df042e26a401c8a8b0baa4ffc1ba881514da21743998f2910e1037e10b80dd007226b4547863b0a8e00e424693ff018215b4537881715421ccc45b877d14f61a7c0cd8505098a29741e5851d14e9037606f8015042e0374076893301f20e345b180e30f5103e62a580390a062d9a076c80901bb276c07c80df0246286c00a8217096e0da437383890a96021449483690dce0e242a580852196217408795cf04d61c4c3888c45025e11f40ae80dd0c8a190c36188170c5e04742c440e386c61b9c2a58815102e2174087892921a61c4c388812f0df21b14361861f0d421fd206fc0f901be038c550801481c7276c3918b4681bf005407c8aa101be1c8c07640df842e2a843a881130a9627944fe8357193e1afc24380e30b1a037a089c1230e4600e45ec40f9802a085c07c88091266044c5a840f9802a085c09880f9126504c600a821702460e24abe854b13e63d34070938103ea27940aa86c124be54ac4fe41238072287208ec77d06c21d543ef813881f3044c4ec40f18fd224ca076c0ed13f9037e18e89ba8057037c1828547005627f2070ca0f0b461df44a3403981c2582401c40e1804653548b240df803a005201cc03901be53540118015003a0c142a380e10a06005412980df29aa00741828547010a432c99680d92832518c4d4403981c2037ca6a8023002a007418285470a06037ca6a8015003a0c142a3803913b503b64048a6c81c3535401180df002a007418280c313f9037e00a802301be038450d93ff28c62d8a070c0df0046286c3918a8a81bf53545eb40c5842e0052061c5470a0502f632d80d925e9021e1b082c1039a1dfc9ec8086811b046c047408785a21d5203ac3370b39012e32d82f701e61c6201cc37d0f6d008e0d9801500724cbc00a80390046159407c403983660054011849501be152c050808700962ddc01c81a917ae01d45ec80bd011a2e6203ac01503d221843c4881701da3112025c087002a008c24a80df0a96012c2ff80bd17ae2e6487c8bc700ea2f3c046c86727bd012e04380150046125406f854b0aca2f6404682e100962f3c39b8bd7010a043c7fc408d86c22f1c0cb95f304d2)) (q (ReplayFast.packedGroup 6 0x109c1a880b1018635ac08283fd044216ec8eb802907be0a5c14d96df029e191c26c4297858212dc88e82f107620c843e187c1100a20b40e6860d1c690a1614b8307223902c602980b1020a46e2058c2d9050a04140448053245e174418f92cf031a1d2405884d085b3014c2e8831f228a109c2dd828505b2328c9d7869685b311cc341428586a2014c2e8831f228a109c14283fd044216ec16d82d91b1d0b6e1a885d1063e4514213828507fa088416d8e5b00b2061474d926d0eb644dc41a81cc85b70d4402985d1063e4514213828507fa08842dd810b1cbe0b668ab84b707c6073216bc4cd24cd042673381091ada3752062c0c5088a019216ac45922d90b460078022857f0afc29f802284c70014042417582ea050a084c10b0212357a12ac44304aa019210dc1c91c2a115470b4213887e086c03241fd8796019603281fd141101960328bbf042659445394065836e0192109c1b100c907f60da8064831f1484294416b8aa61b1a0b4c0c12811059622d84591d5505761ed8cd707b1054e6fa822b106103fe22880f081eb0dbc79440b5836602d416a81af05a2021407a839104c503d60d980b5035e054c1688085044203d40ce81c30272036c0fe94ba816b05a4397812302ba094c0d781b3071e02141b6819d2192084c2d780ff0169057616c812282a706bc16a82d702a60b440d9808502d205740b28287031d05960b581650722094c46942d782460b5c16cc169036602140d782d1031f1ccc0ce81392cba1e243be95652a2e063a16bc25305b233ec314820705ae0cc216cc169036602141d981af05a2098e09181c301c206741b082632a2d0b56397816885a306cc011416985a20b540d7836d1e5253540e2812302d2067216ac85502710b460d9808485031cc4439425b8502066c4a1837f1196086412d828112860dfc0cd8bf72aca1df43e896568337066c140c1b70431066e10c819b04b706c4027419b971e250c1ae821906fe0eb43e8877d036a066406089e4821f05ec36782bb240e043a04ec09d033506561b0835b0329071616281e7038a44fc12d8733018256b212dc2c503ce071489f836f0e660edc1a083bf020a18ec14087b9239204e473280db0339071616281e7038a58240d7810501960b420e2c2c5020a079c0d78289060a58240e2813104b6530c3bd42d1841a54ba162c1e704cb003c042425b8052545c0ca4257851206e212ac25504b6095c1328dae856f0adc56f42c38b1e0f1215fc53f001d0ade56786a31565057e1b1836715ed055e0ab945902bd065e0c79459032d0ad62f7937485634544b5e42a5854a227a157c5e324f10ab61b8837512b90a96516805111450a8629e8774853f184c15f429d8af2561a09fc11d027e0e2c098411d87020df408e42958de60864a62428b86b21da2144c1b1035e00aca588139035a4ffc042427b810a09a6065950c84cf1cf458e83d884cb096c2048dc084b7095412b841f080e36c212bc423084223ba12ac6e12dee1094207905e845b1af480d41e989ca139c78e41cf88b211546ff8def044638520e4d00d2046115c70c41c1a58e576c1ec41a5836a0012006c3ad05661f3c00687d082eb05b40e780e081eb070c18c80e081c71d741c9834d0676015c3169400802f032c00b87210459005e06581ad033a0acc0bb80e3115e005c27a812281c752640b640cb8196008c10540cb8056008c042822d0372032c9ff813881970e5c10381732a3e580c13382bb01ea4d1c45e81c8813b51640ba40978b8617243444027805603740b64005835a025c997809d000a0d6ca32800f03ce025c01380cb013a0d6c0d6932f000a4a749fb869f0c5a334c0fa83ab03d21f42065c09d06b606b404b932f000a009c1b882b301960eb4a0a830f0fa1032e1cd88450da61b342d3409d836600aa04bc1b30056003c0f3835b035a085401381e929e5009e0d9802b001e032c0d68133013a06b400780cb02660dfc0c780270366028c04b849b09520954067815502f605bc07781c1024e0ebc06c949c813b003c04e40cb804e06cc0518097035a003c1ae80cb043254ec42d8753034a552c07141a58402082c1d540cb8366028c1ae849b035a009c12a815502f623d4100820b01960eac09387cf01b2432c0cf819c813b069404e818e84ab12a44934015802a1b7480242518d061a2432b8736847b117c29d40978692025c47a84b1012e02440c5811f26be121411c8337064a0a0211cc3372b1108de21b804707b900160029488845b0014145400f800a003a10cc0050fb5085e0028590842b00145444211800a4d02106c0052c25082e002961484030014a2541f5800a52b20f6c0050fb907ae0028b5e83cf001460141e3800a142a0e9c0050a1907460028510839b001428941cb800a2db20e2c005172d070e0028bae838300145d841bb800a2e920d4c00517e106960028bf2834300145fd419d800a2a120cdc00517a5065e0028af4832b00145ba418f800a2e320c0c005165105fe0028a4082eb0014586416d800a2c9a0b5c005156105960028aa282bf001454b415d800a28ba0acc0051571055e0028ada82a7001456e4143800a2b6209fc005168904e60028b5c826700145434131800a2f52097c005180d048e0028c04823b00145b04117800a2caa089c38d0aa221b44308789235e068c360829c8223) (q (ReplayFast.packedGroup 6 0x3cd402f80811e76023479b808f019b0d1402f82af0101023e04080cd1e6a023421d8f370bd23c7c11f8189063256fc047408d810210c479e8f3b031607b4741405f89c2023406684e1011e3ce4040805f1e6e10ac79a84572ce637aa02fc05f1e7503360408f3b087210bc21a8f3d1e6e3cd40f68e83019a3cec04084391e7a10d479a842f1e6e176c0f68e83030e3b340e88069066d033679d84e7030e3b32040cf3b01023cdc12e8f3d034a120c79a4081819a3cf404083111e71033603980cd07f613840408f3908ca3d0479d82991e6a011c9f58f3f093601ec05384b70442074c89c8606819b020479c8f3b0bde17f479e8f1f0532062479a8ecd27d63cfc2d581351e65020679d80b101323cd461c8f3c80bf139c0c48ecc80633cec1368f3b065600c41108327068d00c679d80311d9a139c1a3403186a2061402f8f3b1d0600c400e875b226e03340408f4309820732066c05f1d0600c400e875723220a8c79d40818656020448a83251e6a03343ab90db063a16542708346863b0bc4185831c86b31a440e881cd09c212dc50387290d690d461928f35086612441a842a39d9a139c1514355831e1cfa1a8c0811e7a3ccc126823502850d3641791f51eae0d2e0c28e82868f017c1988f3a868b1fac89b81d0867f176c19dc1d1066f391c15d433183a21ffc8c882a285a31a44168911a86573cec10b8f44865312f4911910503990c9e2738ecd225626ba192c3e101020f24220831108790b4616886ba863b488478f43198bc217a47a08ded1e3d0c562328f40862319f47a3430f82ca019479e88531e6908b632f822d202613ac815422d89ce08b2186c4551ac10c1e0db8084860327343188a1a83370b2c0cd42fd8162367217dd459022d0bde0fa802a85e71a7c45182b685db064c0c8809485d3011c0ae42e7808e0b8c1ec42e585ca0b9c82281a521010b9e1038183209d0b96837903b0162418a171c53d09850b8682a80b121250b7e05996ab040e1b8a16ecfd51fc206947f942db9fa609747e742d992e6255c04c80b11fa90b5e1fe860483c70ff40f141d187fa074215ec3fd079907361fe81cc85770ff41f442af87fa464a151c3fd07c9019620d806485371074032429988320192041c08300c90a5e24580648527105c0324277882a019213ac42100c909ce208806484db103c032425d881a019211bc40b00c9087e2048064840f101c03241f9880a01920f4c40300c90696200806483070ffc0324165884a01920a9c42300c9026620f806480c3026403041358bba054a06bc65901ad0496249894c81ef10940e640a3874a028a046c1250119012e24d804a80c7018c15740ef8b8608da06ec55b01ed0346076859a81873ae40b28ddc8163104c032409d834a027204cc1e91e2213ac84a40619e0a41a42749074806f014c2e8807f228a0c7c21380c3006e4474030812722ae026407380ee813302640448053245e451421380c30ba20c7c0308127006e44748eb80b10c12097406a40b1806e44748eb85d100a6455c03085f7036a009a04cc053245e451421380c30ba217f418f8061024e00dc88e802500a617448ab809923ae209c70240998ba2014c8ab84ab011209b4337827311f62ef462c88c280c300dc88e80c30162014c9179145084e17f403f85bb0ba202142aa806122ae1a0c24085310c46009415d844b003e02648e1830905da09bc0fc409985761744029915711f6381462c81f909be0c1c1374061816202142aa85d100a60f7c044922f0bfa455c3268025095649da01bc0c301620224029922f228a109c1a885d1063e081c04c9157006e1884030808507be15542c940618ba2014c8ab81ad024e328c13b81ab029e18fc48b8060806f17440299145084e030c04c8351063e00dc0938ca304ee0fb4213831f024e06b48ab820700c24eba01bc053228a109c05880990b7602142aa803704ee034201bc0c32ad202c404285550ba2014c1ef8089245e451421380c30132455c1a882070bfa0c7c03f85bb003e12b429d8623004a589415e8a1501ba0cd41bc9495043e0e7c38581f9038e04d426c81550f6a26a49ee87890f1643dc3dd89f5143e00dc18089e681bb448415191d706721c2a04cc0890ba2014c2dd914501ba0c7c13a81f905260f7c2aa8183031a0a5c2368098852f48bc18f818d0aaa11b426841838112174402985bb245e45141a8820701ba09d40fc829307be06c403f8182852702c4131427581121744029922f063e0d448a280b10b76030c10380dd05320a4c21392e505ba063413a81ad024e0fb40304275a45e01fc04283df0362060e1f6847308da592c0c14147810a279c08989e881bb109c34140c3a59e0224029922f028e0b5c2e8831f031a02242e88053245e17f48a281470162109c03f81a7018602149339161095612a4256802508ee060ca308647036e2ef413a8803139a03744fe40c380a601fc06180f32239051e058853d010a03cc02980b10a7a021403f911d0187039c45c40b18112014c9179145084e174418f8105016235ac8ab80c3028e0a5c9309266828f030c03f80530ba2455c044922f0bfa0c7c8a28427020a02c46b58147223a039c28784ab099a009423b818d28c209d45de4147a45e0a6c3238297031a051c1984297834e499c29e80b50371030e2e8805322ae0224917831f228a) (ReplayFast.packedGroup 6 0x53540154217838a0e6c10b87fd29b5085e0e283a501e106a60d4954b038906a60d48023000a51640b641a9a9aa03c4070802b03521e740e141f9a9aa06b40f5c02301e20714024c6f30196086401589f10091073689c82d68397423405890588393034c4b041bba012407c0328d9a834f01ac9f741a3834640fc6d1826d2069068e0d1806503f241720d1cdad034a36da07bc0f71fbd061e05882931b8506060a9814322a242420bbcd3102a635020b9c5790189058e4088b0e82c3370c11b906a82b3154c4f68be30e7d05160a2904b02ca414a0a2c29b00ca42420a1c29304ea412a09ad5c305d65b0430e413383920b5410d411d823a4544080411d8a7a095a080c10120a242141498dc68203040482382751b55040605880651b7d03ae07581b501d614f40bd857504ce040400ec01d1fa63f941498d8c820303ac2bb82bf0a7a05ec290851f09fa099c159818b2d0a0cd46b48ce105d6261c7508fdb1ff207b47fe40eb8046040423a852309360fdc08e92e301d60d240a293d4823b0afc58081b30e6e05ec28f811d240e150a08ec49b057e1b3c24f80970a86053c357410182f622c2006c0f10202047409982fb042a0d6ca2c800d02fd00660999459026603c408e8101022e24fc078811702fe156401182b3219621741359353235e036432086c109363b74240844b10f60064974833504e104ce078811d042a04040c08133025e0d6c2a296ef03d504060808134823b06b40114101835a03c44eb8101023a543c042413581e20854a87826281e304d4015800f2a96028c1cd88450da61b34002865701e2009a079c617279103c615980f302ee4dcc16980f106720ef209ac27b005504a60d6808480fb09542bc807d025209b41399096825336d483b816520e1049e234937c81ef36340fc8fd281eb09b40d28d8681d30b7416d81e905323f7a072c61f0f8d03368b396e2811f03a449684e909ca3c02036c06d04a902367168d6502ca38ba03fce2504ba38ba03ecdc71b9a09746da405d9c3a38bc14c8e2c80b71ccc07a40598aaa016493e8dd680b337448d14049839643e40dd40358f4a201a00ec01d04ea02c46c3401d9b1601947e840199ad6049c042400780be35bc0038ecd1e660064126801d05e20bd478f89ed01ed007602f8d6f1e66006479e82351e7605940038ecd00b600d400e80191e7a3ccc02f8d6f1e76059411a80cc806b017c6b78f3300323cf411a8f3b02ca001c766805b000600d479a803109ce3cdc2138f39167220a4416882f0ee21f048fa816106460c849e3835702165452018d25503a10066799805f1ade001c766805b1e7600647a28163042e0be479b803103a210a421687ff100e3cd479c90db0ee21d7c01a85e715ae059c9fe8f1f1d0604a4086810b00fe37ac724804912f100c679d805f1ade001c76680191e8a085c79b8f3305f209d40328f391e6a4b142338deb1c92041c0188f1f04860c4c1148159094626ca018d5292222481c8a8401980be35bc79d8019044200c402f8d6f1e6600641148f1f044217b479d800700b210a421689ed256a3cd479c830906523d0c2e0869101e2115c6f58c770319006602f8d6f01ee001c766801900ba017c6b7805b1e7610a42168f35006a0ca400e8f430eb6170489b83590285017679d805f1ade00c613680651e6e48b479a401980be35bc79d80191d060c3c02f8d6f0c3200c421680f68063017c6b780071d9a016c79d80311e6e10a479a8035065200747a1875b226e07341ac84b705a1016679d805f1ade001c766805b1e6e139c198401980be55dc003c05f1ade03dc79d805f1ade04d479a8065011a3cf42168f39000e115c6f5400782e6088479d805f1ade04d479a8065011a3cf42168f3900fa00d40c3808f039a20043ff91130eda20cc91182bd1e8615fc2be85b51e7e001c082810b1c92069c8e48477050e19247a040078bde01f402f8d6f006a3cec03280e5191a4ff4003805900ba392478f8285003251249e08e8302320c0c148925b010a0d4c16081b70e0609e41bb408f811e3cea0c3cf3b00be35bc09a8f35030e01920b9cf3b00be35bc09a8f3500ca05cc0c3c75b226e023c0e641739e76017c6b781351e6a019403e808d1e7a10b479c84571bd64f1c082810b1c92069c23b801923923d047418287097e073440087ff222620cc923857f0afa192209ac08d1e7a017c6b78f3b0b8604d40b9827504da3ce479b924308ce01f46f58e4922ba138401791510eb612dc89b81d2826b023479e805f1ade04d402f8d6f1e7609d40418f39092e126c0424173811a3cf402f8d6f026b10a407bc0311e6d023602f8d6f1e760594300808d1e6a110406280f7026a1ef441791f500be35bc65a805908ce392209ac05f152103de300805f018a35bc79d81650882175c18a40cda3ea20bc59c408d80be35bc79d8165011a173479982351672017c6b782351e7605940188f37084e3ce4416882f226e47d407b93c7096e04348ab804d1bd5023602f8d6f1e7605943008155191e3d0c2d6808d1e6e109c03e8f33049a08d40668f1f073a4ad4185817b02e63d1451885d90d162b5446c929b0a9e555c2718ae110560e343e381a3088e2e7a066c05f1ade3cec0b285dd069a555a046c05f006235ba02fc081011a10ac79b84371e7a176c02f80cd1e75023e25f834a811b)))) (q (q (ReplayFast.packedGroup 6 0x474c50285c70d05016e0d588f5051e578a02ac39f0cb24f143658029010a012c254802b04020b4c0068019074a06740fa820b013e053c0d580f302aa23d407f81e5260a036408c8055099e067c4918788804f00a41d28265004d00661d2802904ca04bc07881c4801b00641d2802904ca1c3c00a8085001a028a00cc3a50e1e005401480190109005601482650e6e005417b8fcc802b00a402d8085000a0054360816d1022213c42e8097235e048a04bc02b033900560148085000a099439b80150ab2025c01480850936099432d80fb267d025e0928029010a027c24d800504ca02f4128868717c218fc04b85cb04260fdc12340bd8052021404f8559017a12a494b810104be4adc0298242817b45440148085013e040200ac02904ca1cdc00a40b5a17200449524083a0f209b484e405b80520b12015c129005300ac0d7805b016a00a405e80cb010603440ba800681a304140f991df25ce3ddc0f89291093902f60d4802a80b700aca6a812301a200ac05e805b071e02d401496050272079c0af828d02d90346068819c817b03440e286e50056535405a802906d20674070816d0246070c108937d0aa20aac3bd90bb024e0ccc8658139049e02f413540d1835e00aa065c0b528b205fa02dc05b005502d605a802b8056041413440b7842a032c10640a19f7e0b2c7f6408b89621cfa040d28d139901d65598adf21f22b3a036c6150cee19c40f080d08033003c050817b031a04dc0da88e10031003e0078497004701b4008817b001e022c03a809b0316011404080230e6202dc15982eb032a0cd41b881db241a4a4205bc07500da008c0228047031600b404586b909c20bc405b813f0322017c1f38ff2804702040368075008e003c02080450316026c04586770e6204d4011408180da01d4023800f0082062c04d808b01020a242ac817b0af605ac29f80eb0dae065c30e85bf0d7204740e5804f20b6116c71e40918d7204c442f82b680eb01b400781b7010215640bd80750af62cdc073407580da05ec048807481d303a40858e6b02ca4222085c275021639ba074cdc51b9602646de4091811619c4158801c80eb2cdc062406d801e05ec048818f00ea0fdcac395470ce201b203ac11f02f6066c00780910962007c0c784af0116085c0b9818b0342065486f807509de03a20b9c2b3001e063c045817b04aa05cc27780750381066e007811f12de0acc048818f011602040bd80a7031a1cf40628671054e0a742778074823f003c048818f0e620244258801f001e063c257853101160204144811f0ce25574971884b042e560400e419180be3fec74f84791f91047e045808107b22664045808105121ae40278297035902460bd88db023e02440c98191003d047e0078559011606dc040857b07b203ac073818b023e066a0d6d089208a0a64840419b8ab215ec1ec853f032f266414b8ebb210a411c0f6908a826342a48508099211d047e0078081036e15642bd808b07b2039c0c5817d02f6236c05380eb0a7e148c27e86cf05120a7c467864d195604747f880b11fb5047671c80c11331039e08e80c48123003c2ac817b09fa1cfc46d808b0aee00fc27983d90896007c0be818b0039022e007817b01ce12a446d803f0116007c0c9844b0541022e007853d02f612a40a68a21031902060da800e807304fc098402380be008c01c8fd308b6382a01cc0390162116c70440398d723f640cd8fba80473fd47eb80b11fd1003e0bd8039001e008c12b8091013e02040c5811f023605f41a48527269a0d040ed408184ae027c159808a804706cc00780230ab2043c01c818b010a02d40cb80d30182380c6ec82c9059a0204b3b8e10801f016c0078256807300e40bd84a911b6156498481ad051206340e38193089606e401f84d1093604020dcc44b032606340dc80b51e520ce419e84d101a60074233934c807306b4144817b031a04dc00c81b90046016c01c4019801e06cc10d80190055086e14a81e6835b086c2ac817b045212a455a88db035a00fc0c681c701c6007422584d0835b003c0d6422984ce007210dc0cb010606720f5c275040e02c46d04049856e1cc402481ea84331304885404f9332096c02742178ce219dc0f0829e83f34054077900683d71cdc00781b882ef05dc0f58d3502ca307a0f5c2750132309a0bbc177184506b60d98736834306d40c5932705d60cd46708d68832b0acc0ca817b27aa3c9c0da857919c20c4c1409684832b03ac2a9817b029e12a426c930927aa21246f0411583fa26e206dc27f1399020e24d81a1092e06540d486f30dca021405a80290926121c1b480c10f5649c406c80db0ef61e040cb81390ece196c97a8115049e020c0d682110f8a0aac0e141ad816a4de40ab41a9838a016c0f34195892e06520d0c49729aa065624d9282811703c404587371f9904fe09f80b105323f9a09fcfd101323f52098cfd31fe603a413b84671fc9032e06581af01e1032e0d781ad0196021409f950d026104fe01581ad01961efc0424049825204140d7813f038a008c024413f805606840118085032a526c065813f10490686a6a81eb0097085ca6a80050096157c90c86f3004d012e0d082170de60014a6a849b035203c42ca943903f2231402541f9842e1bcc00294d5004d068610c94d5035207e4078819d03ea070c33981a08433) (q (ReplayFast.packedGroup 6 0x8c09080d305fe2662011c127008a266401c802305fe034c04940918316011405280bd01ba0244755903f141e05044f28023027d024e058809920a611647104091813e022405281fd00f600e404880d3139602cc063921700b9024604f80a5001e27bc01c809304fe0244b0c40938482077c4f18093062e0c1c4fd4093a0420a6480f4091815e00e40b6827d13c60db41ba89fb0fca2842044c0a500f6088414b808904823ce47e881fd012209843ac8797226e3f9427081d28123029404f829703910226052807b052e02247e880a5052e0a647f24089814a01ec14b813f20f5017e0d2905e804b022c12e82992069008e011802107ae009400685ef00461874007803900be252499482532239017e00685ef0046187423a800f004a037402f81e50b620fdc071801f089602440c6939d012602242794093823e0d0c10b409187ee038c07584f10a76022603e810080bf090c88e820901a646c40ea4025801a17bc011861d024e11d401080eb0b42026c049809f01c6007c225818b03120bac4c386b5126a1a4a011c0230316570a011c5c30039003602f95c300be008401c80eb024e003406a8097025e148c27c89870b722234a8d400d824e017c011802101d6009404885ed041e0624044800c812303ac27c924f025e19c4ac54025824e00e40758611041e03b40c4843d011213e49278535025e12bc0668671004a22343154089930e515a02fc02301d606140ab84ff0bda014e06a820e80470084011817b065a055c27f85210a6214d4029818b0296502a029c96f08ea03ac9ea806d0129008601c80ff024e0354010867100a6017c07880890d56024407b815d0bda05ecb0740918b8612a407080eb0bde2072044c05f01e2008409380530b8603fc06a80e1016e12a407580dd007222ec46086b701ee1ec443d810f01c62df495b9267009a35ac13f89a9139a051c7e294590221017e010812700a606140a692b702b9014e075804501ea06140a78a05240d0086010804503160312010c0910b9a00840c48158804302442e684d30952017c07080eb031a05e40b7802101124554029819302aa14ec1f9844d004a1aac01b81f6804312a402f809109a6173401c80a10d560f041fa849f00410286254809109a60634075817b00be09345f1931701fe035409380e1016e037446089bb019e0f44026817724ce042495c8ab3022204f405040cf89a6038409384a914aa0552050c11315810246078818501e203d425480eb019e25c40e3803f01f2049202fc32d0312095201cc119031605fc0228189024e037431680390cee047c0ab89870b4210c417580a10122017a088cbb5062e2f5a050cb8f19962792048d66901423eec0588fc0807304640c5817f008a009c01c4045895204da01cc00f022218b402b81190312062c09380b7017a00e408f8be10d0e196c7978657074619d4b0786db0c7e1a64137955505d6024201cc1190312049c07580392452171c48e86b4807318b402b807d022204640c480eb001e03541078073007e19b40bf818b024e064401c84f30db6112c4078959003e52f404d80452abe0b640984039807223a2088c11903120444b2f4191835a0b8404c8277209d063eb7682d905d601d2088c17f270e003c08c818901d617e4368811082ff04640c480470b92455c0acc31f02b9046606e811902fe003c945818f04aa05dc8a780e1095200fc01b8159228a4c5c933913a831f19dc07f891082ff046407596250cee19ac2148a95012d00de1258037049905d60dd817505260bf20bacd9904ea402a08cc0c50cee0464080410d9c223fb40868d9482db034c05790c680ab05b40ba820700a905d680481a5202105ce0b9820701623f3a0b9cfdd034a3f420b6d013203e060c805408b811640fc81b821f2091022e045905d03d241ea045c18304ee41a2002c08b000905660ac800482d7390c002415f85d200120aec9530009055e1aa800482ab0b8c002413985ce001209bcde10009016602c8004826b220c002413185e60012097c18f000904a60ae8004824f0a040024125854a0012091c2a10009047e0b58004823b1e4400241138226001208cc8d70009045e334800482171e3400241059432001207fc1d9000903ee555800481ef240c00240f5945a0012079c729000903c6451800481d7154c00240e78aaa0012070c53d000903760da800481af1cc400240d58e5a0012068c5570009032e39a8004817b06dc00240b783620012051c4990009027624b8004812f15ec00240858af2001203ec577000901de2b9800480b714fc00240558162401a025c275212100ae6c88fe904ea3fd2014d1392aad009e00283ed0ae100662488004802f24c4002401580fa0012006c0f7002a03d47e74007800e00344b6401581ee03d40328d88801b088c1178d78800b00a4042800504ca06cc04e400580520214002802b044200a40428027074a0034078867e801b009c0068019074a005405b8117002e0a2a015c00d02460e940788029010a009c32c839f05a6126c025826500aa055c051809f00b600ac01480850ec606aa02dc0d527b501560158201004e0154013839f0cb24f1436580dd0052021424d804b05a6003400c826502ae027c02d8097017a035c3a580ff069e01dc0e38909124218aa05ec029010a126c30b86830b92031204bc02904ca) (ReplayFast.packedGroup 6 0x16ac03485db05761fb441782d6806300c47d48ee9006a15f42c085e11f6a472c7db81d1059a13043524035868a3d6a018c5db03a21ffc4029191105e0aec0348eeb0b560b5a014ce931cee3a54034833f04b9007e000800b004e062406e8023003600f419684af02ba03bc002818b017a1384178800f0572140421a809502ae02a49678f272c8e00d400f8e951d023a5c1188048803f0ae41788f272c8e00c42ed847900523b2a000c00b03120374011801b007a0cb425785350a6613fc360815d01de0014023818b016e138455780710966558c18480a7230e007c17886d504b202a4b2082eb006a014c2ed81d10ffe464415d800100d201ac23c8edb0b5a0112035ce7507ce39fa029c4e100623b2474682cb14b2226c5c8403180a63b5c034803080a70b240298f1b00cf13045c34035806a3c4475e8f6b00a701a40958052806b00d47458ec30462017e1658ab2806b176c0148ed51e2e00ec1f3402980d2017a005c0270036062406e8023007a0574077818b09c200a401a8f8f1d4a3bd48099027096604ac03485db05e2002a01ac18901ba008c00d803d000a00a404a80a9004e0cb429a815d01de13fc1e4818b09c200d40fc8f911d4e3bdc55784b3025601a47a782f100a748fc0de803b119900d60c480dd0046006c01e800500520254013832d095e14d429984ff02ba062c01a8f8b1d462abc259956306123d2c12c964105d6406426082cf170d00d60c480dd0046006c01e8029086a009c0ae818b09c2176c01a84b305e2254423885a900a6409477c8ea91eb601a46f840538bb60cfc03480451cf100d62708ee300d20cfa014c0270036062406e8023007a0574077800f09663e3c7c5825d1f21009e01485e900d6009c270833b005b006c0c5815e8053006c0c5815f005a009c00d818901ba008c01e815d01de062c2708435007200d47828f070bba08ac2d5802903a100d60ae80ef09c2019c17a80351d6600c60958030806b37d401a81d0805b009c0c480dd0046006c01e815d008e0f240c584e11d463bcc0fc85dd005a10d401c90170b5601144a89018808b13040e681e2805b4b1c86f8f4b2032089c448402781ba008c00d803d0312062c013802d202500f602380730856029a016c04701d6138401680a7137a01cc07790df1e063ac4834884720dd00b621584c71e060a0c75840278036011c0118189031613841f0806b0bd2057407780271dea3c44115802d086a0aec01c87ed1e2620bc2d59556805b0f840ae92c721be14ac1758ab2804f006c0c483e102ba03bc2f4806b031613847e083eb05ea07ec3f587ef05de1e940b38203025611aa00dc09d0033006401c802d0046062406e87cb0036009a00cc039005a037400c8027ac32048200cc18901ba008c00d8039003219c4013401982ae10c4344400380460624259800f000637b4adf8023031212cc00c800e8007062c0c48023096605f4007809501520bb41788053005a13840018ec120523c54022842f09fe41b42fd80690079011601c907f08aa4262001c189004612cc00783ed0312008c259818b02fa003c04a82ed05e2014c016804501ba138427f832d0d82558c2fd83090d9e12942998eef0006404c75280690bc2017e095800ba4020aea001c2590152000c0348fde80070bc401e8eb10bc20aec3f387eb22261e6c17781670016000c096805f1d1616f415e806d1d86132490187f70b8e1a3c0728ebe80db3a2c34f82cb05d6077413080d302d2377a02fc98108760214762403d807a04ac0b3877305de1db439d87eb0cc216140de82bb1ec208ec8374053805a008c0c4818b09c2402c77e8ead0256017c03684b3001e022481b805300d241340b385e105de1fac15d405380da008c6f6805281130624011806d09660fb4007406d8312008c016900b00be062c7568efd025602dc06e84e11f32019c0b3877705de1e8c3f5817100da014c2d084312b023d64143822303fd01b627081a7206d017e77e82f105ea12cc7cc405380460374029804100be01b403983ed014d01b60c4954680a700b4029903f00bf00b40854053890e00e4090402d80da3eec03680dd00a601cc011805f014e0104016800f13da5bb40c58189016e138404880891e463b446f781bf00ce04ac17a81670ee61ddc39d87a301563934ac08477050e3d742f182048113037405e80b703160624011804500be003c02996ed13da01cc053804100da024401692b90112130404989bb157604ec04d82f50182379204dc1bd1dca37fc0ad80bb017e1ce43c981d6812708c41118f9b1f3a17bc92640919cf63a1c7478ddb04460bd406089b281132f1c567831b174d01b6036805f0162037402980730046029c020800f13da5bb40c580450312027401c8f39018602c425f80891c02116c7d540898446045455b80c105ea379a036c05f01ba014c0398023014e010404e80390265017e1f6805380a6009c0c4800500a6025419685350a62148427f80eb0bda10e4036809680a706241968521001e017c08b84ff0bda03ac029405f81120214012c05f0132009202fc05f040e02c481c405f80be4102044c189065a148407580970112024414c90768037004c00d80a680470274011409183d2069484b4089a07a042c12e90568047062c052809b0252011404480390316029404d8129008a02f406e8091024e))) (q (ReplayFast.packedGroup 6 0x1c006801b0182037416f80da800f000c002800d0016003c120924b000d003e00f807f040e0264714400b8016003c712826d1ac9003e13a82071ac5002e7168e27046e359a003c003000a090c241824480070014000800d00060034005817300360482001c0dd0006031406f85970b1617d400383b100ba009404c80b11c41001e00c832e8007444495490b900f2000c08080dd0ce235ac5f6815113b5000e0808003002a048413a802c800b0034000800f000e00148888011003a4aa42f7801302ea18740118275016217141118d70803b037488880c52dda217c00181cf0e89004606e8011001d004e954810100060482002c00f01ba00440038005031602dc00580dd002617c430e85c10056570c26d804f05c9004e00380050312015400780dd00260c4c14b80328027001c00580010041001e007800101ba0c140098027000e095402383db014e01bc03880310039001e8a28483245617c4003402781ba004200ec22d00c2087c04c822b1f41004e00780dd007a48b40009111228a4c5c008c2971375003e00080dd001a00740089111245a00f40469145001d004600e800101ba0c1405b800100220954023818903160f6c047813905860354097401181ba0004952922b0026004459b85ed0be217ac3b180c910dd007600080dd060a003400e800b000a062404780218bda00c430e401d81ba444400e92a900f217bc30e85c5055244ea00ed11101ba031402e96ed001f255c06089ba801b003402080dd00021ee40568058801b003400292bb04a9003600080dd0f720fec85c858b24860314056804100b10006000800d01ba003c01a807b1152453c00a802102d60072010d14f00f6005406b801d8602237c4cc400f80020034007801d04ce0034000801d00f64544968809d04aa0a2445480d701ba13c401080e92d7e013a010c09d02ee095401f8026803b032c04e8020801f00a4000800d1152453c0b583d70b160f6400892d122a201ec8a2800f01ba00741d888df01fa02dc10e804f044a01d200ec00d00024b448a8807b013a0a5c0464001813a0034000801c806b027405e8020801b124c000800d2a3100ce4fe831b13e500360198615092602f4010861b00020374093842922ae4b3c0068011009a014459b86b902f60e740038131021a26ea019c001115900c6161811d287100be06a91e2805b1164186402b80b6035c5b44015802a00ac016823704da41f200ac015005600b4830827502c100b600a802b1b6636ec10381608057005401680850105005600a802b005b02146e7402b8056021400a402b8056019484e401580560f240c3801500ca36ea015c02d0056354c68685c30b6100ae015802d199e00bc051845f08ce00d4019803102464b4439e9151212238ec7638e73214e041c2608a0e8063333c019914508ce11948888765016a14bc0188038806b00bc0429058805f00ac0178143208500be015802d199e00bc01a812322a2421c13a8180806b02d401a40399ee639cc8528fb3214e3b1c03190dd0a7100be237802b005a00bc01ac04b210d00be06e9145254a013413f8d6b139a5aac13a80b2805700b46678da91b9230ac2e183d707b6038400890b90eea117c015402d805a00ba019c8a901ce117c8b3403181ce117c268402f9b86026404e8dba805b00b40a981650c02037483e803122221a347d7846708ca39b48a290991eda1ba43cf87a30f3600cc8fa8813005e09840698e36806305940a9907d1a8a333c07591451eda08cc01880e1095208f2018d1451eda4b4471b84670e7a39b44548ebf005e1e5484d402d8c02051200fc01f1c5900a60708116804f01f4933402380463e5c0328d7c804702c413a8d7a8033000c3434015a096061c83e4003800619dc00a4003804e006401380030dfa171c33b807700fa021401f8177018a45148a7921d2516132c8b3801124ce11b41fd802312ba08e415681ee804f021401c4019a222000c37e867700ee01f4042862d007e01cc50583fb24fa1c6cb60895d00ae006476e80430236533ca7140198a76288409b844b0291000e33b80850006162c2e480c500e600641fd40259c3e09dc71a400381ba000a011c71b0c7e188c37f40038cda035c33b807d010a00940398a0b0322000c01196ed016e00640c583fb09b60ad40ef804e8007009450580032221008e042807d0cee035c336802514160004042807301ae01f41fd82b500463b7426a818b048a063a011c0272ce6008a013c0b7048a5602012c0c5228a453c90e928b25da049400980111dba44441fd82b5004602dc0814023920a0cd487e4015810a002c5058014803f389c10f8e34803719dc3358a95022d002e012808a800b068c0f581a3000a36940c18dae800b068c11b8293206d000606e818b0312008c00d803d02ba13fc19680050a6614d42578027001600040168095259e007c7b08fa1098e3ac42599563061200ec178825907ce5904837401f8046006c0c480dd007a05740168005012a4b3c000800b004e0cb425785350a6603bc27f818b09c2007c259956306120bc412c964105d600a474482191ecd00a60148eb320e60b24033402988f208c402f8eb4803f3e8c7488f25231645040e840018036062c0af84e10316062400d80dd004600f40ae80ef004e002c0008029003e13fc21a803902ae00c47d78ee71f5a) (q (ReplayFast.packedGroup 4 0x124c00380f300022a2c00580010006001c24980f3017a2f5a000c007020a02f400080050012003c0608b4724e20e24006400f80160026001800701aa041405b80bd00020014004835b078e0304a96877d0fa20e9c08e865725fa4ae2004c0b7017a29b2003c009016e02f4000800514da2f641c6800717ae5594006c0bd000e2f5c05b8a6d000200143bd87852196216ca5c941b27be2d1c06c8b990cb60e5c890816280130024005c37f0002543c0024009816e0004002883d1519000600080bd01ba0c12002c0dd0012000c30d8493014a031401b80048013001c50d89bb001a0d740058011076a434c37d862d0df21a7c3be800701021b941c087df2afa27cc004819913b602e41cb825324fe09fcb1489991ca6279416380868017003c005800d002228742a7941901b2000c24980d1012e148cac94011816e26a2005c0b71352002c007c0d51439002e006800301f6005c50e854f21961f3c3c4877d06ba041408e802f12ca1b041f0800f001642ca007c9b913b224944f7400b8f161d343c484a700161304276400d817a27f2005c3690efa434c4cd819908a61bda003c135000500160018493014a210a001c09d017a00040028003000e44448a280b5255e0922003c003001609540238007000a037400683db01fa0ec2005c003228a) (ReplayFast.packedGroup 0 0xb70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36804 : (runProg 6 (evenMask 217) (s36804,get4 s36804 0) p36804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h76 h80 h88 h92 h102 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z3 1)⟩,⟨Z959,Z4858,Z959,Z959⟩,⟨Z1820,(R (R Z5861 u60 60) u124 124),Z1820,Z1820⟩,⟨Z2628,Z6963,Z2628,Z2628⟩⟩,⟨⟨Z141,Z4024,(R Z7800 u108 108),Z141⟩,⟨(R Z1145 u88 88),Z5301,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2027 103),Z6260,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7202,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4378,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1383,Z5449,Z1383,Z1383⟩,⟨(R Z2240 u108 108),Z6538,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3198,Z7362,Z3198,Z3198⟩⟩,⟨⟨Z557,Z4692,Z557,Z557⟩,⟨(R u29 Z1557 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z6815,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3455,(R (R Z7570 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3767,(R Z7706 u92 92),(R u65 Z27 65)⟩,⟨Z989,Z5193,Z989,Z989⟩,⟨Z1836,Z6000,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z6995,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4199,(R (R Z7831 u64 64) u108 108),(R u76 Z185 76)⟩,⟨(R Z1197 u88 88),Z5334,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2075 120),(R (R Z6404 u24 24) u88 88),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2964,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z392,Z4463,Z392,Z392⟩,⟨(R (R Z1437 u12 12) u60 60),Z5494,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2314 109),Z6578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,(R Z7490 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4770,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2517 113),Z6839,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,(R Z7598 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,Z7742,(R u65 Z62 65)⟩,⟨Z1031,Z5217,Z1031,Z1031⟩,⟨(R Z1868 u108 108),Z6072,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,(R (R Z7041 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4252,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1307,Z5372,Z1307,Z1307⟩,⟨Z2152,(R (R Z6460 u24 24) u88 88),Z2152,Z2152⟩,⟨Z2999,(R Z7274 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4542 u60 60) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1490 93),Z5531,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z6630 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,(R (R Z7508 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5715,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6863 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3585,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,Z7771,(R u1 Z99 1)⟩,⟨Z1095,Z5252,Z1095,Z1095⟩,⟨(R u103 Z2007 103),(R Z6190 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2829 103),(R (R Z7113 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z322 u39 39),Z4310,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1352,(R (R Z5416 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2189,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2189,Z2189⟩,⟨(R Z3050 u124 124),(R (R Z7320 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4588,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5580,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6721,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3382,(R Z7532 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z921,Z4828,Z921,Z921⟩,⟨Z1765,Z5773,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6918,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,(R (R Z7654 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R Z7689 u92 92),(R u1 Z11 1)⟩,⟨Z968,(R (R Z4865 u60 60) u124 124),Z968,Z968⟩,⟨Z1824,(R (R Z5872 u60 60) u124 124),Z1824,Z1824⟩,⟨(R Z2651 u56 56),(R (R Z6974 u24 24) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z164,(R (R Z4039 u60 60) u124 124),Z7805,Z164⟩,⟨Z1164,Z5306,Z1164,Z1164⟩,⟨(R u38 Z2041 38),Z6286,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7206,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z357,Z4404,Z357,Z357⟩,⟨Z1404,Z5457,Z1404,Z1404⟩,⟨Z2253,Z6546,Z2253,Z2253⟩,⟨Z3207,(R Z7369 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4708,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R (R Z7714 u92 92) u108 108),(R u65 Z31 65)⟩,⟨Z997,Z5198,Z997,Z997⟩,⟨Z1847,Z6008,Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z7003,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,Z4211,(R Z7841 u64 64),Z194⟩,⟨Z1254,Z5339,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z6412,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,(R Z7245 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨(R u29 Z1472 29),Z5501,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6596,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3293,Z7495,Z3293,Z3293⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4781 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5692,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2522,Z6843,Z2522,Z2522⟩,⟨Z3527,Z7606,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7748 u108 108),(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),Z5228,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6092,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7083 u24 24) u88 88),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z276,Z4262,Z276,Z276⟩,⟨Z1321,Z5380,Z1321,Z1321⟩,⟨(R Z2159 u46 46),(R (R (R Z6468 u24 24) u88 88) u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3020 u60 60),Z7280,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z495,Z4547,Z495,Z495⟩,⟨(R u93 Z1494 93),Z5541,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z6644 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,(R Z7512 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4803,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6869,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R Z7776 u108 108),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),Z5257,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2012 103),(R Z6208 u108 108),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2833 103),(R (R Z7127 u64 64) u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z329,Z4318,Z329,Z329⟩,⟨(R Z1356 u92 92),(R (R Z5428 u60 60) u124 124),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2199,(R Z6498 u92 92),Z2199,Z2199⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7326,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z537 u12 12),Z4656,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5588,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6726,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3397,(R Z7538 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z926,Z4837,Z926,Z926⟩,⟨Z1789,(R (R Z5786 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6946,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3645,(R (R Z7662 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7697 u92 92),(R u65 Z19 65)⟩,⟨Z979,Z4887,Z979,Z979⟩,⟨Z1828,Z5976,Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R (R Z6979 u24 24) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z172 76),Z4046,(R Z7818 u108 108),(R u76 Z172 76)⟩,⟨Z1186,Z5314,Z1186,Z1186⟩,⟨(R u103 Z2061 103),(R (R Z6356 u24 24) u88 88),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2921 113),Z7218,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4418,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),Z5462,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6560,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3234 u64 64),(R Z7377 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4724 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R Z7582 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R (R Z7722 u64 64) u92 92),(R u1 Z37 1)⟩,⟨Z1004,(R (R Z5205 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1854,Z6024,Z1854,Z1854⟩,⟨(R u38 Z2754 38),Z7013,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4242 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,Z5347,Z1278,Z1278⟩,⟨(R u109 Z2122 109),(R Z6424 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,(R Z7258 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4504 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z5508,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6602 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3304 120),(R Z7500 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4785,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5700,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,(R (R Z7617 u64 64) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R (R Z7753 u64 64) u108 108),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z5233,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u38 Z1930 38),(R Z6126 u92 92),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2818 120),(R Z7088 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4276,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1328,Z5402,Z1328,Z1328⟩,⟨Z2180,(R (R Z6476 u24 24) u88 88),Z2180,Z2180⟩,⟨Z3042,Z7310,Z3042,Z3042⟩⟩,⟨⟨Z505,Z4564,Z505,Z505⟩,⟨(R u93 Z1498 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,(R Z7517 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z898,Z4812,Z898,Z898⟩,⟨Z1753,(R (R Z5744 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z6887,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R (R Z7644 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R (R Z7781 u64 64) u108 108),(R u65 Z117 65)⟩,⟨Z1131,Z5272,Z1131,Z1131⟩,⟨(R u103 Z2019 103),Z6228,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2871 120),(R (R Z7157 u64 64) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4332,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1360,Z5433,Z1360,Z1360⟩,⟨Z2230,(R (R Z6508 u92 92) u108 108),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7341 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4664 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1531 93),Z5601,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),Z6796,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3422,(R (R Z7551 u64 64) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z930,Z4843,Z930,Z930⟩,⟨(R u103 Z1798 103),(R (R Z5844 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),Z6950,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3672,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z7702 u92 92),(R u65 Z23 65)⟩,⟨Z984,Z4896,Z984,Z984⟩,⟨Z1832,(R Z5988 u92 92),Z1832,Z1832⟩,⟨Z2670,(R Z6987 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z179,Z4192,(R Z7823 u108 108),Z179⟩,⟨Z1192,(R (R Z5324 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u103 Z2065 103),(R Z6376 u108 108),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2934 113),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z381 80),Z4452,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1415,(R (R Z5470 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u45 Z2304 45),Z6570,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3243,(R (R Z7382 u64 64) u108 108),Z3243,Z3243⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4731,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1591 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),(R Z6829 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R Z7590 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7735,(R u1 Z41 1)⟩,⟨(R Z1011 u24 24),Z5209,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1863,(R Z6058 u92 92),Z1863,Z1863⟩,⟨(R u120 Z2773 120),(R (R Z7021 u64 64) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z247,Z4247,Z247,Z247⟩,⟨(R u93 Z1292 93),Z5358,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2140,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2140,Z2140⟩,⟨(R Z2995 u124 124),Z7267,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 Z465 14),Z4527,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1486 93),Z5522,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6612,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R (R Z7504 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4792,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5707,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6857,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,(R Z7622 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R Z7762 u64 64),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z1940 38),Z6182,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2822 120),(R (R Z7108 u24 24) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z300,(R (R Z4301 u60 60) u124 124),Z300,Z300⟩,⟨Z1342,(R (R Z5409 u60 60) u124 124),Z1342,Z1342⟩,⟨(R Z2185 u108 108),(R (R Z6484 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3046 u124 124),Z7315,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z525,(R (R Z4579 u60 60) u124 124),Z525,Z525⟩,⟨(R u29 Z1502 29),Z5575,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6680,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3352,(R Z7524 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z906,Z4819,Z906,Z906⟩,⟨(R Z1760 u102 102),(R (R Z5751 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2577 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,(R (R Z7649 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R Z7790 u64 64),(R u65 Z127 65)⟩,⟨Z1141,Z5296,Z1141,Z1141⟩,⟨(R u103 Z2023 103),(R (R Z6248 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2878 120),(R Z7177 u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4362,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,Z5441,Z1370,Z1370⟩,⟨(R Z2236 u108 108),(R Z6528 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7350 u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4682 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨(R u80 Z2481 80),(R (R Z6806 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3430,(R Z7556 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z934,Z4849,Z934,Z934⟩,⟨(R u103 Z1810 103),(R (R Z5851 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),Z6957,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3708,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z5 1)⟩,⟨Z960,Z4861,Z960,Z960⟩,⟨Z1821,(R (R Z5866 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2644,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2644,Z2644⟩⟩,⟨⟨Z160,Z4027,(R Z7801 u108 108),Z160⟩,⟨Z1146,Z5302,Z1146,Z1146⟩,⟨(R u103 Z2028 103),(R Z6268 u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7203 u24 24) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z347,Z4380,Z347,Z347⟩,⟨Z1400,(R (R Z5451 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨Z3202,(R Z7363 u108 108),Z3202,Z3202⟩⟩,⟨⟨Z564,(R (R Z4697 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1564 29),Z5615,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R Z6817 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3456,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,(R Z7707 u92 92),(R u65 Z28 65)⟩,⟨Z991,Z5194,Z991,Z991⟩,⟨Z1837,(R Z6002 u108 108),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z7000 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z186,Z4200,(R (R Z7832 u64 64) u108 108),Z186⟩,⟨(R Z1198 u88 88),Z5335,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2076 120),(R Z6406 u92 92),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2965,(R Z7239 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z394 80),Z4467,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5496 u60 60) u124 124),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2315 109),Z6580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,Z7491,Z3261,Z3261⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4771,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1604,Z5671,Z1604,Z1604⟩,⟨(R u113 Z2518 113),Z6840,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z7599,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,Z7743,(R u65 Z63 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5219 u60 60) u124 124),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1869 u108 108),(R Z6074 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2802,Z7054,Z2802,Z2802⟩⟩,⟨⟨(R u38 Z263 38),Z4254,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1309,Z5375,Z1309,Z1309⟩,⟨Z2156,(R (R Z6462 u24 24) u88 88),Z2156,Z2156⟩,⟨Z3011,(R Z7275 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4543 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),Z5532,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6632 u108 108),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3324,(R (R Z7509 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4800,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5716,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6864 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3586,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,Z7773,(R u1 Z100 1)⟩,⟨Z1102,Z5253,Z1102,Z1102⟩,⟨(R u103 Z2008 103),(R Z6192 u92 92),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2830 103),(R (R Z7116 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4312,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨Z2192,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2192,Z2192⟩,⟨Z3051,(R Z7321 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R Z534 u12 12),Z4650,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2424 109),Z6722,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3385,Z7533,Z3385,Z3385⟩⟩,⟨⟨Z922,Z4831,Z922,Z922⟩,⟨(R Z1786 u39 39),(R (R Z5776 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,(R (R Z7655 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R (R Z7690 u92 92) u108 108),(R u1 Z15 1)⟩,⟨Z969,Z4866,Z969,Z969⟩,⟨Z1825,Z5956,Z1825,Z1825⟩,⟨(R Z2652 u60 60),(R (R (R Z6975 u24 24) u88 88) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4040 u60 60) u124 124),(R Z7807 u64 64),(R Z165 u12 12)⟩,⟨Z1167,(R (R Z5310 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u38 Z2043 38),Z6288,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2895 49),(R Z7208 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z360,(R (R Z4409 u60 60) u124 124),Z360,Z360⟩,⟨Z1406,Z5458,Z1406,Z1406⟩,⟨(R Z2264 u12 12),Z6548,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3208,(R Z7370 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4721 u60 60) u124 124),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z7579 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R (R Z7716 u92 92) u108 108),(R u65 Z34 65)⟩,⟨Z998,Z5201,Z998,Z998⟩,⟨Z1848,Z6012,Z1848,Z1848⟩,⟨Z2731,(R Z7008 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R Z7842 u64 64),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5340,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z6414,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,Z7249,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z408 1),Z4496,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),Z5502,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z6598 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3294,Z7496,Z3294,Z3294⟩⟩,⟨⟨Z776,Z4782,Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5695 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6847 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,Z7607,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7749 u108 108),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5229,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6098 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2815 120),(R Z7084 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z285,Z4266,Z285,Z285⟩,⟨Z1322,Z5381,Z1322,Z1322⟩,⟨Z2170,(R (R Z6470 u24 24) u88 88),Z2170,Z2170⟩,⟨Z3037,Z7307,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z499 76),Z4548,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),Z5545,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6648 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,(R Z7513 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4806,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u38 Z1723 38),Z5737,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2555 113),Z6871,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3596,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R Z7777 u108 108),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),Z5262,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2013 103),Z6212,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2867 120),(R Z7145 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4322,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1357 u92 92),Z5429,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2209,(R Z6500 u92 92),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7327,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4661 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1527 93),Z5592,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6736 u24 24) u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3399,(R Z7546 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z927,Z4838,Z927,Z927⟩,⟨(R Z1791 u39 39),(R (R Z5787 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3647,(R (R Z7663 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R Z7698 u92 92) u108 108),(R u65 Z20 65)⟩,⟨Z980,Z4888,Z980,Z980⟩,⟨Z1829,Z5980,Z1829,Z1829⟩,⟨(R u120 Z2661 120),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z175 76),Z4047,(R Z7820 u108 108),(R u76 Z175 76)⟩,⟨Z1187,Z5315,Z1187,Z1187⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6360 u92 92),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2927 113),(R Z7220 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4422,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1410 u92 92),Z5463,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6564,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3235 u64 64),(R Z7378 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4726 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5653,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z7583 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R (R Z7729 u64 64) u92 92),(R u1 Z38 1)⟩,⟨Z1005,Z5206,Z1005,Z1005⟩,⟨Z1856,Z6046,Z1856,Z1856⟩,⟨(R u120 Z2762 120),(R Z7015 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4243 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z6428,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2992,Z7259,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4507,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5518 u60 60) u124 124),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2323 109),(R Z6604 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3305 120),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4787,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u80 Z1642 80),Z5701,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2527 49),Z6851,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3542,Z7618,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7754,(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z5234,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z1934 38),Z6136,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7089,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4288,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1329,Z5403,Z1329,Z1329⟩,⟨Z2182,(R (R Z6478 u24 24) u88 88),Z2182,Z2182⟩,⟨Z3043,Z7311,Z3043,Z3043⟩⟩,⟨⟨(R Z510 u78 78),Z4568,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1499 93),Z5571,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6656,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,(R Z7520 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z900,Z4813,Z900,Z900⟩,⟨Z1754,Z5745,Z1754,Z1754⟩,⟨Z2574,(R (R Z6889 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3617,(R (R (R Z7645 u24 24) u88 88) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,Z7784,(R u65 Z118 65)⟩,⟨Z1138,(R (R Z5274 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u103 Z2020 103),Z6240,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2872 120),Z7158,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4357 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1362,Z5436,Z1362,Z1362⟩,⟨Z2232,(R Z6512 u92 92),Z2232,Z2232⟩,⟨Z3158,(R Z7344 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z544 76),Z4671,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1533 93),Z5602,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2471 80),Z6801,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3424,Z7552,Z3424,Z3424⟩⟩,⟨⟨Z931,(R (R Z4846 u60 60) u124 124),Z931,Z931⟩,⟨Z1799,Z5845,Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R Z6952 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3674,(R (R (R Z7667 u24 24) u88 88) u108 108),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7703 u92 92),(R u65 Z24 65)⟩,⟨Z985,(R (R Z4901 u60 60) u124 124),Z985,Z985⟩,⟨Z1833,Z5992,Z1833,Z1833⟩,⟨(R u120 Z2673 120),(R (R Z6991 u64 64) u92 92),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u76 Z181 76),Z4194,(R Z7824 u108 108),(R u76 Z181 76)⟩,⟨Z1193,Z5326,Z1193,Z1193⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6392,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u113 Z2939 113),(R (R Z7230 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4458 u60 60) u124 124),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1418,(R (R Z5491 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2306 45),Z6572,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3244,Z7385,Z3244,Z3244⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4732,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u93 Z1592 93),Z5661,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),(R Z6831 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,Z7591,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,Z7738,(R u1 Z43 1)⟩,⟨Z1018,Z5211,Z1018,Z1018⟩,⟨(R Z1865 u108 108),Z6062,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2775 120),Z7022,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u14 Z249 14),Z4248,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1293 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2145,(R (R Z6454 u24 24) u88 88),Z2145,Z2145⟩,⟨(R Z2996 u124 124),(R Z7271 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z466 14),Z4531,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1487 93),Z5526,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6620,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z830,(R (R Z4796 u60 60) u124 124),Z830,Z830⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5710,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6858,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3575,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R Z7767 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z5245,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z1943 38),Z6184,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7110 u24 24) u88 88),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z308,(R (R Z4302 u60 60) u124 124),Z308,Z308⟩,⟨Z1343,Z5410,Z1343,Z1343⟩,⟨(R Z2186 u108 108),(R (R Z6486 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3047 u124 124),Z7317,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z529,(R (R Z4580 u60 60) u124 124),Z529,Z529⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5576,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2420 109),Z6692,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3355,Z7525,Z3355,Z3355⟩⟩,⟨⟨Z907,(R (R Z4823 u60 60) u124 124),Z907,Z907⟩,⟨(R Z1761 u102 102),Z5752,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2578 49),Z6907,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,(R Z7797 u108 108),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z5297,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2024 103),(R Z6250 u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2880 120),Z7178,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z343,Z4364,Z343,Z343⟩,⟨Z1374,Z5442,Z1374,Z1374⟩,⟨(R Z2237 u108 108),Z6534,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7351 u92 92),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4683 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),Z5607,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u108 108),Z6808,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3451,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z936,Z4852,Z936,Z936⟩,⟨Z1815,(R (R Z5854 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z6958 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3710,(R (R Z7675 u24 24) u88 88),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3730,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z8 1)⟩,⟨Z962,Z4862,Z962,Z962⟩,⟨Z1822,(R (R Z5867 u60 60) u124 124),Z1822,Z1822⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6972 u24 24) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z162 u12 12),Z4032,(R (R Z7802 u64 64) u108 108),(R Z162 u12 12)⟩,⟨(R Z1147 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2029 103),Z6272,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7204 u92 92),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z353,Z4384,Z353,Z353⟩,⟨Z1401,Z5452,Z1401,Z1401⟩,⟨Z2243,(R Z6542 u108 108),Z2243,Z2243⟩,⟨Z3205,Z7364,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4699 u60 60) u124 124),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1565 29),Z5616,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2498 49),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3458,(R (R Z7572 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R Z7709 u92 92),(R u65 Z29 65)⟩,⟨Z992,Z5196,Z992,Z992⟩,⟨Z1838,(R Z6004 u108 108),Z1838,Z1838⟩,⟨(R u113 Z2714 113),Z7001,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4206,Z7833,(R u76 Z187 76)⟩,⟨(R Z1199 u88 88),(R (R Z5337 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R Z6408 u92 92),Z2083,Z2083⟩,⟨(R Z2970 u60 60),(R (R Z7241 u92 92) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z397 80),Z4470,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5498,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2316 109),Z6588,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z7492,Z3263,Z3263⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4774,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1606,Z5688,Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z6841 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R Z7604 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7745,(R u65 Z64 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5220,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1870 u108 108),(R Z6076 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2805,(R (R Z7056 u24 24) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4256,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1310,Z5376,Z1310,Z1310⟩,⟨(R Z2157 u46 46),(R (R Z6464 u24 24) u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3016,(R (R Z7277 u64 64) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4544 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1492 93),Z5537,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R Z6636 u108 108),Z2382,Z2382⟩,⟨Z3325,(R (R Z7510 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4801,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5732,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6866 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,Z7774,(R u1 Z101 1)⟩,⟨Z1114,(R (R Z5255 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u103 Z2009 103),Z6196,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2831,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z324 u39 39),Z4314,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R Z1354 u92 92),Z5424,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2197,(R Z6494 u92 92),Z2197,Z2197⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7322,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z535 u12 12),Z4651,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5585 u60 60) u124 124),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2435,Z6723,Z2435,Z2435⟩,⟨Z3393,Z7534,Z3393,Z3393⟩⟩,⟨⟨Z923,(R (R Z4835 u60 60) u124 124),Z923,Z923⟩,⟨(R Z1787 u39 39),Z5777,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),Z6922,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3642,(R (R (R Z7660 u24 24) u88 88) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R Z7692 u92 92),(R u1 Z16 1)⟩,⟨Z970,Z4867,Z970,Z970⟩,⟨Z1826,Z5964,Z1826,Z1826⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6976 u24 24) u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z166 u12 12),Z4043,(R Z7811 u64 64),(R Z166 u12 12)⟩,⟨(R Z1169 u24 24),(R (R Z5311 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u38 Z2045 38),(R (R Z6354 u24 24) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2908 49),Z7209,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z366,(R (R Z4410 u60 60) u124 124),Z366,Z366⟩,⟨(R Z1407 u92 92),Z5459,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6552,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3209,Z7375,Z3209,Z3209⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4722 u60 60) u124 124),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1569 29),Z5645,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R Z7580 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3797,(R (R (R Z7717 u64 64) u92 92) u108 108),Z35⟩,⟨Z999,Z5202,Z999,Z999⟩,⟨Z1850,Z6016,Z1850,Z1850⟩,⟨Z2734,(R Z7009 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z4234,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1260 29),Z5342,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),Z6416,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,(R Z7250 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4502 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1474 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z6599 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3298 120),Z7498,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4783,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5697,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z6848,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R Z7612 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7750 u108 108),(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5230,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z6118,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7085,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4270,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1323,Z5397,Z1323,Z1323⟩,⟨Z2171,(R (R Z6472 u24 24) u88 88),Z2171,Z2171⟩,⟨Z3038,(R (R Z7308 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z500 76),Z4550,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1496 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),(R (R Z6650 u64 64) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,(R (R Z7515 u92 92) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z883,(R (R Z4810 u60 60) u124 124),Z883,Z883⟩,⟨Z1736,Z5738,Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R Z6873 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R Z7778 u108 108),(R u65 Z115 65)⟩,⟨Z1127,(R (R Z5265 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u103 Z2015 103),Z6220,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2868 120),(R Z7153 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4326,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1358,Z5430,Z1358,Z1358⟩,⟨Z2210,(R Z6502 u92 92),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4662 u60 60) u124 124),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1528 93),Z5593,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6737 u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3413,(R Z7547 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z928,Z4839,Z928,Z928⟩,⟨(R u103 Z1796 103),Z5788,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),(R Z6948 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3649,(R (R Z7664 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7699 u92 92),(R u65 Z21 65)⟩,⟨Z981,(R (R Z4891 u60 60) u124 124),Z981,Z981⟩,⟨Z1830,(R (R Z5982 u24 24) u88 88),Z1830,Z1830⟩,⟨(R u120 Z2666 120),(R Z6982 u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4048,(R Z7821 u108 108),(R u76 Z176 76)⟩,⟨Z1190,Z5321,Z1190,Z1190⟩,⟨(R u103 Z2063 103),Z6366,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2928 113),Z7221,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4426,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),Z5466,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2302 45),(R Z6566 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3237,(R Z7379 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R Z4727 u60 60) u124 124),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1583 93),Z5656,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R (R Z7587 u64 64) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,Z7733,(R u1 Z39 1)⟩,⟨Z1009,Z5207,Z1009,Z1009⟩,⟨Z1857,(R (R Z6054 u24 24) u88 88),Z1857,Z1857⟩,⟨(R u120 Z2764 120),(R Z7016 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4244 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z5353,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,Z6444,Z2133,Z2133⟩,⟨(R Z2993 u124 124),Z7262,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z455,Z4515,Z455,Z455⟩,⟨(R u93 Z1484 93),Z5520,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6606,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3310 120),(R (R Z7502 u24 24) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4788,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1648 80),(R (R Z5705 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2528 49),(R Z6855 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3559,Z7619,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z87,Z3876,Z7756,Z87⟩,⟨(R u93 Z1076 93),Z5237,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1936 38),Z6172,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2820 120),(R (R Z7095 u24 24) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4292,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1330,(R (R Z5405 u60 60) u124 124),Z1330,Z1330⟩,⟨(R Z2183 u108 108),(R (R Z6480 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3044,(R Z7313 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z512,(R (R Z4577 u60 60) u124 124),Z512,Z512⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6664,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3341,(R (R Z7521 u64 64) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z901,Z4815,Z901,Z901⟩,⟨Z1758,Z5746,Z1758,Z1758⟩,⟨Z2575,(R Z6890 u92 92),Z2575,Z2575⟩,⟨Z3618,(R (R Z7646 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4006,Z7785,(R u65 Z125 65)⟩,⟨Z1139,Z5276,Z1139,Z1139⟩,⟨(R u103 Z2021 103),Z6244,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2874 120),Z7174,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z340,(R (R Z4358 u60 60) u124 124),Z340,Z340⟩,⟨Z1368,Z5438,Z1368,Z1368⟩,⟨Z2234,(R Z6520 u92 92),Z2234,Z2234⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7346 u92 92) u108 108),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4672,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1535 93),Z5603,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),Z6803,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3427,Z7554,Z3427,Z3427⟩⟩,⟨⟨Z932,Z4847,Z932,Z932⟩,⟨(R u103 Z1808 103),Z5846,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6953,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,(R (R (R Z7668 u24 24) u88 88) u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7704 u64 64) u92 92),(R u65 Z25 65)⟩,⟨Z986,(R (R Z4902 u60 60) u124 124),Z986,Z986⟩,⟨Z1834,Z5996,Z1834,Z1834⟩,⟨(R Z2678 u124 124),Z6993,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z182 76),Z4196,(R (R Z7826 u64 64) u108 108),(R u76 Z182 76)⟩,⟨(R Z1195 u88 88),Z5328,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2073 120),Z6396,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2942,(R (R (R Z7231 u24 24) u88 88) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4459 u60 60) u124 124),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1424,Z5492,Z1424,Z1424⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R Z6574 u108 108),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3258,Z7386,Z3258,Z3258⟩⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨(R u93 Z1593 93),Z5662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R (R Z6832 u92 92) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,Z7594,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R Z7740 u64 64),(R u1 Z44 1)⟩,⟨Z1019,Z5215,Z1019,Z1019⟩,⟨(R Z1866 u108 108),Z6064,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2778,(R Z7035 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z4250,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨(R u93 Z1299 93),Z5361,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,(R (R Z6456 u24 24) u88 88),Z2150,Z2150⟩,⟨Z2997,(R Z7272 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z476 14),Z4534,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1488 93),Z5527,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6624,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,(R (R Z7506 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4797,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5711,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6860,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3581,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7769 u108 108),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),Z5246,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6186 u24 24) u88 88),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u103 Z2827 103),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z314,(R (R Z4304 u60 60) u124 124),Z314,Z314⟩,⟨Z1350,Z5411,Z1350,Z1350⟩,⟨Z2187,(R (R Z6487 u24 24) u88 88),Z2187,Z2187⟩,⟨(R Z3048 u124 124),Z7318,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z530,Z4583,Z530,Z530⟩,⟨(R u29 Z1504 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3357,Z7527,Z3357,Z3357⟩⟩,⟨⟨Z908,Z4825,Z908,Z908⟩,⟨Z1762,Z5768,Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6909,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R (R Z7652 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R Z7798 u108 108),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),Z5298,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2025 103),(R Z6252 u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2883 120),(R Z7181 u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4366,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1376,Z5443,Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z6535,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,(R Z7355 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z554,(R (R Z4684 u60 60) u124 124),Z554,Z554⟩,⟨(R u29 Z1555 29),Z5610,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6810,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,(R (R Z7568 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z941,(R (R Z4856 u60 60) u124 124),Z941,Z941⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3719,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R Z7688 u92 92),(R u1 Z9 1)⟩,⟨Z967,Z4863,Z967,Z967⟩,⟨Z1823,Z5868,Z1823,Z1823⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6973 u24 24) u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4038 u60 60) u124 124),Z7803,(R Z163 u12 12)⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7205,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z354,Z4402,Z354,Z354⟩,⟨Z1403,Z5453,Z1403,Z1403⟩,⟨Z2247,(R Z6544 u108 108),Z2247,Z2247⟩,⟨Z3206,Z7365,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4700 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1566 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3460,(R (R Z7576 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R (R Z7712 u92 92) u108 108),(R u65 Z30 65)⟩,⟨Z993,Z5197,Z993,Z993⟩,⟨Z1845,Z6006,Z1845,Z1845⟩,⟨(R u113 Z2719 113),(R Z7002 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z190,Z4210,Z7834,Z190⟩,⟨Z1200,Z5338,Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z6410,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,(R Z7242 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z402 u88 88),Z4490,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1468 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3292 120),(R Z7494 u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 Z755 80),Z4777,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5690 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),Z6842,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3512,(R Z7605 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3857,(R Z7747 u64 64),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z5221,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6080,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R (R Z2808 u39 39) u56 56),Z7082,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4258,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1317,(R (R Z5379 u60 60) u124 124),Z1317,Z1317⟩,⟨(R Z2158 u46 46),(R (R (R Z6466 u24 24) u88 88) u108 108),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3018,Z7278,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z489 76),Z4546,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1493 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z6640 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4802,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5735 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3963 u60 60) u124 124),(R Z7775 u64 64),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),Z5256,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2010 103),Z6200,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2832 103),(R Z7120 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z325 u39 39),Z4316,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1355 u92 92),Z5426,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2198,(R Z6496 u92 92),Z2198,Z2198⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7325 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),Z4652,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1509 29),Z5586,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6724 u108 108),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3395,Z7536,Z3395,Z3395⟩⟩,⟨⟨Z924,Z4836,Z924,Z924⟩,⟨(R Z1788 u39 39),(R (R Z5780 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z6924,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3644,(R (R Z7661 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R (R Z7696 u64 64) u92 92),(R u1 Z18 1)⟩,⟨Z971,(R (R Z4886 u60 60) u124 124),Z971,Z971⟩,⟨Z1827,Z5968,Z1827,Z1827⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6978 u24 24) u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z167 u12 12),Z4044,(R Z7816 u64 64),(R Z167 u12 12)⟩,⟨(R Z1172 u24 24),Z5312,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2048,(R (R Z6355 u24 24) u88 88),Z2048,Z2048⟩,⟨Z2916,Z7217,Z2916,Z2916⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4416,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),(R (R Z5461 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6556,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3211,(R Z7376 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4723 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R (R Z7581 u92 92) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R Z7718 u92 92),(R u1 Z36 1)⟩,⟨Z1003,Z5203,Z1003,Z1003⟩,⟨Z1851,Z6020,Z1851,Z1851⟩,⟨(R u38 Z2751 38),Z7010,(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R u65 Z226 65),Z4236,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1261 29),Z5345,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),(R Z6422 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,(R Z7256 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4503 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1476 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),(R Z6600 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3299 120),Z7499,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4784,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5699 u60 60) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6849 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z7613 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R Z7751 u108 108),(R u65 Z69 65)⟩,⟨Z1042,(R (R Z5232 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u38 Z1928 38),(R (R Z6122 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2817 120),Z7086,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4272,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1327,(R (R Z5400 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2179,(R (R Z6474 u24 24) u88 88),Z2179,Z2179⟩,⟨Z3041,(R Z7309 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z501 76),Z4551,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),Z5550,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R (R Z6651 u64 64) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,(R Z7516 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z894,Z4811,Z894,Z894⟩,⟨Z1752,(R (R Z5740 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R Z6877 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R (R Z7643 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R Z7779 u108 108),(R u65 Z116 65)⟩,⟨Z1128,Z5267,Z1128,Z1128⟩,⟨(R u103 Z2016 103),Z6224,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2869 120),(R Z7155 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z334,Z4328,Z334,Z334⟩,⟨(R Z1359 u92 92),Z5432,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2229,(R (R Z6506 u92 92) u108 108),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4663 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1530 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6794 u24 24) u88 88),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3417,(R Z7550 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z929,Z4842,Z929,Z929⟩,⟨(R u103 Z1797 103),(R (R Z5840 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2604 113),Z6949,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3651,(R (R Z7665 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7700 u92 92),(R u65 Z22 65)⟩,⟨Z983,(R (R Z4895 u60 60) u124 124),Z983,Z983⟩,⟨Z1831,(R (R Z5984 u24 24) u88 88),Z1831,Z1831⟩,⟨(R u120 Z2667 120),(R Z6984 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u76 Z178 76),Z4190,(R (R Z7822 u64 64) u108 108),(R u76 Z178 76)⟩,⟨Z1191,Z5322,Z1191,Z1191⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6368,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u113 Z2933 113),Z7224,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,Z4432,Z380,Z380⟩,⟨Z1414,Z5467,Z1414,Z1414⟩,⟨(R u45 Z2303 45),(R Z6568 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3242,(R Z7380 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R Z4728 u60 60) u124 124),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,Z7589,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R Z7734 u108 108),(R u1 Z40 1)⟩,⟨(R Z1010 u24 24),Z5208,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1860,(R (R Z6056 u24 24) u88 88),Z1860,Z1860⟩,⟨(R u120 Z2771 120),(R Z7017 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z244,Z4246,Z244,Z244⟩,⟨(R u93 Z1287 93),Z5356,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2136,Z2136⟩,⟨(R Z2994 u124 124),(R Z7264 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨(R u93 Z1485 93),Z5521,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6608,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3313 u124 124),(R (R Z7503 u24 24) u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4789,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5706 u60 60) u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2529 49),(R Z6856 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3564,Z7620,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R Z7758 u64 64),Z88⟩,⟨(R u93 Z1077 93),Z5240,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1937 38),Z6180,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4294,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1341,Z5406,Z1341,Z1341⟩,⟨(R Z2184 u108 108),(R (R Z6482 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3045,Z7314,Z3045,Z3045⟩⟩,⟨⟨Z524,(R (R Z4578 u60 60) u124 124),Z524,Z524⟩,⟨(R u29 Z1501 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6668,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,Z7522,Z3351,Z3351⟩⟩,⟨⟨Z904,Z4816,Z904,Z904⟩,⟨(R Z1759 u102 102),(R (R Z5750 u60 60) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2576 49),Z6903,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R (R Z7647 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R Z7786 u64 64),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z5295 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u103 Z2022 103),(R (R Z6246 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2877 120),Z7175,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4360 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1369,(R (R Z5440 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2235,(R Z6524 u92 92),Z2235,Z2235⟩,⟨(R Z3180 u64 64),(R Z7347 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4681 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1552 u78 78),(R (R Z5605 u60 60) u124 124),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2477 80),(R Z6805 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3428,Z7555,Z3428,Z3428⟩⟩,⟨⟨Z933,Z4848,Z933,Z933⟩,⟨(R u103 Z1809 103),(R (R Z5850 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),Z6954,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3707,(R (R (R Z7669 u24 24) u88 88) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R (R Z7705 u92 92) u108 108),(R u65 Z26 65)⟩,⟨Z988,Z4903,Z988,Z988⟩,⟨Z1835,Z5998,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R Z6994 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z184 76),Z4198,(R (R Z7829 u64 64) u108 108),(R u76 Z184 76)⟩,⟨(R Z1196 u88 88),Z5330,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2074,(R (R Z6402 u24 24) u88 88),Z2074,Z2074⟩,⟨Z2946,(R (R Z7235 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4460 u60 60) u124 124),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1435 u60 60),Z5493,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2313 109),(R Z6576 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,(R (R Z7489 u24 24) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4769,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z5666,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,(R Z7596 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7741 u108 108),(R u1 Z45 1)⟩,⟨Z1025,Z5216,Z1025,Z1025⟩,⟨Z1867,Z6070,Z1867,Z1867⟩,⟨(R Z2785 u102 102),Z7039,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u14 Z261 14),Z4251,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1304,(R (R Z5370 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2151,(R (R Z6458 u24 24) u88 88),Z2151,Z2151⟩,⟨(R Z2998 u124 124),(R Z7273 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z477 14),Z4536,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1489 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R Z6628 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3321,(R (R Z7507 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4798,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5714 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6862 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3582,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7770,(R u1 Z92 1)⟩,⟨Z1091,Z5251,Z1091,Z1091⟩,⟨(R u103 Z2004 103),(R (R Z6188 u24 24) u88 88),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2828,(R (R Z7112 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨Z317,Z4306,Z317,Z317⟩,⟨Z1351,(R (R Z5415 u60 60) u124 124),Z1351,Z1351⟩,⟨(R Z2188 u108 108),(R (R Z6488 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3049 u124 124),(R Z7319 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z531,Z4584,Z531,Z531⟩,⟨(R u29 Z1505 29),Z5579,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6720 u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3359,(R Z7530 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z920,Z4827,Z920,Z920⟩,⟨(R Z1763 u102 102),(R (R Z5771 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2586 49),(R Z6910 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3637,(R (R (R Z7653 u24 24) u88 88) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R Z7799 u108 108),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2026 103),Z6256,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2887 120),Z7185,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4368,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,Z5447,Z1380,Z1380⟩,⟨(R Z2239 u108 108),Z6536,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3196,(R Z7361 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z555,Z4687,Z555,Z555⟩,⟨(R u29 Z1556 29),Z5611,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z6813,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3454,(R (R Z7569 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z957,Z4857,Z957,Z957⟩,⟨Z1819,(R (R Z5860 u60 60) u124 124),Z1819,Z1819⟩,⟨Z2626,Z6961,Z2626,Z2626⟩,⟨Z3725,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36804 ok36804)
