import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s34795 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 972874287541846052) (lf 57349)) (node (lf 48932092846101) (lf 1008900880973979692) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772698647) (lf 94569274638376) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 7969885227341442498568) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 11208417415) (lf 3473723) (lf 9076897053841562697766) (lf 11208417415)) (node (lf 88253503491431971867082756) (lf 6346364587667236257808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516139) (lf 100067638165556) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 7305649321597894688782) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3309943) (lf 95118293049477) (lf 95118293049477)) (node (lf 128105521160357) (lf 6346391613663047041048) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151792) (lf 1044920335231418382) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1049465172316979368) (lf 127553416003606) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 7895981168451274506268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 1107993270875504708) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577650871) (lf 107764488110136) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335431) (lf 3490073) (lf 7969876235535350530084) (lf 1335431)) (node (lf 972861642219094152) (lf 900818892459933748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100617327796375) (lf 8265042157312772997160) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 81373255860236) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 79791760605869320014209028) (lf 3342661) (lf 140753998577782) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 6346391609265000529936) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 7896107283534492270646) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 101165002326036) (lf 7852597349) (lf 7852597349))) (node (node (lf 96216999387275) (lf 878285499884830736) (lf 96216999387275) (lf 96216999387275)) (node (lf 15772000427) (lf 6715389545532692463640) (lf 15772000427) (lf 15772000427)) (node (lf 1026930679425286276) (lf 738675561106538518) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909419) (lf 1153011674626949142) (lf 909419) (lf 909419))) (node (node (lf 810733705035423890) (lf 756694358199435294) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7084346957107568115856) (lf 7896026204447548293148) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15906513037) (lf 6124985639985762959368) (lf 15906513037) (lf 15906513037)) (node (lf 16443449529) (lf 135253084520516) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 9076770951952484466724) (lf 2483200005)) (node (lf 10478164998020038606868) (lf 1008906378532118582) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953542185) (lf 7379517379178834346028) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 6789140486433576091660) (lf 1827027) (lf 1827027))) (node (node (lf 7379454313395251101828) (lf 3490139) (lf 8560262135479863541828) (lf 7379454313395251101828)) (node (lf 8486322024707362447522) (lf 6641611572038928285712) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592311) (lf 698139315229851656) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 8560027921910960783380) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 10939924496) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915728511141) (lf 7084369463003828371480) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 13288824902) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852679219) (lf 108862657576996) (lf 7852679219) (lf 7852679219))) (node (node (lf 84023517546408279781031942) (lf 963857187447529502) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339638579221) (lf 6641602572536254922782) (lf 31339638579221) (lf 31339638579221)) (node (lf 130856783577286) (lf 114358336749576) (lf 130856783577286) (lf 130856783577286)) (node (lf 16376496316) (lf 127557845188696) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 7305739406784581795878) (lf 1543577607)) (node (lf 999903581552459926) (lf 13422362691) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416639129) (lf 8264952088618760306734) (lf 12416639129) (lf 12416639129)) (node (lf 193520556769360) (lf 6051207674188580175886) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 24740957921293) (lf 3260777) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920940896786378440712) (lf 8265006115321614434320) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 864796144030826654) (lf 738675560435449868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257831) (lf 7305739396888977145876) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 878300893584719896) (lf 114910844559497) (lf 114910844559497)) (node (lf 11142328850567594852390) (lf 6346391615862070296604) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333810761) (lf 972867689868099620) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443662517) (lf 129753513033766) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145159) (lf 11275624488) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973625493) (lf 7084369466302363254814) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 828759097586679816) (lf 15101206729) (lf 15101206729)) (node (lf 3285391) (lf 135256305746036) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3457297) (lf 1107982276363206692) (lf 155655)) (node (lf 10330573028832560971784) (lf 864786796906020910) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65424633258023) (lf 8264925063722461151272) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1153030365385375752) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 1122313) (lf 3375425) (lf 1044936280431722552) (lf 1122313)) (node (lf 99517413531813) (lf 7379382255796850196496) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548467) (lf 8265006135112823734324) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 9002749776382260445198) (lf 1925351) (lf 1925351))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104984289417) (lf 7379409281792660979736) (lf 128104984289417) (lf 128104984289417)) (node (lf 581699) (lf 10403086356) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 17181098006) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 810737553593761820) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715618958) (lf 95667980976156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668971721) (lf 1044949473161969744) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577896665) (lf 127555697705016) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1597579) (lf 3473693) (lf 9076680879959936892964) (lf 1597579)) (node (lf 972878684850651272) (lf 1008905283517022260) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 6715398563727063498796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 91268860657676) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110512261111943) (lf 3260743) (lf 9076680890955053170744) (lf 110512261111943)) (node (lf 88859811120685952419553314) (lf 8264852992934283558928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094009373) (lf 8265105215404137693238) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 127553281785876) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938927759) (lf 878288798419763216) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 1071941933532561430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911023) (lf 828759098526203926) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 783715955963707422) (lf 1237015) (lf 1237015)) (node (lf 864788446912512144) (lf 8265006121918684200988) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 129756332327052) (lf 7969660047360073564168) (lf 129756332327052) (lf 129756332327052)) (node (lf 15638143161) (lf 127556637229126) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 9076861023945032040484) (lf 10000343173)) (node (lf 103364630364308) (lf 900827140743299136) (lf 103364630364308) (lf 103364630364308)) (node (lf 11511025036863824265240) (lf 7379562415175108132908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321693) (lf 8560027917512914272268) (lf 6510321693) (lf 6510321693))) (node (node (lf 1138699) (lf 3408225) (lf 8560226107782356140102) (lf 1138699)) (node (lf 1384489) (lf 8264925050528321617936) (lf 1384489) (lf 1384489)) (node (lf 4228309039) (lf 747682759421771784) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 792724803814735892) (lf 7986815079) (lf 7986815079))) (node (node (lf 1224988445433233416) (lf 1008895936393117712) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 130304007577741) (lf 8264961083723387158552) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852103) (lf 15838961772) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577880275) (lf 129753378816036) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 1008893184392585246) (lf 87421443301511) (lf 87421443301511)) (node (lf 64325255864357) (lf 94568603549726) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783495310) (lf 134149546344456) (lf 130856783495310) (lf 130856783495310)) (node (lf 25636487230) (lf 135254426697816) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 9076626837863919976486) (lf 2617368583)) (node (lf 303139) (lf 14362001443) (lf 303139) (lf 303139)) (node (lf 12416622761) (lf 7379562416274619760686) (lf 12416622761) (lf 12416622761)) (node (lf 141302345441489) (lf 101164599672846) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 86321394720907) (lf 3375473) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919941079177) (lf 117657408552976) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 972862741059141644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781959) (lf 9076626827968315326484) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256136) (lf 878307490654584856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524510375) (lf 7084261378811794538524) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614661) (lf 891803996086911014) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547829) (lf 17181229094) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026202252887867526) (lf 810742501865848876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702859460757) (lf 7379562407478526738462) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 1107982274484158472) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 7969822192339821985828) (lf 77978150488493595035746308)) (node (lf 101715094462601) (lf 963877534318641198) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 7379517376979811090472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 8560262102494514708488) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 22541666230281) (lf 3506497) (lf 140750643134532) (lf 22541666230281)) (node (lf 125906229469349) (lf 5829873768000938803216) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564843) (lf 117659824472116) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 1071953477867782158) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 3408255) (lf 25840603766799) (lf 25840603766799)) (node (lf 8560081976655523119240) (lf 6346436649659320827928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 828747553519894548) (lf 1630403) (lf 1630403)) (node (lf 1941739) (lf 7231862349700968775702) (lf 1941739) (lf 1941739))) (node (node (lf 99516071190675) (lf 878307490923020316) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526737) (lf 7084360458003596869660) (lf 97318524526737) (lf 97318524526737)) (node (lf 8560262142083443769540) (lf 140751985139800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798361) (lf 135252279214136) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1089541) (lf 3408159) (lf 8707755005684329529380) (lf 1089541)) (node (lf 221203) (lf 900827140072210486) (lf 221203) (lf 221203)) (node (lf 9076653868811560468630) (lf 8264925065921484406828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 114358605185036) (lf 14564384921) (lf 14564384921))) (node (node (lf 110511187370117) (lf 3490135) (lf 9002983986652628320312) (lf 110511187370117)) (node (lf 100617059377319) (lf 8264898028930557345808) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581245) (lf 123158187999296) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 135249863294996) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671480971) (lf 783715955024183312) (lf 10671480971) (lf 10671480971)) (node (lf 59926403915789) (lf 7895990173451506008088) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 11006148635) (lf 15503794375) (lf 15503794375)) (node (lf 7449944145) (lf 1107982275423682582) (lf 7449944145) (lf 7449944145))) (node (node (lf 47830836387863) (lf 864780749256523806) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 123155772080156) (lf 12282405043) (lf 12282405043)) (node (lf 16040730823) (lf 82472499068936) (lf 16040730823) (lf 16040730823)) (node (lf 1153056760108089528) (lf 135253218738246) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 828759099599945766) (lf 11074117765)) (node (lf 34636696838159) (lf 13087801408) (lf 34636696838159) (lf 34636696838159)) (node (lf 101717107974313) (lf 109962706092076) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827031) (lf 9076536751577721241612) (lf 1827031) (lf 1827031))) (node (node (lf 5033287691) (lf 3514795) (lf 8560262142076933308496) (lf 5033287691)) (node (lf 31338833174537) (lf 8264952072126085890064) (lf 31338833174537) (lf 31338833174537)) (node (lf 516143) (lf 972862740790706184) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 7969741118750436147220) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724190736521) (lf 734173610880778264) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707655931444491223180) (lf 8265006119719660945432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166964745) (lf 16509747227) (lf 48933166964745) (lf 48933166964745)) (node (lf 204517015437412) (lf 17181212708) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 118207768879239) (lf 783718705078321192) (lf 118207768879239) (lf 118207768879239)) (node (lf 93089501971846011145191444) (lf 7379481342685233922078) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436416017) (lf 7305649318299359805448) (lf 5436416017) (lf 5436416017)) (node (lf 17248821441) (lf 135255500439656) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 1153029267886997542) (lf 4765048839)) (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 12953526425) (lf 109962840309806) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668560) (lf 127552879132686) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 10537246859) (lf 3482023) (lf 10537246859) (lf 10537246859)) (node (lf 128104984289447) (lf 6198808653873847435288) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691389105) (lf 1107970729880502284) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 1153055654958497812) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 10201096216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318524477583) (lf 6641584557038233780252) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013063) (lf 118759068229720) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798679) (lf 13960085584) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 900827139401121836) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424759956) (lf 109961766567966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 8781478916191355863048) (lf 48934106587159) (lf 48934106587159)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 9002839860469435924516) (lf 1335429)) (node (lf 119307280490633) (lf 819754099167117364) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091751) (lf 105564391079976) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 9076897037348888281096) (lf 1777753) (lf 1777753))) (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 140751985311832) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 7084252365015470014480) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1400987) (lf 105565330604086) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 6051207677487115059220) (lf 1990819) (lf 1990819))) (node (node (lf 9961448981879765196810) (lf 3539327) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (node (lf 11953940559313576148996) (lf 1098963531162615828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 8707601875600417259542) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 10469531676) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766697) (lf 8264952078723155656732) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262142083443769480) (lf 140753864188020) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17248985305) (lf 118760409858116) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 8560262117887677497380) (lf 4630585349)) (node (lf 1269899) (lf 963870386754863158) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 98967589650476) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905540248) (lf 134149814779916) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110512261177481) (lf 3293529) (lf 7969885260326791331908) (lf 110512261177481)) (node (lf 127004935774343) (lf 7084324422609508073488) (lf 127004935774343) (lf 127004935774343)) (node (lf 12684992669) (lf 8265105225299742343240) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 6789140490831622602772) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 11745222791) (lf 11745222791)) (node (lf 11068532865973856059404) (lf 7379508360984463310872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430036103) (lf 1441947) (lf 14430036103) (lf 14430036103)) (node (lf 202317522337872) (lf 91270471270436) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 30238650327047) (lf 900827138461597726) (lf 30238650327047) (lf 30238650327047)) (node (lf 16308953267) (lf 7084306415907579953182) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 11812274184) (lf 16040730767) (lf 16040730767)) (node (lf 17181868268) (lf 130855843250256) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 1098975077242667046) (lf 13221798021)) (node (lf 10551816850382935736334) (lf 1008911880586788928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719513) (lf 8265105209906579554348) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555800657) (lf 9076897039547911536652) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 765696608578928779) (lf 3309923) (lf 1153055659521900632) (lf 765696608578928779)) (node (lf 57728185999397) (lf 7896026197850478526480) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575583) (lf 1107970729612066824) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 1071953478270435348) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 878296495538143256) (lf 114910844559503) (lf 114910844559503)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 747687708499165220) (lf 44535120437257) (lf 44535120437257)) (node (lf 1675403390463279156) (lf 108862791794726) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782145171) (lf 819747502097350696) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 7084360459103108497438) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712273) (lf 6789149491433807593480) (lf 1712273) (lf 1712273)) (node (lf 3195139) (lf 17181802604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 1153035864956862502) (lf 13355786375)) (node (lf 1351717) (lf 1008923975214694486) (lf 1351717) (lf 1351717)) (node (lf 499763) (lf 123156980039726) (lf 499763) (lf 499763)) (node (lf 827427) (lf 17181032462) (lf 827427) (lf 827427))) (node (node (lf 9731940485) (lf 3309941) (lf 9731940485) (lf 9731940485)) (node (lf 101716705222821) (lf 7084252369413516525592) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695665) (lf 96767426281486) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257833) (lf 101165136543766) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013723795) (lf 734173611149213724) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221903) (lf 6420241642551826022428) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502125705) (lf 1071957876786708536) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577880279) (lf 15973351534) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346057) (lf 963864884028997667) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 123155906297886) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 7969876220142187741192) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 1153012775078117412) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 1044931881579905060) (lf 90117)) (node (lf 48932092846089) (lf 1008913530458210348) (lf 48932092846089) (lf 48932092846089)) (node (lf 65424767508519) (lf 8264916056523206393896) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 8560181037701221892104) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 13355901063) (lf 3506491) (lf 882806693846089784) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 6420151563962208682000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 417835) (lf 8264961099116549947444) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 7969732108252646506510) (lf 1925349) (lf 1925349))) (node (node (lf 10537246853) (lf 3342711) (lf 10537246853) (lf 10537246853)) (node (lf 128104447385737) (lf 6641539518842936737816) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231119024) (lf 1071941932995690510) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449976939) (lf 130851950936086) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944596496403) (lf 878296495806578716) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 8264916049926136627228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906181) (lf 972886381565771846) (lf 128107668906181) (lf 128107668906181)) (node (lf 1112522164304265398) (lf 108863999754296) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597575) (lf 3375389) (lf 8560172045895129923620) (lf 1597575)) (node (lf 972878684850667668) (lf 12080930868) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642742935) (lf 117659019165736) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054346977352) (lf 6051198665889813790732) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 84122371432583) (lf 3162439) (lf 7305793459875714990136) (lf 84122371432583)) (node (lf 30239724216359) (lf 6641539514444890226704) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575901) (lf 8265042165009354391606) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 108861583835156) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 9731956875) (lf 9731956875)) (node (lf 11745452171) (lf 7379472332187444281368) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 882790749182656534) (lf 1630279) (lf 1630279)) (node (lf 909415) (lf 792724803948953622) (lf 909415) (lf 909415))) (node (node (lf 810731505810817156) (lf 878294296917508126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864788446912544936) (lf 8264961085922410414108) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906414733) (lf 792714907404632072) (lf 15906414733) (lf 15906414733)) (node (lf 17248887001) (lf 17181474884) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 1153040262869221412) (lf 4630683653)) (node (lf 10478164998020038606860) (lf 1008913531129298998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953542169) (lf 100067101294636) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 7231862344203410636812) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793297612932) (lf 3539291) (lf 1153040265016705092) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 7084333429808762830864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592303) (lf 698140414741495816) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 9664225296) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390243469) (lf 7379517368183718068248) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964805) (lf 13959913552) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577896691) (lf 114360215797796) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 963859941058854942) (lf 87421443301523) (lf 87421443301523)) (node (lf 29140480991253) (lf 6715389548831227346974) (lf 29140480991253) (lf 29140480991253)) (node (lf 122059750949006) (lf 118756383326216) (lf 122059750949006) (lf 122059750949006)) (node (lf 25636552814) (lf 129756868477016) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 7969822193439333613606) (lf 2617319431)) (node (lf 999903581552459918) (lf 13423370312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288703129) (lf 100067235512366) (lf 106115288703129) (lf 106115288703129)) (node (lf 123710025179345) (lf 90169483231246) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 24740957888517) (lf 3309929) (lf 24740957888517) (lf 24740957888517)) (node (lf 10920940896786378424328) (lf 109960827043856) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1581121) (lf 96767426265100) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 7969822183543728963604) (lf 16577847527) (lf 16577847527))) (node (node (lf 936828446616682632) (lf 819744752580083736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11142328842320922066958) (lf 6420178592157042720796) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48933703852041) (lf 1044925283906158628) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007269) (lf 130853024677926) (lf 2007269) (lf 2007269))) (node (node (lf 6715326495144419672198) (lf 1008898686447255592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702591025317) (lf 7379517371482252951582) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 972874285662797832) (lf 14027399313) (lf 14027399313)) (node (lf 3293443) (lf 17181868148) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3522833) (lf 140749300858916) (lf 286727)) (node (lf 84122774184073) (lf 900827139535339566) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633258007) (lf 6715425583125804515368) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 7969930263337716285448) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13745036271623) (lf 3408193) (lf 1098979475960266808) (lf 13745036271623)) (node (lf 95119098552453) (lf 83572547584016) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548459) (lf 109963242962996) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 9076536752677232869390) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 128105521160329) (lf 86871619387416) (lf 128105521160329) (lf 128105521160329)) (node (lf 614467) (lf 738675560972320788) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 6125057705276382412822) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182728842672787832836) (lf 819744752848519196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8781505959233624260750) (lf 7895990175650529263644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013001) (lf 1044953871208480856) (lf 119311039013001) (lf 119311039013001)) (node (lf 17249001705) (lf 129754720993336) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1335443) (lf 3490077) (lf 1153029267752779812) (lf 1335443)) (node (lf 1269787) (lf 1008913530995081268) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 7084333445201925619756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 11812306956) (lf 15101272279) (lf 15101272279))) (node (node (lf 84122371432581) (lf 3293511) (lf 9002902921859335503928) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 6346436645261274316816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559221) (lf 109964048269376) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 129752305074196) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671497359) (lf 756694357259911184) (lf 10671497359) (lf 10671497359)) (node (lf 24741897609229) (lf 6641611576436974796824) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 1098963531296833558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407344877742) (lf 972874286602321942) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 17044108140563) (lf 878297595452440606) (lf 17044108140563) (lf 17044108140563)) (node (lf 864788446778294416) (lf 109961632350236) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15839395980) (lf 9002677715489687502856) (lf 15839395980) (lf 15839395980)) (node (lf 1153056760913527000) (lf 129755660517446) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 1153051257985663012) (lf 11074084997)) (node (lf 103364630364300) (lf 12885426211) (lf 103364630364300) (lf 103364630364300)) (node (lf 11511056563710617518104) (lf 105564659515436) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15101321431) (lf 8707601870102859120652) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3440993) (lf 1153035867104346182) (lf 1006739467)) (node (lf 31338833174565) (lf 6715425569931664982032) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228309023) (lf 828747552714588168) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 6789149498030877360148) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023080250851340) (lf 1008885487811190800) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 130303739076749) (lf 7379562404179991855128) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 15972810779) (lf 57729796874311) (lf 57729796874311)) (node (lf 16309182643) (lf 130852890460196) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985504407) (lf 1008913529518686238) (lf 100615985504407) (lf 100615985504407)) (node (lf 64325255864341) (lf 7895981169550786134046) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 135249057988616) (lf 1712209) (lf 1712209)) (node (lf 210014640652350) (lf 17181638744) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 1153022670817132582) (lf 4764852231)) (node (lf 319523) (lf 14362632278) (lf 319523) (lf 319523)) (node (lf 12416622745) (lf 105564793733166) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564909264) (lf 107761669537806) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95117487743115) (lf 3408241) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447402149) (lf 123154966773776) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223028284) (lf 1044920335097200652) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 1153022669609173012) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248239752) (lf 900827138058944536) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524510351) (lf 86871887822876) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502125765) (lf 972868789379727398) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 12349472824) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 819749701120606252) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702322458773) (lf 105563719991326) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089988771729391762) (lf 140749300629512) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3449251) (lf 7231871364596804927524) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 8560118002699601379364) (lf 1106053)) (node (lf 119307280507017) (lf 1008901980485435427) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104730989123407855638) (lf 100066832859176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 9002983960264349253640) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 40133852274697) (lf 3522881) (lf 1107994371796418630) (lf 40133852274697)) (node (lf 99517413499013) (lf 6346382602065745772560) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564827) (lf 123157382692916) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 9002839848374808018958) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 3441023) (lf 25840603750411) (lf 25840603750411)) (node (lf 8560118005452542083208) (lf 6641584554839210524696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728707) (lf 882790749048438804) (lf 1728707) (lf 1728707)) (node (lf 15906726061) (lf 7305649325995941199894) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626131) (lf 900809546141335580) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 7379508363183486566428) (lf 106114751783081) (lf 106114751783081)) (node (lf 7969930299079227113608) (lf 1071984265065775208) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798329) (lf 17181376568) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 872488965) (lf 3440927) (lf 9002902910864219226148) (lf 872488965)) (node (lf 1286299) (lf 12215148598) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 6715425585324827770924) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 118756651761676) (lf 15101272265) (lf 15101272265))) (node (node (lf 110512261111941) (lf 3539287) (lf 9003083065844430651448) (lf 110512261111941)) (node (lf 127005338443943) (lf 6420241635954756255760) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058221) (lf 8265105220901695832128) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 17181081620) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 11745222795) (lf 11745222795)) (node (lf 11068316684945203691532) (lf 8264925054926368129048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13490512007) (lf 11007123492) (lf 13490512007) (lf 13490512007)) (node (lf 7315726417) (lf 140749300744214) (lf 7315726417) (lf 7315726417))) (node (node (lf 47832447000599) (lf 864777994370547742) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 8265105201110486532124) (lf 12148170899) (lf 12148170899)) (node (lf 14027382927) (lf 1153003977105915912) (lf 14027382927) (lf 14027382927)) (node (lf 17248985325) (lf 17181491270) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 13221601413) (lf 3375401) (lf 891809494383247398) (lf 13221601413)) (node (lf 1288046537603203086) (lf 963875884313002048) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 101717107974297) (lf 8265042159511796252716) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 1153011673955860492) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722763) (lf 3539297) (lf 1153040265822011472) (lf 9597722763)) (node (lf 57728185999399) (lf 7084369458605781860368) (lf 57728185999399) (lf 57728185999399)) (node (lf 516127) (lf 1044920334828765192) (lf 516127) (lf 516127)) (node (lf 7449927719) (lf 9002758786880050085908) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015053) (lf 878288798956634136) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709976289488486540) (lf 109961363914776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 16510050422) (lf 57729259986953) (lf 57729259986953)) (node (lf 1675403390463279156) (lf 11812519974) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782161559) (lf 878297596123529256) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593337380) (lf 95668115193886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223377) (lf 7969732104954111623176) (lf 6510223377) (lf 6510223377)) (node (lf 17248821441) (lf 17181769832) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9002902911963730853926) (lf 9597689991)) (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 12416524441) (lf 7896107279136445759534) (lf 12416524441) (lf 12416524441)) (node (lf 140752589619408) (lf 129751902421006) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 11610988683) (lf 3178869) (lf 11610988683) (lf 11610988683)) (node (lf 101716168335497) (lf 6346382606463792283672) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197744817) (lf 698139315632504846) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047028777) (lf 90170020102166) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221927) (lf 7084306414808068325404) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 882806692436803640) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798647) (lf 14496956504) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759301653) (lf 11544059948) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002839869819446395028) (lf 7896107270340352737310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 9002839845076273135624) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 8707610890496253411364) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 9076626836764408348708) (lf 1597573)) (node (lf 119309428007061) (lf 878301994975412276) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107859607) (lf 8265006128515753967656) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 1153055654153191432) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 140753327489132) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 7379400270195359711248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855787295240175770) (lf 7896071254737473241142) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8929278100447367282850) (lf 90169885884436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448981879765196806) (lf 684626310546522128) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3154485291) (lf 8264898033328603856920) (lf 3154485291) (lf 3154485291)) (node (lf 1459221259480481796) (lf 1107970730417373204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676909) (lf 8781388851895389683734) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 13087506460) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318390276241) (lf 7084369465202851627036) (lf 97318390276241) (lf 97318390276241)) (node (lf 8560262142083443753096) (lf 76974940848136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17248985273) (lf 127556503011396) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 8707836070477622345764) (lf 1409392645)) (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 7896017206044386557996) (lf 35737953558569) (lf 35737953558569)) (node (lf 761939) (lf 135249326424076) (lf 761939) (lf 761939))) (node (node (lf 110512261243017) (lf 3342681) (lf 8560181070686570725444) (lf 110512261243017)) (node (lf 100617059360903) (lf 7379472327789397770256) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548461) (lf 123159664394326) (lf 1548461) (lf 1548461)) (node (lf 15906676933) (lf 7231862348601457147924) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745353871) (lf 864770297789153296) (lf 11745353871) (lf 11745353871)) (node (lf 11068532865973856010252) (lf 98966247473176) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15503777927) (lf 12348489755) (lf 15503777927) (lf 15503777927)) (node (lf 202317388120144) (lf 11812503588) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 47832447049751) (lf 10940039198) (lf 47832447049751) (lf 47832447049751)) (node (lf 8929043885775664726162) (lf 7379454321087469649950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845511) (lf 101164197019656) (lf 16040845511) (lf 16040845511)) (node (lf 140753864851644) (lf 134154378182736) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 1107982276497424422) (lf 7231862348606289805445)) (node (lf 105014031999119) (lf 1008911876090257472) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953526455) (lf 7084360467899201519662) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401323098192) (lf 81373390077966) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 3342691) (lf 9076897093423981297774) (lf 1155085)) (node (lf 57727112224777) (lf 8264961079325340647440) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 140747891343368) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1107982275289464852) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 783715955561054232) (lf 97316510998665) (lf 97316510998665)) (node (lf 25841409253391) (lf 123155503644696) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 828752501791981604) (lf 57730333745221) (lf 57730333745221)) (node (lf 204517015322676) (lf 114360350015526) (lf 204517015322676) (lf 204517015322676))) (node (node (lf 100615985488007) (lf 878301994170105896) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322573461) (lf 98966650126366) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206729) (lf 7305658325498614562824) (lf 15101206729) (lf 15101206729)) (node (lf 3219847) (lf 134156391448686) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 9002983976757023670310) (lf 10134610055)) (node (lf 29140078370853) (lf 5756068777307456864272) (lf 29140078370853) (lf 29140078370853)) (node (lf 499755) (lf 8265105211006091182126) (lf 499755) (lf 499755)) (node (lf 942183) (lf 6125057700878335901710) (lf 942183) (lf 942183))) (node (node (lf 95118293082253) (lf 3342709) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121808009) (lf 85772107743256) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194305118384) (lf 828747553117241358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241481) (lf 108861718052886) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161207443) (lf 878288799225069596) (lf 14161207443) (lf 14161207443)) (node (lf 96218744414351) (lf 6641602571436743295004) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 891820488761327684) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880247) (lf 16376004724) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846103) (lf 963864889196724268) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772796967) (lf 8265105202209998159902) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617969311018801217558) (lf 8560172030501967134728) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3326217) (lf 828759099465728036) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 1062946280089419812) (lf 155653)) (node (lf 10330428896601853558792) (lf 810743601377476654) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424767508503) (lf 7379481348182792060968) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 9002902895471056437256) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13356032135) (lf 3522875) (lf 891813893100847160) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 6641512492847125954576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11584834534455200006170) (lf 105565196386356) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876163) (lf 8560027918612425900046) (lf 1876163) (lf 1876163))) (node (node (lf 11610988677) (lf 3449251) (lf 11610988677) (lf 11610988677)) (node (lf 101716705222793) (lf 6715326495137909162008) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620096901296) (lf 1098963530759962638) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449960491) (lf 134150485868566) (lf 7449960491) (lf 7449960491))) (node (node (lf 29139004465171) (lf 783715955829489692) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781442908838841073806) (lf 6641611578635998052380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119310502109321) (lf 1044943975603830854) (lf 119310502109321) (lf 119310502109321)) (node (lf 17249001717) (lf 114361557975096) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1204363) (lf 3391773) (lf 8707745998485074772004) (lf 1204363)) (node (lf 7969822186296669536392) (lf 12080144436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135801968320663) (lf 123156577386536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549287205854838808) (lf 6051207673089068548108) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 92919001325703) (lf 3211591) (lf 7969876246530466807864) (lf 92919001325703)) (node (lf 30239321546759) (lf 7379409277394614468624) (lf 30239321546759) (lf 30239321546759)) (node (lf 4094074925) (lf 117659958689846) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 114359142055956) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 734173610343907344) (lf 87420906365063) (lf 87420906365063)) (node (lf 15772016811) (lf 94568200896536) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 972862741730230294) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 909359) (lf 6789149499130388987926) (lf 909359) (lf 909359))) (node (node (lf 810733704834072708) (lf 774708756708950046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 797232803100295312) (lf 105563585773596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15839396036) (lf 6789068426640514777096) (lf 15839396036) (lf 15839396036)) (node (lf 17248886969) (lf 114362497499206) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 9076843009546522525732) (lf 4630814725)) (node (lf 103914386137229) (lf 900825489529700416) (lf 103914386137229) (lf 103914386137229)) (node (lf 31339638497305) (lf 7896026213243641315372) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728667) (lf 7305649320498383061004) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793767399558) (lf 3318163) (lf 9003083072441500418116) (lf 7379454317793767399558)) (node (lf 8486322021408760414342) (lf 7379481334988652527632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592287) (lf 10402988040) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 9076536755975767752724) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 13087408144) (lf 44531361898505) (lf 44531361898505)) (node (lf 130304007577765) (lf 100065759117336) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 14496784472) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662547) (lf 118758262374436) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 963877533244899358) (lf 100615582834835) (lf 100615582834835)) (node (lf 64324987412517) (lf 7084324430306089467934) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855843971214) (lf 127552476479496) (lf 130855843971214) (lf 130855843971214)) (node (lf 210014640652350) (lf 130856380121176) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 8781478932684030279718) (lf 4764803079)) (node (lf 8191210140077751713934) (lf 963880284506996808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526453) (lf 7896026214343152943150) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490649) (lf 91268994875406) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9887580933094851559428) (lf 3342697) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318121824421) (lf 7896107262643771342864) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702584) (lf 828747552983023628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 8781478922788425629716) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 878301993096364056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11142328850567594852366) (lf 6641539521041959993372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874249) (lf 1071946881670430756) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007221) (lf 134151559610406) (lf 2007221) (lf 2007221))) (node (node (lf 7895918115861830975622) (lf 783720904101576748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 100066161770526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1044931879700856840) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 17181884534) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3490067) (lf 7231952429390097743908) (lf 548871)) (node (lf 101715094462613) (lf 11678277678) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633159703) (lf 7379508369780556333096) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 8560226073697495678984) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 22541129293831) (lf 3440961) (lf 1107986675215024184) (lf 22541129293831)) (node (lf 125905692598437) (lf 7895891089861657165840) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548443) (lf 7896107282434980642868) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 1153011674090078222) (lf 1892547) (lf 1892547))) (node (node (lf 17043571204107) (lf 3359103) (lf 17043571204107) (lf 17043571204107)) (node (lf 6789194545579406164104) (lf 7895918115857467949080) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 680003) (lf 747682760227078164) (lf 680003) (lf 680003)) (node (lf 130857723322538) (lf 792723704437309462) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 10182836929063844724740) (lf 878301993364799516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318524526761) (lf 8264925057125391384604) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107132035209) (lf 1071975468972752984) (lf 128107132035209) (lf 128107132035209)) (node (lf 17249001689) (lf 130854232637496) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1597587) (lf 3522845) (lf 7969885242734605287460) (lf 1597587)) (node (lf 237595) (lf 864791194952532022) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 7379481350381815316524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 101164465455116) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110510650499205) (lf 3342663) (lf 9076689898154307928120) (lf 110510650499205)) (node (lf 88859811120682653817520134) (lf 7379454313390888255504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559213) (lf 8265042170506912530496) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 130851816718356) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745239183) (lf 774708755769425936) (lf 11745239183) (lf 11745239183)) (node (lf 59926403964965) (lf 7379481339386699038744) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736550504384708614) (lf 1107970730551590934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976937) (lf 1044931880640380950) (lf 7449976937) (lf 7449976937))) (node (node (lf 30238247673875) (lf 810737553727979550) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 15839297676) (lf 9076464691784659927048) (lf 15839297676) (lf 15839297676)) (node (lf 1153056760913395896) (lf 130855172161606) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 9003083054849314373668) (lf 13221568645)) (node (lf 846763051944411276) (lf 12886237248) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11511056563710483300376) (lf 7896071249239915102252) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1843423) (lf 8781388846397831544844) (lf 1843423) (lf 1843423))) (node (node (lf 2885787659) (lf 3473761) (lf 8560262136579375169606) (lf 2885787659)) (node (lf 22542605918217) (lf 7379508356586416799760) (lf 22542605918217) (lf 22542605918217)) (node (lf 516151) (lf 882790748243132424) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 7231871355800711905300) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851336) (lf 734172511369134104) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 6936768500368374268044) (lf 105563317338136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 15973179502) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108019665060905138) (lf 134151425392676) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171548823) (lf 774711505823563816) (lf 118208171548823) (lf 118208171548823)) (node (lf 64325524299813) (lf 8264916051025648255006) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510223433) (lf 17180983304) (lf 6510223433) (lf 6510223433)) (node (lf 2105569) (lf 129757942218856) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 7305793449980110340134) (lf 2617434119)) (node (lf 352291) (lf 14362001475) (lf 352291) (lf 352291)) (node (lf 106115288604825) (lf 7896071250339426730030) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709958062288) (lf 108861181181966) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9731940491) (lf 3441009) (lf 9731940491) (lf 9731940491)) (node (lf 101716705222823) (lf 8265105194513416765456) (lf 101716705222823) (lf 101716705222823)) (node (lf 175926223028280) (lf 1071941932861472780) (lf 175926223028280) (lf 175926223028280)) (node (lf 15503777959) (lf 1153040261795479572) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 10200834072) (lf 1204243) (lf 1204243)) (node (lf 131403519221931) (lf 7895918118056491204636) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147973) (lf 1044926383417786406) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986896983) (lf 13154779204) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551422750854) (lf 878301994438541356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6936804533563976614036) (lf 7896071241543333707806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 7305739390291907379208) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 8707691955289546227748) (lf 1138821)) (node (lf 119309428007063) (lf 1008901984982138926) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107957927) (lf 7896026211044618059816) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 9076770936559321677832) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 40134926016521) (lf 3547567) (lf 140751448440912) (lf 40134926016521)) (node (lf 125906229436549) (lf 6420169578360718196752) (lf 125906229436549) (lf 125906229436549)) (node (lf 1466539) (lf 8265105214304626065460) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 9076897040647423164430) (lf 1925283) (lf 1925283))) (node (node (lf 9961376916589078724614) (lf 3473791) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8560118009301034123400) (lf 6715371531134182948888) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1459205866317692932) (lf 972862741596012564) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906726061) (lf 7969732112650693017622) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321931657349) (lf 900827138327379996) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524493969) (lf 98966515908636) (lf 97318524493969) (lf 97318524493969)) (node (lf 8560226109437932765320) (lf 1108013062084804712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577667257) (lf 108864805060676) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 9076689887159191650340) (lf 1409359877)) (node (lf 1302683) (lf 12214362166) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 7084360466799689891884) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272217) (lf 127552744914956) (lf 15101272217) (lf 15101272217))) (node (node (lf 92919001391241) (lf 3211609) (lf 9076897063737167347768) (lf 92919001391241)) (node (lf 100616656707719) (lf 6641602564839673528336) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 6125057704176870785044) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 810737552788455440) (lf 96217938911367) (lf 96217938911367)) (node (lf 11068532865973856059428) (lf 6715425574329711493144) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118210990497927) (lf 11141341222) (lf 118210990497927) (lf 118210990497927)) (node (lf 202317522370664) (lf 1153035863883120662) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 30238650327059) (lf 878307491057238046) (lf 30238650327059) (lf 30238650327059)) (node (lf 16308936883) (lf 6420223629252828135454) (lf 16308936883) (lf 16308936883)) (node (lf 16040845521) (lf 90169080578056) (lf 16040845521) (lf 16040845521)) (node (lf 17248919741) (lf 118761215164496) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 11074183301) (lf 3424553) (lf 972874287676063782) (lf 11074183301)) (node (lf 1288063580369010710) (lf 963875879145463872) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12416639157) (lf 117659287601196) (lf 12416639157) (lf 12416639157)) (node (lf 1826975) (lf 140749300662284) (lf 1826975) (lf 1826975))) (node (node (lf 11476770955) (lf 3162467) (lf 1153055658985029712) (lf 11476770955)) (node (lf 57727112241161) (lf 7379517363785671557136) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 1071941932593037320) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 9076545763175022510100) (lf 7986798663) (lf 7986798663))) (node (node (lf 97316511015049) (lf 756688304778575896) (lf 97316511015049) (lf 97316511015049)) (node (lf 8707709974640019669132) (lf 7896107267041817853976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852101) (lf 2097179) (lf 48933703852101) (lf 48933703852101)) (node (lf 204517015437364) (lf 101166210285606) (lf 204517015437364) (lf 204517015437364))) (node (node (lf 100615985488019) (lf 810740302842593320) (lf 100615985488019) (lf 100615985488019)) (node (lf 93091568025198314593337364) (lf 8264925058224903012382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712329) (lf 1153011673687425032) (lf 1712329) (lf 1712329)) (node (lf 3162371) (lf 130857722298476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3473719) (lf 9076689888258703278118) (lf 10134560903)) (node (lf 1400995) (lf 15033983072) (lf 1400995) (lf 1400995)) (node (lf 7084382990303170461848) (lf 8265042160611307880494) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 843877) (lf 130851414065166) (lf 843877) (lf 843877))) (node (node (lf 86321394720901) (lf 3195253) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521160359) (lf 6641530511643681980440) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115557171377) (lf 10403037198) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282128667113555558440) (lf 91269531746326) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 12013707411) (lf 12013707411)) (node (lf 105015240155279) (lf 92369446043676) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614601) (lf 972878684984377400) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986667575) (lf 15570698344) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 11543273516) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857884217955877012) (lf 8265042151815214858270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 9002758795676143108132) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 1153022670682914852) (lf 1138823)) (node (lf 119309428007049) (lf 864790088797028387) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669479) (lf 109962437656616) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 78074720927756) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 1099009162774216814) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 85771570872336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 91269397528596) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 734170311808974864) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11745468587) (lf 6420241640352802766872) (lf 11745468587) (lf 11745468587)) (node (lf 15369576645) (lf 140747891441684) (lf 15369576645) (lf 15369576645)) (node (lf 1941677) (lf 9002749780780306956310) (lf 1941677) (lf 1941677))) (node (node (lf 6641530511650192507012) (lf 963856087935901724) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766673) (lf 7379517370382741323804) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906513093) (lf 78074452492296) (lf 15906513093) (lf 15906513093)) (node (lf 16443580633) (lf 130855037943876) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 8781623046772594769956) (lf 2483134469)) (node (lf 10478020865789331144716) (lf 1008906378532012067) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558553) (lf 8264952087519248678956) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 17181016076) (lf 761883) (lf 761883))) (node (node (lf 6198790635083801870468) (lf 3359067) (lf 7969930296323065118788) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 94567664025616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548445) (lf 698134917183275016) (lf 1548445) (lf 1548445)) (node (lf 15906676901) (lf 7305649324896429572116) (lf 15906676901) (lf 15906676901))) (node (node (lf 6420178585566483398790) (lf 878307490117713936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318390292645) (lf 7896017195049270280216) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 12349300792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990771) (lf 101166076067876) (lf 1990771) (lf 1990771))) (node (node (lf 84022336846697872777953286) (lf 10603749406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 92369580261406) (lf 1482805) (lf 1482805)) (node (lf 14966907023) (lf 107761266884616) (lf 14966907023) (lf 14966907023)) (node (lf 17181868220) (lf 135253889826896) (lf 17181868220) (lf 17181868220)))) (node (node (node (lf 1105927) (lf 3440941) (lf 140749300875302) (lf 1105927)) (node (lf 855771350710796430) (lf 1008913531800387648) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107875993) (lf 98967723868206) (lf 101717107875993) (lf 101717107875993)) (node (lf 193520556802136) (lf 6051198666989325418510) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 15944059559947) (lf 3178857) (lf 15944059559947) (lf 15944059559947)) (node (lf 57728185999369) (lf 7379562399781945344016) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292319) (lf 698139315498287116) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 140749300727828) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 878297595049787416) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026049777679) (lf 8265105198911463276568) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 882795697320525860) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007283) (lf 118758396592166) (lf 2007283) (lf 2007283))) (node (node (lf 118208171532423) (lf 864783498371137576) (lf 118208171532423) (lf 118208171532423)) (node (lf 103916265447589) (lf 7896017198347805163550) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027399313) (lf 7969741112153366380552) (lf 14027399313) (lf 14027399313)) (node (lf 3227907) (lf 135255903092846) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9076770953051996094502) (lf 11208351879)) (node (lf 29140078338053) (lf 5829855753602429288464) (lf 29140078338053) (lf 29140078338053)) (node (lf 499739) (lf 7084369478396991160372) (lf 499739) (lf 499739)) (node (lf 843843) (lf 6789140487533087719438) (lf 843843) (lf 843843))) (node (node (lf 10537279629) (lf 3252619) (lf 10537279629) (lf 10537279629)) (node (lf 128104984289445) (lf 7895909108658213191704) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595545776) (lf 882790748645785614) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241449) (lf 114359276273686) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161436819) (lf 756694358065217564) (lf 14161436819) (lf 14161436819)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311039013061) (lf 972885282054144068) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781975) (lf 16510222454) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 963877534184423468) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796951) (lf 6641602578033813061672) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788950) (lf 1153029265873731592) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195149) (lf 882802294994272292) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3408145) (lf 1098975077108449316) (lf 90119)) (node (lf 10330573028832560988180) (lf 819750800632234030) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 30239992635415) (lf 95668786282536) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 9076689871766028861448) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 7305658333200028598407) (lf 3350935) (lf 972878686393663544) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 7084234350616960499728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564861) (lf 7896071253637961613364) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 8707601871202370748430) (lf 1876131) (lf 1876131))) (node (node (lf 11611119757) (lf 3187075) (lf 11611119757) (lf 11611119757)) (node (lf 128105521225897) (lf 7084261376612771282968) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 698140415546802196) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 135249997512726) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 7084333436405832597532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 1071965573368102982) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896681) (lf 118759604551736) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1335435) (lf 3440925) (lf 9002893903664964468772) (lf 1335435)) (node (lf 972878684850667656) (lf 13087703092) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 7010591510958326464662) (lf 6641611587432091074604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346862616) (lf 90169349013516) (lf 1549291054346862616) (lf 1549291054346862616))) (node (node (lf 110511187370119) (lf 3227975) (lf 9002893914660080746552) (lf 110511187370119)) (node (lf 88858040197222780681601030) (lf 86871082516496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 118757188632596) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956871) (lf 711647910458277904) (lf 9731956871) (lf 9731956871)) (node (lf 8633859947400709554314) (lf 7895981166252251250712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664485213765386246) (lf 1044920335768289302) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943791) (lf 7305658333195195957270) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733705035423876) (lf 878296495940796446) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 864788446912544912) (lf 7896071240443822080028) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13960249484) (lf 7231790284410349322248) (lf 13960249484) (lf 13960249484)) (node (lf 17248755897) (lf 118760544075846) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9003074047650059616292) (lf 9463472261)) (node (lf 86321998758028) (lf 900825483422752832) (lf 86321998758028) (lf 86321998758028)) (node (lf 35737953443865) (lf 8264961094718503436332) (lf 35737953443865) (lf 35737953443865)) (node (lf 14899888282) (lf 7969732107153134878732) (lf 14899888282) (lf 14899888282))) (node (node (lf 7379454317793767399556) (lf 3375457) (lf 7969930297422576746566) (lf 7379454317793767399556)) (node (lf 8486322024707295297670) (lf 95667175669776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 532543) (lf 738675560167014408) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 1153011674492731412) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 963859940119330832) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915728511117) (lf 7896026202248525037592) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 15570526312) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443662515) (lf 127554355527716) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 1008895937332641822) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 7379472335485979164702) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783577230) (lf 130851011411976) (lf 130856783577230) (lf 130856783577230)) (node (lf 25636552766) (lf 134154915053656) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1543626759) (lf 3506479) (lf 9002839861568947552294) (lf 1543626759)) (node (lf 1335331) (lf 1008916278633300040) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 8264961095818015064110) (lf 101716973658265) (lf 101716973658265)) (node (lf 141302345490641) (lf 11812323342) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716168335525) (lf 8265042144118633463824) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702584) (lf 882790748511567884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 9002839851673342902292) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256140) (lf 864780748853870616) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11142328850567594819598) (lf 6715326497336932417564) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57730333745161) (lf 828753601303609382) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547829) (lf 135251071254566) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900690) (lf 878297596391964716) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 103915996881045) (lf 8264961087021922041886) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 1098975075229401096) (lf 16309215443) (lf 16309215443)) (node (lf 3326211) (lf 792724804888477732) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 7305739405685070168100) (lf 155659)) (node (lf 119307280507029) (lf 963865988708352046) (lf 119307280507029) (lf 119307280507029)) (node (lf 93694038668630720082395158) (lf 8264952085320225423400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 1153035862943596552) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 40133315338247) (lf 3473729) (lf 140749837828152) (lf 40133315338247)) (node (lf 99517145063557) (lf 8264825971336519286800) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564851) (lf 8265042163909842763828) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 6789149494732342476814) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204103) (lf 3383707) (lf 17043571204103) (lf 17043571204103)) (node (lf 8560118009301034123428) (lf 8264852997332330070040) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1614019) (lf 96767426330644) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 6789140491931134230550) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 864780749122306076) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 6715425576528734748700) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107668906121) (lf 1098997066737025112) (lf 128107668906121) (lf 128107668906121)) (node (lf 17249001657) (lf 134152767569976) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 8560181053094384680996) (lf 7158066364012550996100)) (node (lf 253979) (lf 864791188510081078) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 95669054717996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 108861046964236) (lf 14564384969) (lf 14564384969))) (node (node (lf 92919001325701) (lf 3424599) (lf 8781623057767711047736) (lf 92919001325701)) (node (lf 88859811120685952352403462) (lf 92368640737296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559197) (lf 117660629778496) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911371) (lf 878296495001272336) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538124849165) (lf 95667712540696) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430052551) (lf 140747891458070) (lf 14430052551) (lf 14430052551)) (node (lf 7449976913) (lf 1098975076168925206) (lf 7449976913) (lf 7449976913))) (node (node (lf 30238650343447) (lf 819744752982736926) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 117658213859356) (lf 3691421747) (lf 3691421747)) (node (lf 14966988999) (lf 1153002877594271752) (lf 14966988999) (lf 14966988999)) (node (lf 1108019664322756792) (lf 134153707094086) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 9076897052742051069988) (lf 10000375941)) (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 8265006130714777223212) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321375) (lf 9002749775282748817420) (lf 15101321375) (lf 15101321375))) (node (node (lf 2885804043) (lf 3490145) (lf 1153040265150922822) (lf 2885804043)) (node (lf 57727112241189) (lf 98965710602256) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228243487) (lf 891797947497889800) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 7305658332095684329492) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225023080250834952) (lf 878287699444989976) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8707709976289488486564) (lf 7896071238244798824472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745223) (lf 16375832692) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007157) (lf 135250937036836) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 878296496611885096) (lf 100615582834823) (lf 100615582834823)) (node (lf 64324987297813) (lf 7084333437505344225310) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 7231862342004387381256) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105537) (lf 130857453863016) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 7969876236634862157862) (lf 4764917767)) (node (lf 417827) (lf 14362894422) (lf 417827) (lf 417827)) (node (lf 12953526441) (lf 8265006131814288850990) (lf 12953526441) (lf 12953526441)) (node (lf 140752589668568) (lf 114358739402766) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 95118293049483) (lf 3457393) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318121824393) (lf 5829873772398985314328) (lf 97318121824393) (lf 97318121824393)) (node (lf 175926223011896) (lf 1098963530625744908) (lf 175926223011896) (lf 175926223011896)) (node (lf 9076870068535266164902) (lf 9076897043945958047764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 10939990040) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155303) (lf 8264852999531353325596) (lf 105015240155303) (lf 105015240155303)) (node (lf 110514274869385) (lf 108863463579718) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986896951) (lf 13288996934) (lf 7986896951) (lf 7986896951))) (node (node (lf 1253401) (lf 864785697394393132) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 8265006123018195828766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 7969822176946659196936) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 8781478931584518651940) (lf 1204357)) (node (lf 101715094446217) (lf 1008901980485607470) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957911) (lf 8264961092519480180776) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1153040260990173192) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 1108004267401068632) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 6641530507245635469328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1466523) (lf 7379562420672666271798) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 82473304375316) (lf 1990851) (lf 1990851))) (node (node (lf 9961448974183116652550) (lf 3506559) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8560118009301034107016) (lf 7379454317788934766616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 11953940559313576148996) (lf 1044920335634071572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941733) (lf 8560027923010472411158) (lf 1941733) (lf 1941733))) (node (node (lf 99516339658901) (lf 10940022812) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783057) (lf 7896017197248293535772) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560262138234951729288) (lf 1108016360619688046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17248985321) (lf 114362363281476) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 1153030367264423972) (lf 2483101701)) (node (lf 1269907) (lf 13087719478) (lf 1269907) (lf 1269907)) (node (lf 31339772813353) (lf 7379508371979579588652) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564270233) (lf 130851279847436) (lf 14564270233) (lf 14564270233))) (node (node (lf 110511187435657) (lf 3277145) (lf 7674737355146901635140) (lf 110511187435657)) (node (lf 127005875314855) (lf 6715389541134645952528) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548469) (lf 123158724870216) (lf 1548469) (lf 1548469)) (node (lf 15638241445) (lf 792723704303091732) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480967) (lf 819744752043212816) (lf 10671480967) (lf 10671480967)) (node (lf 11068532857727317475340) (lf 7084360455804573614104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15503909063) (lf 1441819) (lf 15503909063) (lf 15503909063)) (node (lf 202317522370640) (lf 1153040261929697302) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 47830836371475) (lf 900809546275553310) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 6641584558137745408030) (lf 12282388627) (lf 12282388627)) (node (lf 14966988943) (lf 91268592222216) (lf 14966988943) (lf 14966988943)) (node (lf 16443613373) (lf 127557308317776) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 1044931881714122790) (lf 13221666949)) (node (lf 1288063580369010702) (lf 963877535526600768) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 106115288719529) (lf 123156845821996) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843297) (lf 9002839847275296391180) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3195235) (lf 9076897081329353392216) (lf 11476787339)) (node (lf 31338833158153) (lf 100065222246416) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575599) (lf 1098963530357309448) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 828759098391986196) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 774708756306296856) (lf 114908697059465) (lf 114908697059465)) (node (lf 8707709976289488437388) (lf 8265042148516679974936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 2097307) (lf 57729796874309) (lf 57729796874309)) (node (lf 1675403390463279156) (lf 107763280150566) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118208171532435) (lf 878300894658461736) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740197) (lf 6715425577628246376478) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843409) (lf 792724803009429512) (lf 1843409) (lf 1843409)) (node (lf 3187075) (lf 135255768875116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 1153030367398641702) (lf 11208302727)) (node (lf 1466531) (lf 1008923970718318627) (lf 1466531) (lf 1466531)) (node (lf 516157) (lf 117659421818926) (lf 516157) (lf 516157)) (node (lf 942181) (lf 135249460641806) (lf 942181) (lf 942181))) (node (node (lf 95117487743109) (lf 3277173) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104447402121) (lf 6715317487938654404632) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728433) (lf 738675560569667598) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638257865) (lf 11812388886) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161191059) (lf 1008895936929988632) (lf 14161191059) (lf 14161191059)) (node (lf 131404458762415) (lf 8264898035527627112476) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906183) (lf 1044936279022436408) (lf 128107668906183) (lf 128107668906183)) (node (lf 13798700558169410289718) (lf 15839133804) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301641) (lf 13087637548) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 117658348077086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 7674728314962298044424) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260681) (lf 9076545771971115532324) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 7305793448880598712356) (lf 1204359)) (node (lf 828746454143238280) (lf 864790095440904244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669463) (lf 7896107275837910876200) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 6051171644292049518604) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79791760605869320014209030) (lf 3293509) (lf 140753864360052) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 8264843985735028801552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575925) (lf 109963377180726) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 11812372500) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365067) (lf 684626312694005776) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611234443) (lf 6641602569237720039448) (lf 11611234443) (lf 11611234443)) (node (lf 13490495621) (lf 10403102742) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 9076536757075279380502) (lf 1957999) (lf 1957999))) (node (node (lf 702645114753925252) (lf 963859940924637212) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751733905) (lf 100066027552796) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027366541) (lf 81372987424776) (lf 14027366541) (lf 14027366541)) (node (lf 16443580601) (lf 134153572876356) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 9002983975657512042532) (lf 4630618117)) (node (lf 10478164980977407000588) (lf 1008906383028650038) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 31339772715033) (lf 7084369473998944649260) (lf 31339772715033) (lf 31339772715033)) (node (lf 1558296054108602394) (lf 6125057699778824273932) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 8560226106682844512324) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 8264916043329066860560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564735) (lf 698136016694919176) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 7969732111551181389844) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 900827137522073616) (lf 1187857) (lf 1187857)) (node (lf 130304007577771) (lf 8264952076524132401176) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 13154607172) (lf 1646665) (lf 1646665)) (node (lf 7986913395) (lf 107763145932836) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 13087522846) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638579237) (lf 8264898036627138740254) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040648847) (lf 108860778528776) (lf 16040648847) (lf 16040648847)) (node (lf 17181802684) (lf 17181573200) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 7231952430489609371686) (lf 1006706695)) (node (lf 999886538786652302) (lf 13423108168) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12416639145) (lf 7896017207143898185774) (lf 12416639145) (lf 12416639145)) (node (lf 193520556802128) (lf 82472901722126) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 24740957888523) (lf 3211625) (lf 24740957888523) (lf 24740957888523)) (node (lf 10920724715757726105608) (lf 105562780467216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12819226783) (lf 10403020812) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 7231952420594004721684) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559501) (lf 810737553325326360) (lf 114910844559501) (lf 114910844559501)) (node (lf 11142112669538808283150) (lf 6198817663272125448220) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 891802896575283236) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662517) (lf 127554489745446) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 900812289283219496) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447573) (lf 8264952079822667284510) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206673) (lf 1153012773199069192) (lf 15101206673) (lf 15101206673)) (node (lf 3260675) (lf 17181818990) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1153040263003439142) (lf 13355835527)) (node (lf 55528894341157) (lf 6198790635077291409424) (lf 55528894341157) (lf 55528894341157)) (node (lf 516147) (lf 7379517383576880857140) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 7231862345302922264590) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11611021453) (lf 3277175) (lf 11611021453) (lf 11611021453)) (node (lf 101716168319113) (lf 8264843990133075312664) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151800) (lf 972862741193359374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638012073) (lf 118757322850326) (lf 15638012073) (lf 15638012073))) (node (node (lf 7748434236364146507923) (lf 878294296783290396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 94568469331996) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 1044942876092203076) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781943) (lf 2097328) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 1008900885470511148) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638441930791) (lf 7379472340983537303592) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748167) (lf 7674737322161552801800) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244301) (lf 891809494249029668) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p34795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1944323511b846a446c323450389ae140a8e3c39908de031a130c65504c1471648c8885890a225444251c3882647064898873920a21ca8a5c4df2295092e119824aa37f11bc27d51bd8c9e19b28ddc8f5114946e63a888df11eb242447a431f84ea0c7c017519f80ca467a8dbc403055946d63f987d78fae228c29451b380421a6a8d8c6d90a53142429451af86ee1caa8d6c50900e214aa3acc7591083210447bc8e711ed46ae1d8849aa35309cc373869aa34f44143f9460182f618042f551a5813620f641e91a392121fd28d0d10511b9467e28485290136467645189070fe5466e2878585233301342905197802220ec48387d4850f09a489c8286a32b130c27345178a0e145a8c9c9071145464679d8f75059e3d4a8c7c2690505463603a80bea31702142e151898a0e1a8c2ab8516907f1ffc41f51738c9a19b23a2c7450c8d45c61e386a500820a128afc6a30ab61bd28a8c449108e241c43b514f863a035c09e513582e6067a886c4dd221944c6736865c9f5708bc26581af04a93bf632f8e6d89d6238646788d11121141611a82608a070c741c78386834f1fac41941a18342005c0d34005801e001407242ff84e2012c36083e305fe0a72063c505090e140a062c0c70026031243dc07501891f6e3fa87d980221f6c3ec481f8cbe1f863e4844ba1d6231a17ac905103d003600680012269023e139841b05ea0b12046d1650fed002e030806300ca017c09f808f011602347d588e11cda3bec7b78f5900ba0dc48c28fa904e61f84362887b057e106c21184211f063504005800107520e942718329095a112c24d8879067a1f6c7a0883d1cbf1a94141487b80ba46147d4800b00020b941768f4110f63e0a3f0c05d230a3ea4139800b000244c416182c71f060b942128f411f621a9436487e091c3051c030805f11c23bf42d98e5ea26309cc8c448e1828e019402f88e1226239bc8a88fb8a263238402f85b30b6239d2470cfab028e0234045808f027e018c02f805d001600048988f711cde3d6c1b882730dda46148a482c31f6e106c17286c71f0a3d0c43dc6a50fc31bd446f88e10fb61f8441e887b0506112c19484e3074d44c6046808b011e018c02f805d229e44c48b9915f230a16cc738515f84e61bb41b88e710ae60bc48af9180a2630234047806300be45cc288805d0dda16cc67a913122e214f28c4c2ed08360b128afd15f058944c62b491311cd5461e21583b10349461613986e105e20b0a8c1c3b90935460628885730dbe14f28bfc3b1085145f602b81a2a2f745ac43c5179920e237245bc7e1116e18928bbc2330c8d45d60b981e8a2bf074c58b515b91ce21ea7d5c06100c6017c02e83f91f56457c72f8ef51dee0dc48a44fab87f2051c046808f00c6019402f805d001600047d28e6d1ede3d641b88273058e0afc36286e70dc20b947d68fa91e821a9489886f522b6237c3ed883d05060cc42ce8faaa2bf051c031805f22be3d6c8b9c5b31cc9457e1fc814700be01748a4915f1ee20dc4737515f80ba0fe48a486ed0a22018c02f917322be15a429e86510c1616cc67a8646a2e70fe402e82730dda0b148a4808d011e017c8a7837306e20bc473a91311ce1453e0a3806500be453a8b6c50f04e201640174811a2da1bd2004c009000220423f2c7e511f145c62d7916f8c16191a681cd030c8d45b68b588de902306344088624a2d7242441e51698bda1892422c05507d6068a3f4c7e91089036611c80d8a2cf0dbc1b4849aa26b189489a8518a2cb239c45b51638bae169a8a9c5b30b620e1a3f8c8390cbe1fc4469482fa2a620ba8b0c71f070d457e7358f6d06e23d5a8aec6eb0589456e7ca91491ead456613982c6a2af05cc0f151558bc219b28a9c90f118d45462dc85bf1f49453e7b88e670b663dba8a6c5d51ee1452e32a82350276098a8a4c2730dda0b1a8a3c4af0a01451638e85ac8fff23f43ff514389621402898c6c7226144ee119913aa2830634899c89d1027239c4094811a266204289fc909113144f637682c491632094464485b9216216a457c8d111611fae3f588aea1d308cc874513b895e092a89cc89f118a210a891c4ad224544de3129135913244ce48488b4a263003400086a30a2e44be37a912d9132242446f50e9897a092a486c39321d123be47787368e370c741c1428d863a1c6c146834e91df243448788e88fdb1fb447750e988da13ea231c46321d144ae2189129892a0e2a893c1030495449613a82770935448e18e8352a24312ec38e87c0a23f0b3c7a7511d911620964858824a23705ec1305119911621ae485886aa22f144c32351158762444e18e84b30935444625a81970491443e1258247096a068a886c23503960982885c3070751442635f8520a20f20ec882c907108d440e87384eca203246427388938fe2224a46ac7d711aa19fa87fd0fb0f9143f605281cf044d43ee48a886591e22192430c90f10c143e60b9802ea1ef08d413150f5845e1314275825721e72224878c90f105d43be48b883791a220da876c80521d7243c48650e9895613ea873c90d121e2222872c233020e12e41254807894608b427580e11122090c3f7c7ef105513be11680e10486052c412890b100d0926119824889db13bc23b84eca1c708b432484a30481438611784c504a9437e21e84c109d9437638684990c8d) (ReplayFast.packedGroup 6 0x2254405488191a222020b8c8d102e1221e46888ce9043234441047e7910e1f9a3fdc8870ff51f8e46287e29173231445c48ab918a22aa42bc8f110ad2026478880890db24144364855920a215243fc90b10fd1f7e48587de9107243c441486f921e21ba45fc8e711fd1ff648487fc8fab241c3ea467f91b619fa45ec8d90cfd18fe461863e910722f431f4881918218fa43fc8bf0c7d12164418484901b220424247df90fe12120b8c80d02e100463ef80108fbb1f7400847d58faa00423f1c7e300211f9e3f3801086d701ac1b5430b843a0c2a910c071244148c62a89230858f09cc16351d784e2475a141c6a9050518062898600a36301c48d8517185b245c20bfc23702fd0c9e13a8326858709cc16142c184e60b02123c233048d0936119824c853f09c414f429d84e20a7214cc27105310a6e138829a857f09cc15f453d8a2214f21ddc277077517ae28985ea852f09c414b425f846a097a132c23504c9097611a825c884b0204212460d8dd21832047c081011d0cfe13a833ea30b01f48c25149810a452295ac6cd25354ace03580711cf54ac624a8491085114963658509240e149243dc2ef02aa21ea957c1c3005d4ab618292ab82b602f208fc11f005d4a6e2ad929aa5530bcc89e42ad8d9a09ac8ae82ac86af01dc13982ef06e20b0a1a8c35109160d5a953c18104454a96182815501794a8e2ad8518a54305549095203808614628bcc6c922ba480a423c6cb108e45e48ed511589b64452415c82b090a2344441523d877a068a428c88710a1228e169923c908f09ac284884711460ab429583f90bda07a247ec4150935200e47e880302294a7e0268585085d4a76271844ca537010c8af9299a25a14628f7c2d323dd4a5e169809f22bb468437a442584e610948ae52958fb22292949c6510c254a461ac8116883b09cc20e86eb05814a3e32a85c0858b09cc16282c3082a459a914c2732451146628386a30a314a36176913c91cb018c37a88e524f94a2e88e84e4a4f3142493c52898e8a191c0bd85eaa50f0d241d5528582ee191a941c26b055948f613586cd24790cfe384833ea43b09ac1b5835d243946d636591b4a503050404d527f8d9614a289ec273227949f601a81ff013949ee099802ea4f317d4295513d883644f293bc6a123b548a63759228a4eb44b48ed48e591ca1fea939c16f03ea06fa931c21724c547d604191f4a4e316f4323460d8a22020c306853ca3db01b48f6526f86121c02936c00f022d49ae3558756a4d3093c0f252678806454404f4801920e2002932c21924c70124061521f8d6a487a930c0c9022d21f6487887d0909497e0b781f50086063292ec1ff0c49496e920836aa4b3495c04c52458bea491292bc7fb110e22b4293c5090a4d491628482d10db2491492ac4012441226628382011131494e2838898a4a3086402480bea43301c490c9220a49f09cc89e524d8c62088a925c7810859240610580c2916b012405e48998086189445a88b91212231444c89010a3219dc3bb523b80e248ea90cd21910a122ee3f28756903705bc0df86251036221c45d52498f16031a923c7810c2914862878520a48b482c29552438a52490608b91f7114d46de44c890900e246da91fc04302de14640df8897102b241c40a46798cf219d491ec401055948b6455922d0eed48ee90b920b013d486e032921b0139027e135809e84c309848e5523982de06fa8fac6df0a2215dc8fa518586e2461291bc5e90c2548d6346868f005d48ce284840d24024884905d20b11550dae3688528867f0dac19f80d7064d48c60329216a45f15b438048d79212235c33f522d918a240244fc27305891f963f2889ea457468c04c51b7914a46c2050d21b0131027e36b91b68003027c00080a0a45310741625175841a45d290fc50f243d489e192849aa347468c44c5225848a0692911c0392331487e02b921ea44309ac36c82ac811f1b84047521f8b06148290ec8ab24160aaa90dc7fb2433221c45691b0a42f142436a85f30a5548561b99184a427087418280c4a4231cfc3bb520f91c61bd28f7c401079645448f7520da27e2292905c8c5109d1f5e3eb88968d231a4439552098d3e1bd2903c6f5232623721a3c347048a47528ccc5070d56146230bc5110ade466230ac6150c82185a3a1c7430d7e1a6a902c6bf233544262879108a40710348f752018daa17e429551ffa3b601948fec8e323f702743fcc8c50ff110be1098075018510b6216848f085d45c61349170a3df09ac8f751f9909647de47e8802a3eb181c29e51f3802e004c0f151f184d60b4415591a7013947be366806d055947b6135816f03e6100415681bf109a2066473881886170c2c2c780c487ef177c8b943f387ee12241f951eb845e134c3e390ef04a947a6328852f0c1d44f6042913ca3cf193433841eb83d63a840ff8f8683d707f41018ea683cf07ac00f81e69b93367c6e483cf1b6947961388051052d478e2629130a3c347847538f8703e63bfa8f0d1e11d4207ec74b51e1840207d477c51df82e606728eec02501e2443a42fc8f110bd476e36586f4a3b30c6c1b251d78d860a7a8eac0d30211098e24684870c9e098a8e9c131005d0b1e26e84df058d474626d8426a39f05cc0f250ffa1fe0d92472c88711c90a0e134803d06620a0a8e6c1730345472e069813ca393)) (q (ReplayFast.packedGroup 6 0x484690092f4a21f4c440074f1b8d421bd25aac03f23112b962069210801f398c79d8f39221e028c572800f25d20c247a0806b018a056c09f86d92362229445388ad227e47dc4288f1b16aa171496c86db11a21a0c5f983f9055e0d643954bf3a57e2fcc0d78ca0a57f06cc0d88be296ab2d542fc85f51e9e1e447a24f1b9c4a032c08b835d1e36234434e86b51e223c7e01f8516838306cc295400f9cc6443c572800f1e1a028c9709191257d003e79c910f01462b9478f92e1018a04fc97292bf02b63d0497580672362229c45491f710324b3497981150236003c06582a303824bdc2fc87951ca14bce5728f43236222a445f88a525721424033910f1e8e06bc0d88e2725e64bec0248f3f22123d347a8878f24223d3a975cb550bf217d49848f4f0f2a3d12972d10f1de54b8679d8f1f15ca443c18282c91de63d0479c93071e794afe95f930b162e307c0d88bbaa59b3d1c9818f3ca57f2c5c60f81b318214a9624384308fbb1f7408b4ae5a54a2b9479d8f4325ca4c0295cc6cd0db240ba952cf4325722b9603c91ff0a7a1a045728f4323364bf265ccf170e623c6a572cf43254a01e48ff92cc81472b9410e8219257e4b84051910f19723d043ce83f31de63a6c7a692eb07963cf2975cc8d0bf21e447a74cb9808e4bac65c807701824c461778f3aa5d70874975530f895e0922986c4d904b92b9688792e1257e2b940518cb982b63cea572cf4322e62b9497885d319714c2679e8f3908024c22985c4dd04b94c2679e8f471e720b4c36680692506213c45591b11e814c1e2009218a5ff403475c90132536404295fc079259e47fc95f52e19e864b8497f93011e854c1617b80770181028e05185a6a6070b4c79c53019e82150479f52ff80f247fc97ecf3f0aae3d1a3eed1f70fb94bee01f86cb2312483429547d7807e462436587d6a5df0bbc03b9244a5bf1b2c035803f0fae462278fc079259e4afa787cf171e1e3c4478f8f0b0d4601a448252bfa57e3d0a051c0a31cc5059e230842c81474b8405186b525d24b7c10c821d240a3d0c96985c511a2059c97d52df81461ad49708f4325a64ba488785c511a2059c57240a3a5c2443c96f92ef0432087490285c51de63d0c96981ef25f602d40518167248a3d1c74d8f3d1e9a47bc79c52fb87e62b3479e8e9b07963d3297bce250bea391a977d2df25de085c97b52f98c9e097a97bcf4325a64b848878ae5016a028c0b385c525ee491479c52f79e8214248d888a525e701a41358e9b1c4e3bcc0b7803b01961f62977cf4325a64b7c97092ef00ee4bcc05a92f5a4aa059a979d10f15cb2b94978cf411e8a17d477952efa5be4b8488792eb9e723cf497592ef05a63d1a977d2191e814bb635d85aaa5d7100477952df809a01e496f52e980f247fa970c04d25c21ad429052e78db61712972c6b525c723442e252e19e864b8403c92b8a5c33d0c95c804d25bf14f496ec6810a4144ae26d912aa5b3195412f52d58802100c78f52c18fc6213a887d10f25b148ce3588700a21f48cc887804725aa3d0a919c075258247fc887804d002e3d0c919821303ca07a426e90f70c9e18e296dc7d5112d4b6603a910f25af005c90e52d581562b8c969ce630286389a960d10f002e01d490e807525a6084410992c11e794b4e03a910f002e02bc90e484b80d204548fb884b25064884366902ea5a3200c42552cf8dca14f2887d10f00ea3cf410880c3060a3cea966cf470ac23d12965c2ab23f2046a963d20b2441443e03a8f43221e030c217820b258247fc2e292a50db61c0474d84330d660fcc7a683cb19154b067a28f431e8e4b042e28f41258e4b269228f3aa58f1b2c2b092b31e7214a4961c2d32476464c7a788dd11b23d443c28f4ca21f443c1848f3aa56f00ec28a510fa56e01d47a1910f042602fc9618f3b00ea0bbc0ad8e63243a3d0479c8e2700d605b40b9850904d646c40658e9b114a4b1601d87d8a21f4adc16480751e864b0c8878f451cc63d1c90e8f4100d61b2c0b985291d36464c10088dd16aa23642f98f4d1e9e1e147a8510fa5860b241058f451cc63d1c7a08e9b00d61b2c94d910f1e7d4b0e03a92c18a7a1b9495fd2ad1e8d4af60b9921ca56f3d0c95b8f3aa57719042e152b99e8e152c7a052b780ea0c247a3854b1e8214f437292ad8e623d2a952cf450a923d0294bc0e9005d4a2632790f6a25f00fc351912f231149de08b91f9055549562e2924586e648fe37382c2a46748cc8168541204148ce2aa8549203d00464098010a43b07940f484dd2407195487b52018dda14f28ffc6df0a7947c608987d8a21f1b2c294919311ba476c34e85209cbf07d491f490fa22e4a2240dc1f510350b1617682c49217018c8f849098aa647fa483c233221d13be25484ee920b1b3494b48ff8da24872478c0712489239e02392ac91b701cc95248d98a9e49da468c6db24dd19e60368678868f054c1a347438a1e1d0a467c071246523162849200918701c492a48c184d2397a120c22d0481095e1178256850309a4140428584d20a12121c22d048508f6116823c847f08b411f45158a0e145228dc5070a350966117825884ab08bc12a4253845e094a157c26b055d0a9e13582a68a57142429542ab84d60aaa154c26b05510a361c6828c8a5b142429648958ab6480a41cc895107120b644a882c9017) (ReplayFast.packedGroup 6 0x3c2b78f3e8317011c9554005800a3d1a04fc04301961b8a002c09f000902ce92f818b0c4e18942538649048617c444188228153135c27f409f85a63cf2002c00f0ade01e42bc853f1e86001404f88e7015240e4810912f1c8d02a603c88e701523cfc0598f468dc7141c0b787d50dc502ce366915f11be44fc5aa8e25100639443c78e52815301e4473806904d63cfc28380a91c92050c065803f01661b8e44b8514816720043ea811502da49a2054c6cd0d46457c94d82ad11be0fe489f91750dc5027e007856f0af2085c0598f44800b003c2bc8f451e86003c29f856f00d215e405180a9013e0014374815b1e8e1b3448f88df11ba44fc8829283119e2d5471284011c81233e788840120191ba6002809f00f201a405e80491e8e1b3437491a1123d001603c809f000a056c95e8f470d9a247c46f913f1e7e4a6c371cb551c45027e04f8f0f085a1b8c806901b2026200e35191788dc74b540fd8b14813f01e4034826b000a056c95e8803221e1b8c4aa9023208a392490e809f019600fc0b692c08dc71b340348803221e255490e816d0dc64b4494d84031d891b8e034826b20523aec721809f019600ec960400580d201e405e8017008e01240f281e9049e0fe496692d1000a39240a18a7e8153003c034856f014614fc05486e31e8e1b3448f88dd220a3cf44518ef28dd31b3440188a31e224a6c74c46e3841602ce7a386cd1e7e4a6c74d40a980d215bc29f80a92036411481486cd25a24a6c96a820b1d8902a62b7853f01523c3c216840d0bee3052054c6d700d215bc2bc853f04164bfc2018f3f25a23d1a051c00f0dfe028c80180a3061e003c05482c90a7e1b8c7f38fff119e02ca371c2c90a7e15bc79c8ffd0d4645e4059d0090f1e402a054c0a3001e0c3c164853f01523f9c3668fff2362464c46e86f524121a84802900b0f66401a054c0a9017602cc164853f0af215bc3718e611cf63a0c73f86cd253639740b9917508a2068a371c2c91e7240047fe86cd00d21a8c94d82ad07f23c348ba8eb681473d1c05183050592003c29f86e31cf639f403686cd1146100442788ab055a14fc35086a31d1239fc902856f1d0649e474046e38146003c79c8305123632e4182900d0d46356c3668067059214fc37a82ad22f223741fc901b220a464c15591b106ba403c80b86e90dc532e6366806701760b2429f88a30802213c88288ab11ba46c471f8cb90af24b4480f4e3f835207ec8af891f085a40a42fb8b4699734b44810491f8dea1a8435190270f0a40aa48dc305059214fc2b785851236403c80888cf2362406c8c988dd11b240643c2901c92371b34200891a8147028c7314783a36e2d523a4d1932361028e164800f0a7e3d0c0518f171e161b343a48f132362464c46e87830e863c423c1c53f0b0a3c5446c92091e3a3c643d98f208e933c5c7858069060a3484164853f0ade3c3c78886e925a20fe465c86e38b76191c3a487828147003c05480bb059214fc37180a31c7e0b2448f8fed1fd601ac722c6cb0a521a8c903491fa57201a4164891f03d20fe47229282923f01a4164823702f6391494183f9123e079a722c84f220a22ac46e91b1203e1d0e35186f481471b8c051800f015202ec164853f0e8638fe6b1902f1fe248641fc81e903ce05ec48fc6550c8d1d0e1828f430e86168c39990148e871614164853f0e863fb47f7806b0d9614a48c988dd11b248247fa8ff30f663fe23a1c5851e864ae448f85a30e85246e03482ad2506246c350884f115646c481987b3206d247e164853f0b46246c2018f412362464c46e920911b2412482387852095246e03482ad25061a7c4279031115646c2371c00f015202ec29f85790ade1b8a401d0130d9a4bfa371c2c91e8e3ce403486e320424b441fc81e903ce05ec32a8d610c8d1d0e399903a8dc71b340348f3f25a24a6c1fc81e902e63a6a051c305001e02a405d82c90a7e3d0c051874312361b8c42588031fda4b7c7f5480384d6060c4018507203d212e7228e3f1c8646c4351919311ba476a401c0cb00d24ae40c1901f007e4afa371c53f059202ec3a180a9017202cc2c2884b0dc608044018e451c7e388c0b992112431200e0a180cb123e3fb475a806b0d9614a48e788a7049e200a48fc1831e81246e8078fe903063902425d02d1fde060c7234743a05e3fc40c18e488dc7212c7228e3f00d648ec36591b111fe486472891931c9a0fe437188dd03d22364904802b1c9e392c38387429097050c48f8a8d12363fdc03492b9109605cc0f483f9250621348ad923d08913fde7f6806b0be61b2c2948ff723263fe446e878511b23fd2425c0cb00d24ae40c18ebd0076212c1fc840303d240d40b687e311c61bd435090370f0a40ca425c03b257201a40658143250621243ec816d03ca093c425418380d2032c0a191b12432229c1fc91f703ce093c08a40a3860a003c05480bb01723d0c2bc80a2800b00149708fe920264ad475c40058a0e3fbc75f8e47207209ac034803b0286032c5aa889711361f543ff818300094b861008eb51c463b04897c6cd225d4b4635182aca59b408c7f58e4300d21b34941814301964b4295fcb55112e44143ea928302da48461fc81e88147028c95e910f9d363cf41008f4481474b4c545400f801e01dc051910f018a030c02392108faf404c72087d72019))) (q (q (ReplayFast.packedGroup 6 0x469e1de8284a3431b348af512f809e44bc0d29125252d463643e8859067145ee01a855d0a2d19f6028829a837b1fcc40a91050fea09ac74c840102de19f415391f103790a061e38280a05b1b0c8165179907a0a12180c0550601200e3578802a2eb194c87b47478e8e0eea897c04f2449397636180591cb9443e040841b113d442e02a83e7052e12e48ef504b80aa1b041f5829ca09300d40fe8908a08f1c2c1935045807202727fec3711ff940ee019805f250140de0b983e1034540c6303856b240140be17c83e3053940b602c85208c07180c815c5ff0c8d409627c9024a0531fe4907502786ba1f5a812c2ed0755408e02c8e60a037015c8844e6185d63982180c3010d6e405e1f0829ca02b0f243568284a0271abc28b50078da2401a806c57f0e01401e0198147233d401636f8700a0070ec42154ffd82b20e927fcc2851fef45ec2244ff582e614127f9c6d305553fc63a487f29fdb10b42008c109fd71b4c031814506ba026c7a6d1a705553d260af83aa9e7f032c1ae81169e4302047304f1d9e320b14340829d05360f5c19e91670936106415f4f1986820f7414b4f178dda0b0a78ac33d09353c4e1ba84f122153c4601981411e1f017c1b58f0da33a0262785c07701853bce109918c9d83010c1e382849d77163c0258303085d3a66036840125053a36360829c95cb2b9446f400f801e0302745c3b109b610aa744c1c702fd3a1e03a821101853a16181804b00ee3982740c6b7053539fe02286af0a2e0f1c45087e9050939f63a4883a9cf744e428b4e618dc21adc72ec89f05860a7488a829a9ca71b0c14e4e51a38a1f12727c04d0b020302726c6c30535392e97785c49c930d0c14d4e4783ea390e31185f5116f22dc4544e3f82de032c01d8e3e9c8301d410880bc9c7f142494a86229c4b012c14b4e238d9a387e8b886a510210046021850702de004492f4d318fce22b42964cb98ca2171a60ac07705de02f258ac6510c1d2b968b5828495b301e42bd80c092ab195428248e7809a161c06048cf896a0922451c6a50de9220e45588e310971b343a14803808a48f414247d78d9a0b5415544138fbe21c4209478380c60b5493e470980861452371c6a324ea2d5208fc173023e473a1bfc37f247d06f60b781f30379188e037927883071d7434d416d8e7e46643bb88bf113902b638480ac8237197443f88c8823305cc8be4115864a1a6a06ac6410b8d001e08d80070231034632185c2816748341b5400f8c6e02f2002c00f0a46001405980d100ee495479d40d185ee3d1a059cf43000a02cc398807725923d2a059d311000902b606a8326801f3cec0078005262202b47a1800500ee491495640ad9e8215ec7a340a389b21402002cf3b1cc63ce400280a301a2003c2c78f451e86003c13580690a7e46c44549165022a1b8c45287fd227e14242bd858f0c4602cc056815b1c4e060c065803f01ca1f6411d816d033d188e969818b00ea4bc42e986228167003c08a86e30db215ec2c780b3119e3bcc9788f3d03f62a32371c53f0b1e3d148d888a922ca229489f81ef0dc6082c77986e98bea1892371ce9b1ea2010c8cc87971e99060e74d92b71c4d04562c38f3e816701d40594113877a11d2068c00f000a15ec7a040058146003c7a180050dc6034473d8e851d063a0495c92b30b0a39fc29f86370226056c3c18e1e82271a8c8db8b551c3e044c46e9105232614ac0c580751cc2228c2fc8e7d0f2a3a2a089c73323b63a1c16983491d1a246c73e40d18dc60014051800f1e86200c2c88f390a7e3d040c18113027e4b4c7a387331e920d2406883aa822714fc95c85092362229445688a723ee044c7a3853f2362229c8fb88a5227e01a495c87330dd2056c3eb811b022a0d640019189204a0d241d247d782b614fc8d8821d115a214403487d71de606c40d78ad9055e116c44147d7951a1e5477985f91e9d1ba68d888a5227e3cfc5aa86e882270874428806904d601d40c592d311ce044c08a80cb0dd31e9c7294113a27e01a4135824f03ca079c8e7816d07f20abc08987d90dd2390c0218e228dd32d5401d8eba8307060c7a391b1115a214495c8f3d00d21ba44518f10830746c445391f7115a1424034826b00ea084c0c592d30fae239c16981831095247e27c83a8923713e41d546e98d460b4c37a88df11ba44fc3748b5500ea084c0c5884a900716147a246e39cc63ce400280a32572200c37148e780ea062c72480cb022a093c0f291cf02da3b0401d87e691070d641d448039e86003c29f88031106233e30c800f0a7e3d049788ef323623d4445488bf0f1e1e6c7a78ae51e99220e03a818b25a63d0428491b1114a229c8fb806904d6389c0658115049e07948e7816d258a3a6a40cc48b0495200e0078211042e01a430c853f1e823a6c9788ef3236222a440c9273081a3d3c3c78f508dc73d1c00286e28dd301a48829193114646c478946e3801e14fc7a08f3d258646c2002cf39000a398a2f8c41703d1027e03688a2800b003c2bc80a3000a3d1403c8f430be2027c47392d31e8e01a471380cb16aa00fc44b889b10021ffc08b80e706b20ca41d180d189f23d42059d2d70179027e0078211042e3d1c034826b03de141c29f809f01b63bcc6988e9b008622540b78897113a1f54409916501a202ca04fc53f1de6389c04f8e9a8be3) (ReplayFast.packedGroup 6 0x338c6b88d6f1c7e343a685c6450c8606a43088d0b1abe508c6b082cf1b15357e6c282cf1abd342e68b82cf1a1535a61a293609a1b191432181a90c2235ac6b48d0d284717d40fa8b58a05f1b0481754218d6e0bf4380541f907a45c2a0ed107231d14a62a38528a837013c08454198c86461490a85c882bb057402380c0a82f08dc11c8273010a00baa0ad2450b8d46968d2918ea827190c11c8235027a0de42e0541185ba07dc000540b86e201f4922940aa81f0b3404d540d86ba1b4c93b540b8c863c5c2e05409a1e613a2a03c55f0ace35f278bc0851e2d500e44584e4a7e7217c44750078a9a401a9f7c02100461b6c9f751a98e0e1b9c24984970d624fcc8d4877b085523c62a888f09b0707e42fa92a29af735eca0185450ab6360a6bdcd7b1afe153c6be5403a8063612a02c6850d0e00ba9e8d3d11a7d500e2a18d8aa8031f3c28053ff8a2217029f8c46103a64fc29fec57b0e014fee38386db0e554fe611b82390a1e013401753ed846e08e4670916d27d934a60478d288a2b44fc28a53f78eba1ef29fac75d0e994fce13993eea7e31e0421553ef8d62125c32287070d361e7c3c9874ca7db00cc01c8ce6907f20fc07353c9891a125c95993c900aa0fc29f5c7a50f3e1ef29f4d3e90aa2151c6be53e99af615746c14ce1806e00cc670539180aa4e429f3c78b0f0e1ef29f2c187175d490e03592428a57019429553e3846e08cc02a819ea7c30fac0d253df8e0e46a29eec2370466067a9edc6c90de94f5e03282d727ad4f6616893d7840602729eac3c90806286291ac237047248d29e9c79d0f461ef29e7d3cf05054f466a085451a8d4f3e42187f924794f3628b91a3013535766ae8059009a331a6aecccd0096357291cc5ed07f201840f89238a7971b8416146058c0a10aa9e4c23704720a6c1388685005d4f1e26284e8a78b1b2c8cf53c38f2e1f0245bc5f3116e485a9e0c6ed1cbb021472e43e387c60a629dfc64925bd0776874804f2711075e0eb81dd005d4ef6116864910fd4e461f593908ed30c8c1c347618ec21da434d53bb89ba194c0ef8504a77313740e5825ca76f194c0e6825ea76b194c0e68504a76713740ed825ca76319249cd53af8c924e6c9d6c8b10cb94eae324939b1162197a9d4c82f0cc1202e330814b1016234a9d3c095029d4e9635f901b0a424e8e081824ca743095c19dc82f0cb90cde19d847b066d4e7e87590f109a64d9412b871f021617229cec6510b914e6e25480e104854e6685f8e0d0a8e4322336c4bd0f79192e325862b0cd94e5e387934aa72b089c3c6842ca72712849a753918d820a7a0b3c1cf0576059a1c4c6510a7217221c2c38909220e129c7c651038e18c4309538d856210b29c5c0fd21d14e2625e824890bb036c42e5387897a43a42d087bea70b03f412353838dd60b029c0c70f26e54dfe2f4817ea6fb031c9bdc4d707494de623893778f9e13fa486c4d712194dd625887d125594dce25887bea6e31c3c97dc4b125f54dbe3e8866ea6db01f415f536b86360a8c1b05369a49e17129b3c72526cb134c3e4536389ae0e5c27d53618d7a0a6a231c4d708c51a463458690a6bf106c0409156a2c3042c8b0535d90fa216419a535b8eca0fba433c86706c92176252885ca59311bc964485d875e10dc13d83d110ba0cea84dd00b21364d6635e829890cf20dc4335357895e4baa9aac6c10d7a1f029a9c0fd22754d461c98500a5a712c43e792d288c70e5c231534f86360ce29a5c4bd0f7d139e250934b1116139c240847f06720f5442ec86d10b94d2e42d886b26954d3606d90e88a7714ec2e2534b8672120c1ea53498f9a4d1e3b287bca68b1c3c3e05343857647429a0c7e311794cfe26387c6a67b11048ca533b88e24c82457c8af0bf94ce622b84fa81ef12b4991931a81d703dc07543f78c6a0fda99bc44109cd4cd639287c881d703ac017533382460362998c3b107e14cbe35d8520a65b1dac0d4842ca65718d4994c7cd260521ce4398832a64f1b9c16053258d7a0a72991d0e906921efa990c7cf018d4c7e0cb83f085130a2498f87b3069d4c7e14483eea5a312b41c792d0a63b03ec87444118546104298dc471018d4c66325862d0cdd4c5e0c083f2a62b18b48b9531380fa00ba988c72511dd4c263e993078c6a4c0e326866ea60319342ef8670a5ff219443a52fd81fe0d4a97dc7d30f7d23be47787c8a5ef1f4c28052f5875e0a8c406886506c14bce3ba83af1ca14bae26a92eaa5e3135425892eb88b613fa974c4b125a54b9626987c725c343bc12b52df830e0902440c881122d4b5e325862b0cdd4b4e1cb92d189ae1402966c7750f8d11b623692c9873e031a962c129070d22be4578916a5871b0414c52bf80aa0a5a95cc1a9256f1dac21552b585620e02959c6b705314ab626a845909fd4aae4048834a547018c2a886d9013a467429552958416473a89bc201008644dc28b52818d6e49e6025829aa4eb49cc2bd81d3018549ce2bd92e8a45f1ad49175269a02a0f247fb5139808a405489c9198a4ab013c8bb81a4a1f301ec87c523f8db20aaa91dc6a5006e1fd43f9916b220a230414287d7094a0c6c91d523d813a002c000523b8d9a018c3eb9283075e13241b288651019489635b8700a42300d493e91a32545483e09f919e86ff01f41bf52078ff2238c8f8c6cd0de9)) (q (ReplayFast.packedGroup 6 0x9e435e8d69068a01541f1801300620a641de8011011a35746698cd11982335c351855b0a2e2274409916511ee497c9358cc30e7e336420f81e303da07bc8b4408d9a8e0b5469a40119a9233dc35e82c9068a0a641de8ce507c615dc6b4805900aa00c4009805104f2001432186451a22056491486130faa22ec0088d0119fe33cc6828cfd280e023491148bb9a4e348c6838d251a5a34ac351917b0e7e22ea008c05f0022362c6be8ce91a2a363ca03814103e209469159222802300442fb8d951b02346c351917b011b44cc92f4011845608cc11a801104da09bc4fc899d138212a4128935c8023023468d801119e1023602f8235011a345c68c8d1319ba501c364922302da141c06588a117ee06d43f3408d802233ac6778ce7280e488c39f87e4802307e402f8141019600446bf940724ba023404c47d58c86191430980311aba33446608cbd198632fc66c850724be05bc06580670bee203c53487d499ef33dca024159a81601f40ac4cf7800a35b467d8d0d002601f467b8d21027e050451d8cea9a430b242bb8ce5000a35b46888d2119f6362c68680851b0a17d42a88d63006e07e403092589a1b0b242bb8ce5000a35b46888d2119f6358c01b8d8b03f201843218645245236543098d0d1ab61fcc04c853f0aa248046c24d5b8bee07e403082c92326200440a92311b0a3c5c927835906e20fe467b926d037d34360028d6d19f604fc6868cf70282051467585a11b11344611b86430c8a08d40408425083644f430781ec82b305646864cfb85b634ca672c00519ca33ec6b8936099f7332c6bd8cd299cb00148028577059235a41a2805500a2004c0188059248a356c7fe8cc5000a40141648cfb1b26017c6728d8b1aee33ac6bf855d0406032c0a080991e1e1fcc6c2880125223c5a672c05f280e0b746888ce51ae635d40ff8895028248aa6add0050592004c9228d6a8aef0014164848d092e356c6b385770d7a35a41a2805505320fc43ce90052816462a802d00519a633241698ccaa317356c2bb82c91ad2004c32194149b2735e416e8d9299f7340416e8cfa8aef359c6ad80050592190c6ac940b2316332c6bd857719a5462e6ad82c9000a359c6ac940b0c86462c2bb9360a317356c16480051ace3564a0586431ae215de68785770b8535666ac8cc719920b2c6654d679ab600146b392350f52462a91ac2c9091a1af41a283e312361ef28c5c2c90c8635b4a0594150c86462c6b64a3b846608e451d4d678592359c0098d691ab6001432187a91ada021403e85c29acf356c00282c9091a359c91a8d69068a01441f187bd09f2494e1d1812d02c548d63d482c9000a35b49228d5b1ad7190ca0585c69acf356c35d8d671ad535b66b6923519a5359e07c85a69ab7494c2ee8d67280a494c0af82c91ab61af41a293f90f521e749e453f985920a641de8239046e45b49f68d3f1a8e0b5416e855f1a6a34f491483e31aa6353c39f91990fcb1f949354d5ba80a4fe4a0282c91ab5359ea0282c9002635a46b34d5b8f52356a67bcd0105b633da690cd2705b63482a02c0051989494e0028cc50592501435e8d69068a015414c83ab08ca123424b83f10f3a34f416e8d46a00b401492954058592359e9fc87a90b12356e6878d599ab60b5c1688d589ab7359c1668d5aa7f334cc16d8d46a6c335dc16d8d5a9ae30b746b84d6da6c235b41668d62a6c30b5416d8d58a4a735dc16a8d66a46b33241678cc6a00b0b741688d6c9af70b6416e8cc69ae3334c16b8d629adf074c1114d0f8dc248ca686c239046a0dc409e4ce3841602f251dc3490211206e35e834b0535001669c8d0f000a01d41648237046a206c13984250dc24bbc9fc8d53113e48cc6a68d3f0d9e0fe429f858f0af634346a28d4103ca4a542f981ef24a63422002cd0f1a7228ec00282c919c6206e40d8d3499c735bc0248237091a08cc249849700ee1b8444f842b0f0e0fbc0d24a3b800a0b2424984971a1e347c40d8d3500ee1b8444f842b24661e442bd822319c5206e0028d3d05920b2c40d4a39846e08e451c8a3b005d357e6af82d905a635626afcd5b059e359a687c005059234f46a382d9103734cc6b78d38800b0b243218645000a07bc10e82111ae2343c139922927f2184c6af881b240235ec68f8d411a8a354c03788b6903709cc108821d042e08dc11c853f016248d4017889f0a220fe468f8d411a1201bc6a285f51035357e3708461113d343e6af8d0e9ae301cc03b80791ae2343e1648d391a1e35bc6994d718c8635c2002c0051a7135c69f785c89abf12349f54005859235bc0028237046a347c03a81e503c6107c20d8d331abe343a6b7c04b1ad1357e32186451a1a33e43d4860e9a1b190c322857b0b1e183a002c005008e34e4024804d0592169c0b080c50b1615d46714cf98d624012671c6430c8a06a43088d4119f235120c5c76507e900160d482c919c6343469c88db1abe030c0c580050b4d35ae11b82392809001632186450b0e16149fc856f0c2209cc68780049ac308dc11c86930d2a00ba6afc0791a72236c67180d09a1f34d41678d469a1b0b246b48d3899c7338c0b08d389a171e943de4cf9a8463422671c1a90592190c32280c5017a14fc2c5858d0aea017403980770c224f746868d0b0d7a35a414d834b19c6345c6c294231b15338e13586cd19f2) (q (ReplayFast.packedGroup 6 0x1044241835ea6c31cfc3f2535f81020b0a9aec193033600ba99ad11d09d54c8e0e58264a63f43cc2755313a1e6095a988c4c3098a2f527fec62f1ff94c2e1f883ef27c6126a976d10505512d765ae81bb161d4b7e24a848b07dd4b36097802ea56b2d2465481b117cd1d361da874c8fcb1f946b152b387de0fc494ac0550535280e4ff8a030d352086103882111214a46623843d16514a061d9802ea4db064c0174115a24a045424d525f95fe3eac5b7525b898a13045f3523f80a23a0291ed11d09d948d67339231983631bc64e936d245f0a8c7a9522b9c563dc40a18e66a453051c7155223876a126a908c11104ad482ea048faaa403464c1b551fb89660f5c78a51ef9f7e168412551e9849616847b851dd80ee0afa8ebc3ab1efd46ce8839282a35317542d551a18972041c1a9518b911213928c0c89309d545ee26e849aa2d306a4111513d86421c32724c0511c9144ce0dd8254a24f14cc2e25031888e13b2813c69b200a0af4214501386a20d5418e83a8a01b09e419b50058ef61dfc34d4ffd8a5e18520dec06d03793c8626893109e3b0b9c78e4ccb8082332a632c58d18c928ee36c8a3a9e3301a4a064f0d80c64f62760c55127ad393601e93ce9c8b156c9084d9780d6496a371c54b0dc536561758f209b2715147224d8f802a47726c6c4d12669362e35093da93831ab44e0452980ca14a26c4c5e9271d361e25893789b0b12d498f4d8189764c8a6bfc4a725bd35f6019923c9af70b4c8d047838ace1e0a140c041050135e635a900c9aef018c8134d75807a404a2f8c0430a2d08c60bc85f082e308c40b84d7383e647ba6b8c4cd259934563268d1499cb12dc6724cc780f2331a6b6c0452025343e1788d0e9ad701c491f4d678dbe48ba6b2c55d2445358e02191989abb08349af4d5b80ea4a526acc2f91e3135260419030868f013c1a348c580de23126a2c4d925113326119912684cb1954132434b8d7a0d2a1edc3db199134b628894169a5701647264d2986064a02693c0852401349602c91d69a4708cc25e87c10e2e1c4432385e70d35346e26990f121d6346a690c4d92769346e68c82550ed606a43094d1989a61f1a68bc2b123a134562eb85c69a2712842724d11a1e243ac12a84050f8d099626f813b04c9343697685a69a17231c32e4d078c921972682c1df2615340e87587c89a0310ec2764cff84ae4aac0a64cfd8362095267dc61d0cc1140e32f881f118e1c7c878850319ef042c12b4cf38caa33c609590f699df1974676c44b0f8d33ae26d92b499d3131c9884ce7839613742134ce58eca1eea670c4b109b24de21c3c383070e034c9894cdd8bae16aa66dc057265d336638e87be99af01dc17780c099ab012c17d8d68869701441a5829e99a700dc352890899970f3c0c64cc982ea1d1a3ebc0630fad331e2ba815c900745ac4014cc3809a030a660c6b50c2d32fe35a8cbd8ada1482632c6e105ee1c025a3c07502e6082c0f44a3b8c46482c74c4a3999be050467a49f98b4635224e0c3cf050923fe2ea85c291771004156481b9a7e35142a18d408e0f01c447f4577846e08e44e889d3005d126601191b2892f107c0fe91fb1085107e3578ec087c720ec40a81be82b31c1c372872a8023004469c408d80a2206a008cd49000a004404681591ab21e7c0468159000a35643d2848d0f79056604682c9091a35a402a81591a160f8a0acc6b1068a1d9414c408d8592190c0ac8d0f1472023445d8496811b0b2451c8499011a1dac3c98787083e35a41a280132791125e24c82c91472361c00285771a1e125c6c681590c861914681853f011a27046708d6513f20b5c0fc8d291af128e6370924506e6008c04091a9058127e602f8ced1b2e0504786921693831ac43708d0f0a7e056432186451ad20d140098299242a227c22a8d031b1a361c6cb8d7900be080c45b44998c861c7c1648d0f02b2126445dc5730b8d126616481590931125e24b815f0b46164a24cc6430e3e172224bca3b00a616842c9441f9aca365c16b87931af10236002808d0f4a336a046c2c9011a343c00281590aee191420f8cc3010210948f492152832190c8c085c6883f0b2404686e102b2190c20f924f05820dcc2e4441f83521234249849727ce10aa0b6c3cb16750236002857719a2124c24b8cc9083e330c0468cc103ea05b46658427044a10045a2416d9986330466881f51992190c24984970c8a1e4c309843119b210342fb8221168d0236002841f198633242bb8cd1059212643218493092e19144ce8d590f26184c2188cd90dae10342fb808d14724fbc66a872518ca04e41c5408d800a1e4c66c803100ae3334046816c883f001466482c9083e22ec6ac899d80aa35a245dc0050aee08dc11a87930602083466c8cc70dae22ec1fc899d199a4f740468045002607942f6816d8f3e05b466b499d846e08cc02b8455033922ee3218645046a455c0f380830c1d107e00282c9091a107c3ea93eb1ab11f5602c8d68883f0014660857719a20b24666808d083e1e7c6ac8d6900261e1c6658cc9046e124c24b8235085233640f684030dae17b444c441f811a0014660804319ae1aac8cc889d11ee0f8c3c98cd90e7e1d421f1c0050592123424b8d5907e20d14959408d800a15dc66882c90a7e150c67c8cce802335242bb8005059208dc11a8ce519ee) (ReplayFast.packedGroup 6 0xba205c4cd1a32102c12a5047809e01441f94d8b892a0c8c084804f282d1da68ea8109003a0c8ca3f8768815b02b422a8d8a9cf700dc3e08f7b0b4616843568f6d1ee2156473d82849b8b37146db82cf1b69362e0568469281a48bc25b942b015a0ef409f83a10eca3dec82390e91c561ef43e0878f0f4a1c5c7be8f750e7e1a843a988f511be362ca568db89b1703148ee853f1b1649e48c85047a85602b409f940d074248bc3b28f7b077a4d1c3d3878f0f4a3dcc7be8f750e7e1a843a988f311ea464c46f94931b7251f48238567274602446c55493818a517c29f805d00f2485c7b75047a9262cca1f2c3e50cd9035e06b9046a95b51f40708aff01222ddaa44d45f008e0074084547d96520244601522f815a50ac09f8a0308ce0e84917540d88ca02b29d1c4d129594c2e25a93a2901b17a432340ada85652bca3e880d096a04fc3b287c1074e522488890e91ed634dc06d80ad26161344948831b19621284a61940d11154a469488c4ea6170ec426e930aa95b2d44a52d4a52985526ea4d8888a913203425a87650f821c3c09f94af28560e9ca3e8233186231bc50184c70942530c599888b10b652b4a448c66a95b0ec4a56542d8caa445ca16547d827e2034a5790e901b650ac25a8c7909a2530418d83a728fa1d9425094c3111634dca0654c3894213aaa60cc7909a250aca208bcca97f180c6e154af8f9e52ba12cd0f110c209641af81a9297b0a8421354bb8baa349aa5cc83305ea081a936c4b5046644446648d8f24d952de16d8284a4db49b4467543b89ba50ea33ec6c10cfa0fb2a5ac4f31ccd4ae626990f121d64ae2360c3ed0d820fc2a59c4dd085152b626e94aca963020c0f4517b876245eaa06c85b281a1f7aa4bd497242152be40687650cd952b61f7849b04f20c6419a48678222219c9085497906e12129ecc3ef0d7a4aca9c7c83305ea08129a2c0ad09354aae9558148901b50ac09f8765096e20345c18b8d0636527c5d48a03285e130c275888b10b60e9c7b5900d07620fbc13c93450669203625b8765045a527c63c94ad0952038418d93d9271e0eb43e0870f0672217ca4b84c3101952b6a4f942b18f2313ca55c4a32953130ca53c4eb294b523c44454a3898e13aaa50c3a71c55527e3e79346a93b43ac68c5347896e4d1aa4dc4d11a0550560cc9414a93301ec0f153d98952208c42c823d27b20cca9c7c4a907de0fc413c8181271d50361d6940d06654e3e9c7823ca7b306049ec5497875a0ec443e84c919395256268872506c9524e0488c08a923195488652038216480a3f7c7ef122d523e8758d8c8fb71f6c04e538fa71e0ccaa46cbcd01c22dba7e2cfc51b763d5416a8f88a91708a410f863103d9522621e8f6aa46b36047bf43e587ca4e22918c31d071a0d3a917cc9d183631bc9189235245e044415f8bef290f072496c5485a1d20d243e0548389963442a40c2cf1ea951fe394889f07014d0e0e79342a8fb31bca208beea8f7006c016819ea8f3136427f54778dce1caa9f1c76b03524f8aa3ac725171951ce09b92d8a8e314c42e2546f8bce1de43af874ca7bb134c9ee9364a8db3da42018f92a8d718c430a54698a8a37faa1fc4d3287d519e282807b21ed519605e945f00920932a31cf531cce0d747bc5461846a098412e545f808e02f2a19d43300ea078a728c3fb1ca15176297945b8ca21702a2cc5eb0c8d06ee2698d7103764f72a2bc4cf28815156a2a82d705a23ce2a2acdb7059636d27e2cfc505a60b446e24fc59ebe0b746db4fc39f863f143968fc0a8a70f6424d414d8ba20532728c4c908060d6c7285451876a0fbaa27c631044d513637f8312a897135427f544981024912a23c07b229d50fe18e83810e36042c38f943f04ad511603b889ea1df43bc6c654438a7e1bd2a20c725242250fe8779364a87b1c3c39d543b8f02077c215536da64e45249b6939ca8734aec3085383a706452415f80810c2950de7b491dd1b9950d6a1a8447087a305aa1acb4908762c6a5abc091012a2d5aa19c3b302e60fb2a03c4ed09d6128c806caff087a2e8a501d1111405219e3928866940711aca159431285e131c09f84eb111243c48758a03201a2e8c1d884db26464ae45b7500da1d643c46b88bb327ae19445b78d111a3209549cf8d3d1ed606a42068603075633de11382ef1ea9280ea15942f098e13ac4458825096e501c50183b10eca0fc2501d42b285e131c275888b104a501c44490eb21e250c425b8765201a1f041f88c470e2e1c441da8d7114063164394853727ae19442e48cf717f150c6a1784c709d622248758d8d18f150be25184a1170550b609b90f6a8571d948905429a51608f2a13c6511a4d403607084a1096e209442d9407201950962d691a9205914ee394802f24f614eaa11c3250e1950660708e2aa82f0a3c1f65415851e0fcaa06c27907dd502e38b87c0a80f060411e80e118ad40363e083f30e1e4032a02c49106a94fe60cc83eca7df139468984a31705085610a8504a7d70c8c24d53e78a5e17129f1cd1927bb43bc12a52b99a324ae412a53d984f20fca940c277250145869b2916104ad4f5e0e6826486430c8424d52af83924aba9e7c0730181474e083824c826f04dc8e9537990de2184151843b26f14f2603a80c0a4f704e493d52cd826a4b329d1c19b27454e3e42f8828a6f3))))) (q (q (q (ReplayFast.packedGroup 6 0x131468c94cb26ca09543b5810b0e3e06a48998ba3086a06ec92f840d176611cc3188cf71ed5458661293eb22c24d4465880e10952496c275888b104a08f40c0888921e2501c2398ca717f2246c12a81a9044618c465d50478a12411a8b0d35123aa524c26d82b1095252045fc84c509d622244459161063250caa40c08d2901524e9f58cb0a86743c487594cb26ca042ca19548d8aa21b64485540781c212a4046948d098e524c5ef8c83167e531ca03549381c212a4a51888b104a480c11e548d97de322464e8b511f56061c4188825047952261b985c92976171aa40cbdf28a3131c87a84eb0216222487890eb04aa34649b2943583521dac38f912aa8671c7c1c5541588be345c9c6848927f31dfc96f53eb8f9e4faa9f7c39309ae12c499c53eba3aa12c49488c24a6a3452c8ea531790de21f4207831905420e02948c4d726a147568ea9291179a515c61852f38e2e1d8c3dc52df8f7e1ef4388871703054a468ea929116de4b6c5c65291a3aa02349488bdf18c24b6e18d8867899e219a8ead1d518ad45860709160a3ab475404692db1732322463084a929514b6e8ea84a525222e34a548ba8a52331e4070831b09a24a42960d48f10454a468b089111b19480e0c38b5aa3ab480c8ea8c02a407480c8ea8b76a407136404680e123aa303c604831b09a21c948b088632405488e26884cd18cd475623791d4a407480c1b251d58f9e470e2589478a2c312a4116882510b61f7c11e83c3066544ce158912aa08f01c49608d6aa01b1bfc18a4e8d97be10d45f3437d876e345a06bc37d01ad39ee264872525e5395624183bf0665394e2668775238635c23f3c18503121f9a6c5c6b705390da61b492b0995339548f2900a890343c4a654367a1e243ac95c849514050d8e1b3848106c52d5e3c081d324963c5ca354a0389a6458248dc4cb226520ce3b5933e8eb72094120444d80b2394a159c86d10650a461488c83088a2d22148c43f086e2cfa056c353069e0144746408d811a115425b82b3015a023426d83b10466489c892844d056210a43b283ef052229d4802467da9023e22159c08d08aa02b404683b1096e0acc2268d170eca0fc41f7828f22691136a15808d07621d94a6b42b3827e50ac05684b7011a0ec426d82b3089a243468b93f91406073c0e28a5d14b21da40178cdf27d5113609f942b015a12dc04683b109b60acc3aa942b027e0eac50187691c550ace159810929a208e433e42b380a2013c1f6408d815a452c3b2808d21d21d6c25b80ad28560ef409f87bd056611343d287a70f1e11a448d8e2b1ef63dd47b98f7d291a1da4350873f0d92134c9f78753111223cc87890eb2326095c12a93650216043c2fb871f070a14b49278f6e889b50ac3ad808d21d2113425b80ad027e38b4a1a8f6b291a134c3b493ef111243c4875825726ca042c0a0871f1b760bec17792df07de123c1c54769989e03845d442b3896e1f04387942b0eb60234874844d08664a446c5942f24b64034a038b5701c2222c19b882504f24c5c11e408d85664e240c981dd089a12dc056942b0eca1f0407887170e2216846c5925b011a311c51f8a4316922f9ca61802f0a76222424c90f128de33f4654408d9b16496c25b87650f82168c2d0942b0eb60234234844d0ed213b47c28f81111243c45fc8f6b089a12dc2e882570a0e043408781451b760beca198f3d1df209a40228d6d036a4b6a6c5c75b19611da692d9291087a530ca648b0e86ef527444442b3827e50aca69808d01b61d6c22684b7015a1d9423487c1208e362c38b87110b42168c08491d5003a0094013823903c61da41bb92230d360acc9d1838a86ef1c3c24784bf06ee0fbc13c82fd16ae0cdc9488f851f1a1cc47c44b5790b2216c878888b280e2fbc5a88fab19391da623482c9027e3dec7b58f711eda399c77b86ab028a019c6dc80bf0a7e1bfc7ba88bb1ea60acc17494510d3502363ad844d285604fc3b484b7077a1d9433687c1011a0eaca1a8f3b1ef61e943d3878f0d5a3dd47b98f7d0e7e1d4c47988fb23261fa4a498db9006e52da3b4c13f28561134a44875b096e0ef43b287c10f7a0eaca1a808d0b42168c6dc87a50f4e3cec2cd8b571cf51d6e05684d70eab12dc2329376889b1da4a6f942b1406313c8888ba901c207bc1de813f0eca11ac71c8e2d1c560eac164844d10f223d433bc75b0cee1d523b4d4df14062fbc64e876908ce280c52c813f222250aca6984b7015a1d943e094150e2e16848ea81bb196651bc32893a30b8d1da6888813f285602b43b2846b208e535c1d5848f0ed1537e05694dd89ae361a33ed3eb0cf9536e2508334a9b3195488b54d58276195488b93a329a9535e25b93d90f81506e1f8805507dd19f6a0d867ca9ab099432a85c90c8e182c48754d38052006c08454d19b16042411c849aa7f30a3c9fc54cf89a60952a66c04719ad532e2698256a86b50d41d58f6aa993344444454c7a1e63eaaa1ad435193a2d4421f8c1aa98b16842e245fd8c7617f2a60c32301e20362272c4c109c952be35b86b307e550e6328943897f706cc0d78bfaa6d31c7c0858384852b4da41c2419b83360a541f954ada2021f22a3fc32301b10e0e13a8273070551f63f6873490e721cc20754178eea1f2aa06c3b10ece1d7c81353a38e4e1ca434d52798e3e4d92917c1db03aa) (ReplayFast.packedGroup 6 0x475c56d83af268a135c8a142b3875e061c1598873059a3a329a2c17915b62ac45648725054610444398aed151e18c4238938320a1475e4e58a9f82f22aa454f8ab115a24bc456d91d7071e135c55f827b0566361c54742b3875e129c0c38fab05660f428ebccd9074921ce26981af10e54436431817915622b4432a91d7086e111456d910d151d475e32a886323ae452c0bc8ad1018e13645588ac90e4a134422d8adb075e4d128ebc65510c6475c8a5817915a22b6c1d784cd09b22ac45648725268b0a8c1b151d7a296218c8eb83a490c711bc43151c38e4a3c0a678c65509b233c2442c8691109218e43180c6910b129c0c3934507a921ce4398faa8f971c9411783af099a115c18d891110621f2a431c46f02f20e7c8e18aa9045e0e6455f839315920c6c268872515a21294a258adb075e121444287df106e24643e5c8630f960d84206825490cf19b49c4874f10cd512e258944aa38711bc8e154df875e115aa6ac1cf057610b295ad1e5257e0932148c291181e2c6c21c8c1696bb2d7495a44978072125a9cbc35f272e1a6aa5ec45f05624ac4675549981024562a0ac03729192feea0a949896bb2fec5ae5435832a0932a0bce2b1b7205047335415804a007c09e5397893200a409e51c18b7e16e42c847bb8e321d8c3dd4411899a1dd4a0b91c10821471e9c4818f238e4ee29c7c27b18354dee116822f16dd21769a5938921d21c3c0c0885ca6a30654a1a437d838a0df297fd1011ae10d8e28290f70352042c20792ff06c5474e25c91d282f333640bc4d819b02028a961cb1b177e06bc60b4ed99db24c9c764521189a24842901cb8d05462e8a8ebc4ad25d5426e0c1920315fd060e0c38bb082f3060c0bc813f09c6475a835c4db06cd060e0c1906a995309ec7a84769a6f613fa0c1c179011a04fc0c1876918360eac627827b272e426a3b4c179011a12bc3b492351ea209ec62b476982f230920c1c179011a04fc0c192c30756313c3b4827b19514b0e9618c56a68b1d3c3de52c382f2060c046827b09623d4491ad2c326b21eea835c08d19253a3626681af271e0952521c27b1e75272e25884d526a1139e392834b86364bd20bcc2c902f10ade24f83d482f30adc0c19345139605e491a808d098e060c336875d0ec612f411994151d1a0d2c6418c3d1a222224a61434b811a060c9a58433088610d45218a3f06962d220bcc18313964d1415b8f7f0cda1d743b184bd098e08cc04684ed111243c487594bd02f2127c273417999062f7c6b88fab04aa346464a8b3f0ed61034328863102f211cc8b3906a89cf19b49a5838d0e9e1c3c276888b10d643a49c480db03020f5427383af188d52f625e8233282b137ca0a54358206091a4e5d345056e060c91a808d286a272ca28c49f094230f24e5c08d297a0ac4a2889caa97b4e241878173290f0edc8c651c783ba4b324e5c4db046612f489289cb238d50d6336875d0ec6136c11984bd282b4494a6a53f9892a50ca9fbc1df04c91b5e36986d70f894d1615b818309c604fc52eca5d1efd48de3bc85e70c1d1ae609b9487005d115e18d84a50fbd028e25780a2856f0adc22b8cb0869743a49c481dd0696063c35c51c788e612f4a0a92df27f21be43d8820f2711463622f8d1694bb36041d344578306471c22b486783020f5222bc4bd2522115a35cc4bd01e24b7c01782b98df2029415c831288af31e45fc88670636315a18ac43907a90c3e9c481dd03450ade66c818307b629649a5866d0d7208cc3ae82b729aa0c3a0bcc74702f248da187c08d191232741d784cd189e1294387813f18de0e9c18d90e91a6e463215bc3db14b208cc9a5866d0d721d7425e808d29aa296452e813f074e4b7c22f86f9056e0c54187804b053d0f6e9a5866d097a08cc26c947921d24e24280845707b60e4c1cc9344a7c7042ca1a532189b60ac42698d1727c610a28c6c0db2319497e42d87df078a0cd2918c65504664494664911b2859336625d8cd899ef110c91e8d7e961f12ec9fb4a2ba1e613923a5c4bb09351bf60888cf486bf009c010813c862f120c1d694bd06bd0a363a585e90775060e0c18c24815b12ec38e80ad2241060e92f8cf72642537c18b808d0dfa2e645ef8c891906134c25184eb011a06ec64a84d3145228ac25d831d111243c487582551f5634649b281a9167e1dac38f946b0e3a4484146870d0a6e060a37ec31719621bf421a8ca68dfb131c24f84e9111243ac87884bb071a3dac5fc94cb26ca042c38f838505ce1c749184317897650fc5f789cb138e02345ef94e1071a0c7467584db08be34e47b5849b08860edc1dc8b0f24f64e8c37e8316a9c7134c905543f871a0ac426d943e87a70ebc1e954e1871a0ac426d871aa95b131ca5654dfa296497a501d0f121d6280aa68c71f0f854ce626a9338a993127c27554c7894613aa990d32119ed4c7e98f9210a97722242755321873211bc990549b893e526c27554b7a84a0d52a53c1a11d41497e63c925f19621344046949d1732128ca53549d89a2127ca53549388864a2c6bf4317851602bc18b548184e209cc18754078c621e043d853eb8c6e349a9a8c7cf08b613f292fccf723ab12b43e78cd89ca706cc7295161876e10aa67bccf718ad1206240888899ef475404693eb22c22ddc5cc8ba9094a4d445b784c509d6222487890eb16de)) (q (ReplayFast.packedGroup 6 0x21dc47a91050cf516be79a8f370ac633046d94031aa161004a858e0f059214fc6e787910f163304290803100ae36bc934416da19614fc3068e0f2a161e4c3c387910f1616bc65f8d911a5e07ec6cc828f00ae0134112816d1a3916be29f90cb0b5e1b748a880130a7a182432351519b9e1482865cdcf0a7e432c869c04d0a41432e865878b0f223f2c2a88fb2a1971e2c6e64eeda2a24882707c53f1b9e1b743804e099c12383c867854d21a5383e2a885632195382670b8e0f0a9238226d7ceed1c2e08046d74eed840607f47764ef1878e0f2477855118aba42626fecdfd1c2e151c8614dfd8a8615446fe550f93b2277421a89d4a47f0bf491f540f806e503aa86c3431a551ba60fc86e8a47f0d0c91f526f8b1a49ba8d6c6d92359542e3c587931f2554261fc94448cf71d5c33d8e98aa0b01141e495052029210642082849ba33cf47aa82cd1b75373e3c592f296234cd4871444b8cbe112c68c451b9b9e150c6e84287850e146a555caab01262c42a83c54703ee433c3068f36aa0b210433b5503835e132c19d55018fa21ef2729c3af1ca54bde25892f6a2e7176c8b954ff890213b29b9c7cf26e54b0e3b292c2a9fb192454e470d8e221c328e2c31b238a3632a7dc4a70481533603e93caa6af4d5c2e2548589a233baa3fc4bb2909334e16d8cd29d8300dc7604d8f8466363a3ddc4bb0f750df622e837ca847056ca6649c1808227029dfc4a7277d48ee099947e8e4f1c9ca11484785aa48ea281c071108d0e1e269850287070e0c1c3428989660a2271fc06b1c7d047e03d811e9cbf141c72f54f9995618845a6528b89464a2a3f0c7e10cb953de303936ca9eb2c643108c1ca9e737e42ab8e10a9e30fbc80d83eca9df12a412154ed83a6491aa75c82521991fbe3f790e2a9d3121c21554e7a8ea298aa72ca65146206ec4dc547d8c6e18c429e54758c3629ba945d28b048538760c88e1ca897131467e46118ca218429c0c6410b914db6041853ca6bb00740098108905f20bc32f5357997214f29a2c56515593dc67b88ae2884b10943075325983a186c611509ba112426a98bc4a31df9426e6fc909b1c214bd62548240a5e3452c1d052c3896e1f02434c869122d33b6676865ea453123c24383eea447131c77e52038cc22384276434f84e20d3a8ebc5310ddd45ee2af90bca28f08d48bd5143a6ba0922866c4a30485422684490c10a8e43321a7c275069d44368448df92137151470050898aa6157c85c5057a05a169a7b8c6211515364e0328d929c3b17a470e4ed98d661adc1f7428f851e015c1f94eb7969a18746574761896e1d843e04e8d896a4a041f883ef04e24d72744c27104e60c4a681c2711a0538c63f8825281f303e40174e1d87663a2233ec67d1e79379600a80130279378625983f09baf20941214d0384e60c3262cce691f0a050c7164b839706316471881411b8131660a181451b35302603c804b018120be4178254970739bc70e81471b390cee19d825495db30fc56993af17352a3e03688ba910b3dc49148db890eb21d4828905705ba375a43ac8751bca0b4c6f0487585aa0b4484448738a7a1a2c2f5487185963cea434c8870cbd219e07e824a90c7197c417825690bb502412b44e78da647b2248c4c527411046443866086c7421c6f081ff1dad0d8609593b68697007c00981a4866b04ac9dc429189ba33ca07bc179052203dc9a98ad0856751f448a40f7852212bc4318179066a0d2c15992d115b60ebc5588437099a2b2439282a308222bb4328836315520d8420781af01ee2a3a1b0c72506c10d8e26c836286970a449a9834a86c321c443a886b10ca0d8423d886686970cd4148817906962b6a1a9c4cd094a139a1a5c17910c62ac442e8abe866b4d5c14842b381f60e74126914709220d341a9805526490a46649833526360acc978829110c60cd49688ba3075e2ddc21b8b8d28ea480c2088bb30342426c9b68ec885674bc41488ba310c62ddc21b8873066a2e0c13d84b1246a0acc2388ffa85672e0c2528b7704f62e8c1d7843719e22dbc269937b1d1a2bfc26b812d035e4c5c434909b07a10a4619a931b110a0d2c19a92f110e633c44318c0925a20a4415987250546068484d8ed898134bc45a48335030e068474f42b397aa0acc5994885866a4c6c1a5833525e221cc6788863052212c491a81a1213630244428c46981309ec75b4885a3ae2f321a5c33525e221cc6788863069612b498d8c17075e2efc1488b1b1f5643c4442434b90e6218c97883352636305c1d78cf1177e134c253937b0522302458d92c309ae04b498b84b111090cd6431887319e24bc41ce839724464dec612833517462e0c5c69475094a0d2a19ac86310e633c4978839d072e3a34612833518ce30c421b827b096248d4238901c866b218c4398cf125e20e741cb8e8d184a1c9419a8c47086e0ebc151841118b211c431893831ea90cd62588725094e488c13d831b0f7e1c3c19a8d0310b13a3691182911d1a2dbc5d18b830f962e32746cc09221a3a345ea510d894e4dec392910d2286311c8ebc2b31651450e253831b25ea329a886cbcd06962f9a746cb330566319a604cbbf180630243e58c168b5334ac9ac91e50b5100469c08010953f09ec805487390c605e45688ab1221a21cc21b844515b62a3c26a8d8690e705e45548ad1153e) (q (ReplayFast.packedGroup 6 0x376e28785430a9e3e6a667c68d0d0a143c9378ccf0a863db2667c5111edd32fe3278646962b2c547e0851b197e0c247b94b15999e143c58a4ccf8a223e9a65fc5111f4e14fc34686850e0232fa666c15126ad32fe2878fc1162b15147cc46d58daa32fa28dce010a3615447d748418a22143c7ca482fa11215442b3855d2175199e2a1854f1bf50a1e02282868a37380428d882f0cce14442a1855b1c061e1c58a8cce8a37199c28d85ed199e380228dca6f0a36143c288910d1c22144428986510062183a28dc667199e144441785431c0a1a14346853f0a2220bc2a1855b1c061c043338a750c4225cc23994ed1bda28dc28d8a511bfe333228dc2c90a22150c2ad8e030a1e10d40188e070e7e100c4208ddb05d6146a6ffc2c90a22150c2ad8e030a7e1a3428794212a0a146a667d47514e92c5628885131629333632885110a264924307482f8a1e36f2333c82f199e150c2a8850f1bfe333433350b98ab6380a667c82f1bfe144485c8ccf0ccd42e64178faf8a1e14442ae8f949c0314442878cd19f323e9c2a38dc2905f20bc66886678cce4c0a668c5110a1e33446fc8e010a82382a668c5110a1e33442a6855921713346288850f217a151c863482f8a22143c9f48cd08997132c4174f9f89be43da7a0c64d27fd35063268646903714442878f411f3e206c6a085412a213e7e7cf85130cce21343328646909b1444426915e8ccf144c33386469f3f3d042888fb324d6150ca888fca9e83541c288850f1f463e5469f85492a323e62426c53f0d1a1a14288884d1f3e3ecc3808797059200c43d187a51f5e3ec47d38f830e7e15746df83031e820f244204f9f909a14fc34686850a8e150c7cf8fcb1b9a00c43ce87a91fca3f8c3808f9305920c0c17b8f511ed251b40229221220e40527cfc84d0a86151c29f868d0d0a00c43cb87a30f4a370c7e38fc91f0e1b5438082c906060bdc7a28f5d008a01c420191b32029213629f868d0d0a14442878fa31f2a1c043cb82c900621e8c3d28f9f1f423e647c0873f0daa15446de82f71eae01c4201884d25055476288850f2a3a3e542a58f9aaa3b15042ab8fa8a4d714442878fa30a823eca426c84d117e34726ffd26b0a22143c6ff54698abe51a26ffcdff1bea15246fb4dff8aaa150c6ff526b8aba49aaa8dc26d04de1f7aa88d5111a8654647df45978a22143c37f80bb0b2d541ea8d95070a1e199c69f9116aa37143c7cb55198cca445aa8bc4c709d15456537861d12e6174c05b8944aa27544c2e98944aa27172c28886930d1a517432888ff025a1caaa88c6691aae198c88b55078a1e3e8a518c9b91f5628c2935c5110a1e158c2a890b691fb106447e48418d5a0114420926aaa0301dc93153e18282025a9a4c05f028a159404d52c780c24b1a0e0d1052326070494151a580ca00dc8d252c7806e07dc16b809ca53b032c0a08d96a377340c4ee51419ac60f2c8a051b78c9e19ba353c6a71e3d457e8af8fc11f6a152c7d35199a3323bec2fb8fb0a33317d42f98f06a32f05bc8cb515fa2a23edc2a78fa4a2a315842a48fa8a25b46dc6b650d98b0e1ad446847578e7e485c8dd8756a1ab08740614ce380ea338a867d199225a457a604c57502c23022865c0cb01cd430e035927e801308042f98009116d00362f9800d116d42560fd8e42a0ff0fe42f68b46a0f323748c985298d9614a283bc065006a07f404e5071a36e358a822c0711209410e3d084fea02f015480b503782c2031279fc851055d181692786051a4d3cde03081f71b5d240639f89009e6b00e48c44e1ba4ae027270bc055206d06b60d687d89c1f3fc493e4e0980c6050479f4dfda58e46b26efd29d074d375634f89089b9f01649f04db38066051c04d4daf8abe41126ccc4b12a01364603b804b05d20302697c6a30a8a476a68ec5f30daa1dda65fc06f0bf214b251dc6db0e0124061e587e490f313e41d148779b8a0b6c16a8f38907b1c9440f4793898a3bf233dc4b72691182632784d90a090a1e357828688930b2c51d416d80ea012448040318f16383c0b6803105ee3da2018c78b0f2200c40b68e0f08921824178907f0aba377a304ce0f0f1600c40b68791089254446e645afa2d64052224d07105e24242147c83d202905b63c580311f461e2c3c887872a16383c018816d0a7e150c147860d1f650a3e3c587910f0e542c707803102da1574224828f06063732224c78b0f221e1ca858e0f006205b42ae8e1b0612427a147c78b0f221e1ca858e0f006205b42ae82c9051e0f242248db306123cca147c78b1c1e3754184900a82db0b2429f86dd218643640b68dfd1c2e433c01c95070c1a3cdc200951124d25084821416d86124262018ce0f2a161e4c3c387910f1605b4018828f20fe0bc484c428f8c1214fc2a4856310ee19ec43c860d0b5e07ec147487986060bac6ef48779c120bdc83b428f9982158c6ea8cbf07920a3c02b82251675182683c82f1212900c60b6878b00623efa224c1fb089100c63c587911f961e2c01885491f6500c63c587910f0e05b433d80311c1e182482182fd213118263c587910f0e05b433d80311c1e18242b18f4305fa4252304ccc10f161e443c3816d0cf600c47078dd505fa37aa224c401089221dc30491050cf119ee86c90d50ac6330470d40318f161e440b6853f0c1a00c42d7460990f2) (ReplayFast.packedGroup 6 0x1714096810b28ba27144e788c721e243aca65895c939f197430c8cbe938b268c2f188cc9357172c7a049958946545a24bc2d7092d25ee085946292bb36344d5493fa1e214444ae84d3273e33f43288a10926743bca654215842a51e2490c23529b1202e2698cfd0c3a4ea2332c8c70cc100a68ea80288cb7192428c444f89aa113a28cc4d110790d367b38fdd06ba39da07dc0fb069900a632d899b126625143328a750052172c28c865b12662484324893f1192209446390f12736202c328865513fa1a4c4d3480b8cca29d432480290b9624fc46488252736231c40582b30a22271409d85c8927f199453a80290b96197a490c959129e4eac49049338bb200a23e5c39713951da630c851b14c5113e22790028d2f0e4c9f4469389a633f2346ce011ea108c6118849a8b2f38dc7a583311fa9146623885970a3212c43e786858ed2031a2cbc5970cb700a487485a126e5165e3e585190052172c3328a7505661a4c34686850a221a5c2cb8ce113464e5c2e4865129ce196c46388c921d620946c6893313ce4e6c4c3490d89a2471242fc4b1237d20a611784d3292d202e32f88c7119243ac41293b11b1a279a3e5c4b11219146628c87cf08d914663e780292676057c0b08685005a008c25890e9255a11c46c38ce1091e522c883911c80531444287851900521f2c05b86370b251f2e01485191b0e11c43e7859726f900a628c87cb28f600a49ff47cb8cca29d43e59353130619244ac851905661444a2e928f0b8a27f44d3810b0c3a51b23e5d47b0a321f2c46680288f9751ec28c93ff01b60acc288850f0f9651d42c947cb8cca29d415985110c324a3c2e2810b27a24eb4a77946d12f500a625885110046143c3e7866d00524a44a2f85930f3a165228cd47b0f9627c428c880b27fe38443328a7511c23ed432894e69017036c3328a750a1e4d4c4ca86490952090c411882909621694878885f13a61c3c9a78a0b072e34e488b880b29ba25ac4e58a3090170e5c3328a750252194c9b18169261a08444e745198f9627c4a3d80db0cca29d430c84b127a6274c9ff893f11c2410c3328a75056614442878dc11f2e3e947dc8fb70072146444b92011015274e06d866514ea4d4c4ca86490952090c41288c90cca197453a47cb8d1a1a1428d87cb13a6531438047cb999a146c3328a7527fe238425793d30f95333628d8023199a4ffc928930ea98b1e8c964547b8a1e169a666c2b30d1a008c2878ccd0b4d51d60a885c4a087008c821546d89a64e82821d2510491199615985112652410c33286690b8145d62a585651be9410e1598f411b3212c49948663222e124c8214f9f825234127ccc4cd103d375e0948f9e919b143c8ba45b5898a530a289c4c309d50ace34686930e5616d42888f990a2629d42e985b50566186438f8661119a1fb428785a50e1e1cda289c68d0d261cac2da85130566186438f85110a1e251409685c30b4e193406d80fd14ea375c9e8c9a314e9375e3f08a490cba11dc6eb897a9f3319342e183791a72445a6ebcdd71191292626987e092533cfc45645b58bae1a34349872b229629d42ec85b50b960acc30c871f0a22143c33088c721d624a42ea8a490f4638443cc911722424f44a6989c5132a038466f4a499aae445a4e2c511273e269a4a9c50f020e169a289c5110caa04ec2e142b38e3e1a4c346872b12a6144c8a582b28f871f3c97542b3a65229d4288850f0baa164c2c885a50b4e1bc438780fd1c224e243288d5b056624a43e193650ed627148cc85d31f69144e8a5851b0a22144c4dc84d326ca245c48c8837112609540d4861121ca2994a7289f119fa136ca61896b1b0e29224a9c6930d1a1cac8a5932914ea146c38f850f12a626e44ca84d326ca192440f89110b96238441285a71f32036ca7789f092a7452c9948a750a22143c2ea859328da04b405b88ff0ca251ec4d1802d0046079428785110b22164c9948a75197e231c875895323c21e947e595151f7d254e9b28952a8db143c9ff871d0b494ffe28794d30b4d4fa625784faa6371314a63526b886a127c515ca2b12354926a2590f3278d432622f938c939f273c4b549d3aa3a14442878f971f4a15147db49cf8c3a29923c9c64909461e4a4d1c649133523862e985cd127d1f2e288850f0f964e642a288758aa637da3e5c5110a1e42dca3490c887cb2384274424d830e081a014c24d07b6008c014934b26a604f4349868d0a221caca6290e8849b33649a983a5263609341f2802d061d0936011934b26a6006c3368cd9074a4c6c05e80a30d1a0b0c25e8511005a143c27e84d52366068c12685a10f9621d4919879d0b251f2e4e789d713a6268c3e589daa3671d943e7866c9ff709ec7fd517581fa169a1b3c3ab06cd165e31b8596a247131ca61511d805a006c0d2510d876242f2883c76525651d5626c8754a18f03f412650bd8eca422625b83f09f5f3e0c6dd85531f113ea6158938d0f220c4a7cdc7cf02f13e66287871d01fe16b2708c233222d381e88e82409c0b13443f04e019b9a0b347b44dff9f8e3e1c1e48f449bdb06a43b586149bb751546e84cbf997e1444287865d0cbe172c2c98ccfaa2a539a65fd4e70cb90c0e181829c92534d94494484d8a26213258ac38f2245213611a8cbe908313648ba451b909a2c5428d8ccf1bb61444420855b1f51)))) (q (q (ReplayFast.packedGroup 6 0x9cca2a80c101b6480c79c82d3238a3d1a901c2c900320084138827328aa030406d82cb05b23d7c8e2c8e72389480626d838aa38f0b2406d813f04e6006401082710cfa374447380c1238b16342d351c3939a03844be51bf929a03844ab517f856245fa6fac08d15cd35163338df48c13194429788fe8463136432794670c12351411a84b125f61f4497b84ff067e08c28d1d40904a9114e1d8845307e1468638e91a08e1b131498f4325864a1c328cfc5d90b5545762e78660a28706c430e833aa25f04ac96c511d89be04a412e511ba872171488bc1a90e3e4f7288ac61d0cb9443632685d70ce11a5e2378696804b009400f8cbea20f187468350f989b248c2099c31d01de04cc06c50d588d6088a703c4a31c0e2652821d0f121c140a6327928900361412813c4c5200b52e412a50038ab225fa7dac41b23b93e5e01b82cd00c650749414f41880a100482d4f239e62100c7914eb782f22522746c0b1014e00ba708c78103a651aa700c6a300c60b549038dae9bdb00e42ac80632799034e069804f00352c3e87b848704952846344845507621a2c3408a108f7712ec58787bb0f7e1c4c34d4dd7830e110c91e823c9b2f017c01993e09a473ef473b81451b95347e28f81030b4d253e2eb91bd04661934319862b0c6a253c32392890b864b640bd84dd2961336e26990f121d6532c3e4810b0e3e3452667c6e706e623f4160401b803643e2666c01b228532fe00d8e8c8ec3006c3b04c0980364a02572c01b245d1ae600d86b894eb006c9574a6f803651ca532c01b25bd298e00d91c694af006ca064a5180364e8a51bc01b24d928c600d927a826f006c09b453b803614ea513c01b2599045600d81148707006c1c14a1b80364f7a508c01b204d282e00d8d2293fb006c80241d78036075a4fbc01b225d03ae00d80ea823f006c08f431f80360c7a34dc01b0d3500be00d802e93e31b3403186a505ae00dc4f8928313ee027421c8ae523e127de352902893e31b3435282d722b927b6031884712e5055e0ab93ce93cf05148cf411982e6083c30394b10106473c26e8d49023211548bf49db80aa39824ebc08104b6108c8ab49c585ca4f024dfc2fb18110c0e0258302935726ac6df85431b7926ae2ae85511f2904661078118934f01dc1779264934700dc030809c933705cc1058049100526461988bfc89cb10d4272498d840652324c3c43d29c5260e03b82f724c925fe6ba91a31b6525d61778f0a92e7018ca0748d78e42235a4b4c15b242525961e284571115258617990d492bb0c1481b4959879228824a7c01b0bae08cc3268647129e040c09b895382ee446c2438248929f16ac2d38cdb048d24be26284a30c924cd412148e188864922466c5ab19b6169a3b4c5d31df9146e29b939c8a23032c6cb40f9803603b407c40f5803603d494b450f9632309430e8c2286cf3adc65842b38bba166a014c4531d15006e014851b11121da453a801b13460d9c4fb85d512a5006e00d80290c6e146c463876914ea0acc288850f0cba197c2e5859328ba333a014c02914c5146e014851b14c5199624f91308a37144433290f111c2131c12b810b056617542e2449184d21abc0229340805300a4470892f0a3618643b48a750cca0acc28885cb119a268c248492f8cca1da453a851b0c321984463802911c243c4263825702160acc28885d90b89248624f933691c324844df40298a36186429f876914ea2484470866111a6224c0148367129e269a014c76914ea146c30c853f11c2198446388d31126006c318892f0052253e49e851a80530d9c87892110cca00a44a2c43309d90d9e8918664805343c433290e1035243ac99f876b005227f44f381bb13da136c8648366925f19943b48a750a36186429f88e10cc2234c44985b5125e24f64e28cd88923171408584908ed34cac00dc01b14ea4ca4a88801b14ea0acc4d5401b8ed2266c00d8e1112e618743288a6e8ccb00a452840238ba6480a00dc01b0052008c49e8769132238442e98661118e43c4328865512d1006e00d80231289006e263801b0cca530c448893f910e274a332c7691306256470885d30cca131c87886510caa27f467e89a68037131c3b4801b127e257446388d321d6224c99f84eb093e253c1198e1112fe2584328911512ea1dd44b2497f89da437c223897f13ae44544ed497f85665384a158a1a929f13b4159894f21be111c4c694e112fd2576330899b0b96254a49fc769130e38442e98661118e43ac32a893f12b9006e263942b003600b639287e0803700b400d89a30346474a4e7d48f118d1da6014876914a127163cc91208ed308ec016801b033e273c3b48973098e128c324949313e2234c44989c5132927c630e8a6f2a26197a4e9c5d30cc1273e251864910992716219843d144e443451b49b9893e26e24dad0f121d643846f6933e92d300a44b489b50d26295a4dcc44309d125ae26f92c480474e2c011481b8ca6375a011c81b14ea25ac011853f0a3618e430c89a30cba231c87582b30a2236344c38651025a17224b5c02914a2128c40d80230a3629d43248619109b131c898481b9036008e0168023138a29d499486330c5625ac532884d137207940d88d1f2a323c224e2c921138a17644dc896b0566144401680230b821714328812d03ca299450581b12385271628882b30bba) (ReplayFast.packedGroup 6 0x2fc67383e904a60b24347826704e2109c8e884d506be13d43368111021a2794925853d141e1e441e4827d1eaa3be47c181b7208d1e4613887908cdb09c415483e9027e09cc13b91d1084e135425f89a5136226a433683c90f230e9c79d466d9e7a34ec4b28d1289eb39a41e48e62861b0fa41548253001604fc18643c1846612f422c83c0861b09c4139830d06261d3c164801904ee009c37f84f5074e0d6426d8d17085218343c5879110e219b4084487184e609c47138e291c5a38cc6cd8e2f0406505227ac273003209dc138802707f2135421484270f161e4430692eb095e04247138e291c5a38cc6cd8e2f0792080c77643e98552094c09f827304e20fa426a84db12ae094c15484f507d2135426d813f04e621c4216878718b121c66e8813f0032008405f81ef07f2002c12982a907d2137426d848705921a3c13b82710416074c1f6853d10e238ac7168e211c5e389c1e38eec9c5700640138249021121c609f835f04e609c47aa8f391cca21c474e4dd1827e0fa426a84db0552094c37f8c59874e52024abc3a7061921c61e3830a87d313d41548253001604fc139801904ea09dc01383f90852109c2fa810919be126c71682711c4e0b2400c87890f0e38cc7448e350cfa38841f4820b23bd19f61e3917104023fda2fac27704ea08cc25e849a89eb3dec09f8019004e002c71c810908b2353c25e83c187824492185c9ad02222812154c45f04a704fc0058253055227341fc845b240e0c2a154c9cd04e600640108271004e0aa408484f50cfa37447b584591e92239c94385a489eb00640138109139a09cc010827128aa1164a2f89ef222211044f4425384a6278222cc23309e9094e129800b027e006401382a9021208cc1d084f507550e864388f6a855309cc1388e271c520b2c71642538016094c09f845b075638aa129c13f0032009c08484bd027e0064013810908b608cc34786870d3209dc1fc825306160aa41d042538466094c34786870d3209dc4e882a989b60452129c45b027e0064013800b06b2094c0848233063610cc13a827707f20e841858d3713ba12842618d13111243c443e82a90936137490889a0855309c479d8245096a3a7c1e189d484a7337c715922f0741002e06d845912ae396c09f82a9049e0d7c00580e104a6036c00c802108be39a462c8141022236ec4c285d50bea02fa154c00b01c2036c154848709ba092c4bc42a98016038406d8f8f046a27ec72d825308b2036c09f90e905520e9c7b54e5b80160384129845901b6452c72d93ef1eee3e3e87489789eef136c139827521d2263c26988291a25396e06d8957a1d2470a414d43311110aa622f91c2801711644e6845f04a604fc00589e5055213744d2835f0bfb044473442a98016094c69e813f224a3dac25883a6801709c41298f3d007a09cc7aa8d3d08b2273434786870d3209dc1fc835909b6345c08a8429001621248b58283231e3e2c35687b71f1d002e91082a9054e3e0c366800b0c1a3e242bd8dba84a7116413b82710866094c4e685fd09b620a44f7895713d212dc9ad4957886609dc139844312ae339c99089a490530e4c25884fa8bfb094c219827304ee20a44d2823509ba339c214842712ae06a42fe89fb13dd17f64f2844313d217f433d89fe9053094c4f28111027e093c1af8cf5105227bc26a89fb89624492414c13f09c620a2489c0bb289917f63b58781267e27ec489861d0fd617f4a4249939eee0cc479d425384a610cc72d91c704e609dc21380e1027e0064010802b1326172c8df80bf24564714892823519ea07942979412a37f094c2198e5b04ee264c0a380e104ea48f24c9d26d24f6038406d90e9245646fc89280931a8617544c9527b81c209d413b923d998a48f2936c0e1027e006401080bf245644942ea8d42a38f03840a18141238e09d413b923d893648ae25b84bd096226248df8443131d471e09f8019004233146a185d5017d471669c91249cb7116406d813f04e600640108271090e135426e84db06be396c1d3830d290248ac2c680be9cb7036c12591c290530e9c733425381c210cc139827719ce4d344bc82531052474496d8984905311648e1827304ee04fc13884b707da0fbc1058d03062620a43c38428905313541e0c4db074d094e9a680e1086609cc13b8ce71312094c41481a904160f04214876b23d625e21e0c829035212944bc822f027e12fc26d825506be2614418811106361f7c1e08e5a905312944bc8433027e09cc13b827123a20d7c4c281110636398c1df882884a74d3421980190056094c0d2821e84a711649a691c301c22624138827308660c4c681827719ce006401581a9238a0cc41e38253034a367a129c6f112f205040a38253106a1fb439d51c581c225e409f802104e2009c6da81411cc6094c09e90f1072622242da898e8beb09cc13b82470496082c243842688b3471422c44f589aa12bc8924459827e0fe42fa91c7059204fc22c82c9027e006401080bd247a135427a926d01223314892526d81b644ec8df523d827e481a917c4d509ea4492903c2c90755116622c83aaa407042ca6545f59ed60c2e1398f5304e23cec13991910592006401082cd1b72390418580c1017a2b644738ef71ee614fc10b8f6f1eda01b42fa8e9f0d5e397a438c27304e221c47a951c5859204fc00c802104e2)) (q (ReplayFast.packedGroup 6 0x255e3c291208bfb282449c94411361003e27984e109e61a5434791af04a617f4243801900420e341ba899f125624e449b892510ee255c68081bb001e22244bb8946933f267c4ee89b1145a255c0dd860914a5267e4cf89a1135e255c680888921d635c430489c2933f267c2e9879321ca262a4cfc27704e2267c219843b26b6543a4cfc4ed1112224487888871236174c3c986610c3227844bb90e5133d27864ab89e092ef14bc4da45fd897e271c52c8a3f12920234514849f086a13ac4bb888921e2246c53c86510c6217f41c6837513c6346c4ab852f270117f64a489c70042009c1d4813d142a11cc2fe4a058042009c09e8273135224944e385d31cde3d6c1ae8fb88bbf128c2758889111643c441282430c92271c50a92111291094e243827504e2094c07f835487373f547dc87331f9d0d2613982711ec63d2c1678fce84a729ac1cd84f304a6172c2ef8161263a21dc4ee89a112fa1e4c4f1425394d60d24502839107361a5434791af09e64c741294b578422087430942538d1e17140b1802109c2094c05b853d12df11845ab425382c6171400c80210056030c2bd819f04a625bc7568ea90e623a92535c4dd06921c3c502839107361a5434791af09e629ac67385cb02c233a443b89d099cf4b6434780210056058c2e28ce703d202dc29e4ce7803200840e6852f018529ae1398a0913ba28b439282a31ec52816243815313d709d413889638e3a0d5243bc27304e221dc3d28dda84a712cc22a825290e309d413b8d4d09351e1e228917e884f08b4444888b10fa209419594ee833b222487890eb143100c6164868704e60064010827704e2009c0ce81ef08e602d4a408d030dfe21c41de85210f0e32fc91483f30416109c4ac89ad0f16542c018900b213e44e484849598032009c084898b126e50644f5478784e609c43cb878720ba402c84790a12122100c35780451ff121c60ce847329021bfc68182c904e22564438818112c61e2c668496383de28144b182130f5925663cb8f7e90e3067423994810dfe09c4438878b2a1600c48058959213d21c60ce8473016a520468182731d3e082c21689ad10e224da0ceca6b033928863d387a329010676510802b003206744b78e9e99a33cec7bd8f7d1d3e1ab439f83cf0eb22702535ca2108d212dc1294a21803200840138a2108d21d9465f4a2180560c3a50cd4cb26d24d921c0c27304ea137c1c04977945228fc4bb89c7093e538a4dbc0e1047925be4b789b714452816847827304e23ccc82e900b1dba01b420083c70082499c93490a10f0e427a4b1c2712a1600c45108ef12015096612c8a19145a110c4b14951941e2544243827704e211949ad49ad935a28147918f28940b10347a09050935b42347a08f3092a3283c26c8a0509ae26a44d28a6b135a13544d78cd1134200ac010933b03c6254426c84d5135e10e4139846f20a25204794908b081a1e1c8464cd184e609c4151827b1fcd28165358a0f09ae33444f2933b09aa135c5038a0512b606bc6738831299d339e26a84d7140e10e41d784a510d60f540c0818727122612668ccd1141e1354519822f141e12fc4f994df1445334650784bf04e624444188257097e1f2438f897a98b306bc7844a6b8e9e1f3c50784870f79283e13a82770962283a52fc0190056085c0ce438182520e02256c27504ee12b4507cd39093527ee11a84d913f527a67508ea70f4e3aca4dbc187132d26ae1398021005609dc0f294b303d125964d58cd092bf11c4257868492af1a3c34382730032008413880c10e0221de43b8dc51ebe0b347a34941898a13aa438c27304e2002c7bf8f6b1ea63cec3cb878b1ef64f547be40b5816a340a3e2d169299d1e463e693008c574ca4015862b003218d40d186330f9a0084138896f1446297c3c889bb046229342219301017e25040498dc90f4236ea3c8ca6b12de0084015824f036207949808a5f12de006401080bf1282024c6d8466d8032009c66c810889eb0e9c139946312610fb6491944113090fa60e9924a861b1f3496b430b8c9a176c33542a98fbe500a133c4a72925096612c8439086a259a12cc95f087a287a129c019005609dc138819f07d9002e13b827105520fa43a7800b096e0fba005c2a909ea099c186808904a6002c09f89e904b208d41858019004e17d4892810909625282185c2530552099c27a800b061a02244f4914b04b309dc4d69321135a09dc502830b0636133c0a48259100913d6133830d01120fa43a782a9001609c426e84db245226b41858a0525564842133c30d07d20aa4129800b027e00640158271077a099c05d84f50cda1e4424381a31c551e4613982770f0210a2336c13f04e2002c15483e909ea0c341298267003202ec1de802b0346009c00c8109046609cc010802b0d3209dc7158487084e079432a945889eb389c1e48e2c84cf0c34154813f04e600640108277017e339c4dd813f00420aa41398277061a006405f8ce704ce042c1f484f509b610a43b592e484cf0aa413b827307d20c3409f8019004202fc67382671de6074c27a82710e9e37fc13a827309b60e2c38f825307020e4c1868309055209dc214876b00421a3c29e813f003202fc673808900164c844db89b122a2131c3e290ed029d13d6138813f06be13d450681111375099e154827304ee0c3409f80190042) (q (ReplayFast.packedGroup 6 0x172c7ed89dd06be3e341828dc702c6018c2b2810b108e026a1afc27704e210cc1e483ef143d0d3e11f800f069e27bc2548867131d0d3e007886704b10cb6474888908f613ac4f7831b065a282439a8395059e2772188c6950d1e09cc8d78f6284b312842518980816b3dfc1af8487047e003c34a868f016a0e0426e872b04b23dac233831113a1096612c834f0eca543a1a7c27704e210cc12c83ef2a1d0a263578dec816b3dfc1af823f001e0a244ee80b5062309cc13887a50f361e3c2348cd106224e2c52f40b5847e277400791bb016a02e43158a2112ce291452c86211ee50a261398f531efe0d7c243823f001e11b41f6828909d22744018871d069d13a613984db025a0e1438f825913b210049ee4259886609d413b8258851310cc13a82771352268426d8259806202d4144825887db11b41398f5306be12fc007800b09da222487583ed135204b436b8e6700d24b2a1f6c62b09da222c412888921d643c47b58f7f08da0d7c007827304e21e6c3c78cd1271606041f690e314322852236c3590d2a1a3c39584678e4a3de222cc9b125c24d9a1f6c4bf04e625f44c2897909b604b44c583850e3e4d949ee8919035e224c4a684e9016a119c24f898886bf3dfc138827306be0e821e0c27304e20d7e3d29190847f1f3c258827504ee08fc6ab849a847f09cc138823f1ed23d441658f7f09e23e4a11fc00f25d21a54347872b09aa27ec11f42b78c56278a11fcfdf0e4a008401589a9140e274423681e318b2256a008c2731ed1003e0058011124608fc49c84a304e6131c15b84eb111243c4875835f07822494a6594cf1a324d9c085893113c20e1449b8fab1a22103448e8f5508e60eac7b487cd001d0f0600584df1b1a24c215bc00b047e24e426380111246128c275888921d60d7c15b89310e4a21c47bc84bb074d0ade139827528660ada1afc6950d1e1c7c3959365056f452c492423f8f9e002c25886950d1e09d413b8d570936135c498872b0e4a3f7a008c23f001627ec49285f509ae24c422c89371b1a245c41b80111f562472008c00b0bea135c4988d8d122227ec492822f08b224dc25f9111126a0ebc22b8010847f002c2fa835f1262136c49b8939056e2494872800b0376251c2fa84bf21d208cc49684a12986222444590f121d61944870825726ca191c11f810b0b961c7c06a435f801618ac15b85f50d2a1a3c1ac872506be1cac52e8f79001e13d215bc00b127217d426e893709be24c49c4818121d2036c25e8d8d122221ac15b870f0f821d3c3b2810912690ade6c6891110b64e4c008d0e51259002e00580111499042621a83af056d002e08485f5097e18ac005808d1452127c275888921d643c4445827107823cec872808d145227fc13d803113c50f0631583ed138e1a3c34a813f1d6e04242fa84bf21d2003c8d783c113fe28fc48d8a79299e267c11f43ed827e18ac75b81090bea12fc00889c28317447c7b3400b821243944f981090bea12fc005818b21d2174ca61888921e226ec87090eb11161284519823f9a3208bc1398271081610343ef8f5b1e720cb42d08f60831704242fa89490bf904261f6914b132e062c084823f125e13ca11fc18b021209d413880db01c215dc25184c50f2613ac0a1931283170424008827504e2263c2e993ab13de12ec0c580db12c5062e00881090ba6263c9d589ef0976192432f88c9104a09dc1388243047e129c0c0818b143d0fb6084801107da13fc504898f13621924280d2110ba61fc227fc3ed021213fc261810907da18ac008813f09fe14044bc864904ea09c42ef880701b615de4d284bb12c5140609f835f04ea09dc088870d19ea399c73c849d0936003c1d344ff930a26bc4d444f392f212b62e984ca87db12b41f644cb8c92128c91143ed846a042413a8277130a132c1f6849a899700444c78985098604fc24e84bb096e13ac1d3800b130226244458d3729be2562256c2350caa191c01586990bd64eec00881090c92174c43486490ba612b42638a2d141a3e62256c6491b1a4c5c50441098c5629c2013c4a12445004631589fb002217d401385d309621f3c874813f23de29aa013c13f09ae0d7c34a868f0e5628544e38eb7022213cc3928e908023132c2568951072604fc00c8027021212c426b912519be470c3e78010895b135c1c784ac899727ec31584cb142a515c4e344cb93f618ac09f86950d1e13fc25f84d50e56132c2808a0512f2172c4bb450193f613fc26a84cb027e0d7c08894b51cf1132e13989a9130a281c32485d30996112c0d7840d080a256c2388f5489ff1f3c2589125027e27ec1af8019004219b4008850109fe28e466283050aee1bf44d04b1189462c42535d34b0cd9299e24f876894a74f0c3df49c389be270c50a4a238946375a506c725141118b63169315039a4edc2d986148c5719ec31549e184e609d490049c38f9a29640468725293628a24cfc5cb0ba25174533483d8ba620f24a4c5f509b2293426185d31b1a3c8448c870f11264b0c275849f144517f626f8a0c87db174c25f883d0c92265a007c25309e612fc00784db075217f44cf83ed138e2524a208a1487db0fb44d4892512f2174c4bbc64910790fb64bb83ed126226be2e98792933f117c1398019005651fc9c487650f0a1e5c0d1842d04163a224bbc45f04e61c949ee81a9085a) (ReplayFast.packedGroup 6 0x5cc0f485ed1bfa46b495183f9115a07bc8ab87fb04b636cc71d83472462067a0f4cf7d06f23f4446d8dcb059a00dc4bc856d1f62160c7e48d831e0e247c4bf8eb102e6018c6a989810fe636cc04e8e3b03de21a41a391cf03d2137489249819efa0de47e888db1b960b344bc856d1f62247c3a4497f9efa0de47e888db1b960b347e480631c1d25e61bc8fd11efa236c6e582cd123e1ad455681471c76014c290491f8a7e15342b18fb11f9216fc8ff91f5243e1ea47ee85ed1e0e3ac42738f9091b701cc0aa830911cd0de61bc8e3b0b4624ba1bcc10b1aa20de46e58565028e1aee39889ec86f30b3c36686a51efa01cc0aa804d0d763ec4398854b1fba0de44bf85851f92247c46d8f910892387c7838eb102e6140a48fcfc91f62152c7be80bb12f23e4448f8fe492ff01347be80c1017e0c147c889791f92481477992511fc23c1c6b98eb092f30b3c36684491c3e25e235dc04d1efa055403982cf0d9a1a942df856f1fba030405f872f060a3f5c7c886bb23363f242b08e1f151e25e6758820b1e0d25de2d98fb092cf16fc73b49638b463f5a4afc7a91f21256e3d48fc892b316c47de494d8b623f724a4d015128f1e747f049398db201c44cd8849114a4a0c83f91ac926f181c7e4493185ba372a1f0d2ef126e3f721b8cfc905921bc429f8fa112623ec42c8816107c23d9c9778fdd06e224de7c882d91e9e33543968fd686e34bbc7ee86cb126e01247588895112e464c311836b1e0e39dc1b88fb4926f305472081ef1c863c1a49ac07700963c721f0c6cb05920b3c1698f4f1f22012c66a8e411fae3c1c3118e43114a07d489f8eb10d4e0f8471d83431c4924c62ba8fbd125a3d9c1678f4f19aa24be3998fd6925b4bbc492c7311fb9248e16c8f4e91c3238448ec6cb1a5e4a6c46e8eb12326143c3118f0691c31a8c18282fb05de3e447a78f6708da39fc6bd8f071d62266c46f48bb92fe125c71d88b181a63ac2438c07b00fe4662434c1ff03f23ac40698f0690b31dec1dc842a908f12f43e046b18d661ac43dc46638c8e180c3318638907f0f2c0fe8b128fe3005c00981e88f271b6ca10474186ba38248fc8d6a8e734efc45891068e6b2b9413247158a5e491a37ec4a322611b5e2518889111643c441290e103ea090234bc35b0c922dd49c58aae8cdb1c7c1af466785ba4122236c06d08d9119e22a84668c5713249bc460d89ae1a5a2fec49f11c1177e2a886668b2f0b7479b45778aae51a229dc4391ca5145625d89ea87d311841f4450f8092338a012c017004913fe2c7898285e70bcca80420d841a385a27ac54b21850c0e35b830289e71c5489e44f1894a497a274c35d1ca111fe0318846862f11fc18b447b846a50b223cc0430a2911b616988ba88cf136c52b4409896a3332203c37129110fb623c8e5487cb1a3c29d439b88c2501a1afc5d919710d6e1af85d30c922dd4119835b0016194432385e909a65104603839b021628c467f8093183a175468f439b86be19443248b750ba608cc1ad81ef027e1824a7a8c1d018a198404988c7297e4e7a1afc5d306b607bc32b8c230a1e06c433088c721e2533a1adc35f16320d6c6114365897a448438e810723a6412c809435b827e19245ba836518321314318839b06b6510460390e518020eaca61888921e243ac4da924f14310e6e3248b7506eb174c1a743658f9e33644af435f8c922c645ba84bd0376304c1ad934b0ba647ba1adc4d3027e1f3ca208c0721ca300460c83ab0b6a11848358888869f12f48f7934a86930f9432e432f89761c7497e432d9a7209d413b80b50e9503ee25c80fa833b06749e343118d2a1a3c05a91af016a0c441388fdf1e960cb41a482cb0f4a3e32196c00f016a3f7c129834f1b8e056c71b816102aa39d406582711e9600f41888407065a352c00584bf06b60d7c3d98fdb06ca0cbc43e84090e820f143ac4365807a119a1afc2710b2e2734184839a869f3f7c1388f4b001e02d4188800b090e0fb400780b51fbe094c11f80db21d20d7c4f7834f0952263a1afc0db21d2003c05a831104e23d2c7ef825306ca0b341ad832d1a9612fc1af436584e23d2c01b80b506220b347ef8407001e002c73a81531c6e033400780b51cea054c8748375065a21847ef82531a9608fc25f836514120d7e1af825910f9033619580cd08cf20fc8c7435f84e23d2c01b80b506220b347ef8407065a21840078253097e121c241847909d6223c3f6835f1cea0d941ba815313ca38dc19884090e6a20ec88287d686bf09c47a58fdf001e002c1af83ed9c6e057c7dc840707da119a1afc10b01123f7c1388f4b080e003c06d81630b960d7a203c6a90d5a101c7ea435b86560d6c4e6839513c90d7e1388f4b006e0b347ef840906be1ce2204c283050a3f541e284078f663f6a1afc6cd00d220ec42191050ff24a0c81d8409080e14fc2a98fdd1e0618347d6434f816a0cb40078fdf04a6352c1388f4b047e12fc24389ef069e1ecc7ed835f1f1a11b44ee839514120c6c43e83c508d2287a236c7a506910fb60ad85a31b8e3e741668dec869f003c05a8fdf04a608fc4f78271090e11b2196c00f1fbe094c1388f4b062208fc25f848710b22224474832d069e13ac4f783ed0e1e11b62cb815f08cf4f0c1cd43ed9a9609c47a58fdf00163f5439a83390e6e1ecc16780db007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c409f8e771e0e096c5fd41579efa021c7e88eb11aa63f240ab8dcb0ace153c7d8867d1f221e0c4688f4f00b240bc4e28fe11ece1a8416a88e491a3021c7e88f7d0a9e3ec433e8f910f063f240ab8dcb0ace3ac435282db11a223947b348d1810e3f440ab8dcb05b63df42a78fb10cfa3e447588fc903fe159c946808505da08849228b171fba15a43ecc7311f791e0e36686c71ece3f74042876785da491233ec54f1f62021c7e88fc902ae372c2b38f7d1d620b743b38f4f13e2387c33e8f670d8e0fe47ee837322911d9e0438fd11f92055c6e582dd0a9e3ec42b38f7d1d62354c4e28f670d9a1e0c3fc88e31e3648247f08fd70d531ecc7f2454f9d623f240ab8dcb010e3f442b380650a9e3e4416e8583a36a41da2a7c0871fa21b2c7588fc902ae372c0ff8567006a3df46a9854f1e9e01648178fe10d42242472382d51e0e3d9c0408f1c8a9f07fc66941579f92055c7a786a91f62021c7e886cb0a9e1a947be8eb10b061d047c887671156238c37a82cf1ece4bbc7ee87310e5a21c47de4767810e3f44365804d1efa188c7838e871c8216040aa8fbd09ea39da3a0c2d91c3d160e16483050b051aa67e481571e9e153c7be80871fa23ac435482c905de0c147b38e231f211aa67e481571e9e3ac40438fd11efa01342a7856f0d521d047c882d9078e30343d787670c2d1d0603c80c102b638ec0aa8e770196030c352804104d23a1c783816f00ce1d041678f6725de509c69380d516ad1d064ef84610fb2493c46f91f11ecd1aa603c81610b6203047ee82c9060a1b1c2c1ce1f1f21153e0438fd10a9e15847d88fbd0b3a139e2d88fd7068f1cb47ee41579f923df40438fd102ae153c2b08fb1137e3ef20abcfc902ae3ec42b7902c82af3df466a8fd7010e3f440ab821f8e663ef20abc0871fa21b2c3618f7d05f6392471d804d1d6216040b081571b22030473b8f6700ea09ac71f8f06837b46c47b340879efa139c35a8eb1010e160c35481bd1b96330497141bd9d62139c04386a91f7a39dc0de821f068e4b9c2c186b50e0119d67878fdc868f354c36f87a91f220b4416b8f671cba3d3a10fc0870b063ac42738e770d523ef40de87a3006a022435a83471f621ea48fa8cf90f3a3e4410f8fe119ca20fa1a3c6d10d8a1c020dec145006a017c164830705fa0bc47c88f4f1ece0d1c1e380970fea06f48b58f07050a47d433a8fb10da315344f346a98b0639dc2cf87a91c763e4401d86a91b960d1c36882c905fa23547a746d18b3e38ec35a8d791476359c3708fdd1f623d9c16887408d531ad48cd408789ce39dc35a8eb11f92021c6e58cc1009a161c18488d11f623f74284806b0da20a042cf8c6502c238ec7b380c10076032c13580751e0e46640b78d308503330435a858725c5021e7e484e71cee3ac4044805f006a07fc043828105920c1c17e8f9104523d3c1e388d51f7a348c2b1809901421fd47d8916b0ada0a1454486a912c6058a46ace7700be167c71d93e10fea45ac14188718b3a3f5a140ce770d6a0a042cf857f1476359c71d8fdd1f62154478842819cee02247de8d230ac602846b38fb08143017c04c87f3232646c47878f67242a3f72043ceb11f9207fc01a84e71cee017c04480871e0e020c0408fb11ece154436c828110e2348c05048718d6a167c2bf8a3b1c763c447ee42818aa200d402f82c9060e0bf493e89e71f223d3c3fa8fbd22d6167c2ce82811c760cc47eb40879d623f240ff803509ce39dc02f80890352088404382c9060e0bc47c88f67037a365c04b8e3b0b3e348a043c0891f9216dc7a7873d1ece021c16686df0ada2c5c6bc85631f791cf673b805f01121b840428d791f624664691855124b116de0448fc91cee48fc71d81410e06021c30a91990dc22a346bc816289cf3ac42db801300f601cc03f807d1e0e372c7d88f6703e200d42738f4f1efa0bf47408d8b0c023f2443885510e7a46748d645b78b6e3f24300c7a31fc916de6a985b71e9e1c0c7d890231ece016475886011b9600d40ff85511efa0bf47408d8b1fe21cf60318d531e1a02647c8813f1e2647ea381c56d2059180646d8f7c8b6f3ac42db8f670b7b46147be45b79efa236c6e582cd0b6e3ec42b691ff0b7e16cc2f68fdd1f7a1b4c3978fd719f20c1c7c885bd23da158c49b8f068b6f3df446d8dcb059a01041348d530a121b640f48fbd0b3e38ec2dc8fdd1216247c2a88fc90f523e442ce8fd70d520cc414187031f2e20ec46a84010e7a3c1c2db86010c8d247e166921a921707f40ff895b1f2107a636c8f7d11b6372c16681e90a9a483a273cf7d11b6372c16680370d6a004c03d807f1e0e3ec46c18fc90b0614820f4cf7d06f23f4446d8dcb059a07a41838f91121614fc2a685631f623f248ff85bf243e181c2f68fdd1d62139c783490b86f23f447be88db1b9607a41838f91068e0b3401b8063013a1fd43f9916b202a3f844858eb1203615b4434490b86f23f447be81e9060e3e4446d8dcb006e018c1668347013a1fdc8ad87f522d60f1c1408285065219d448583591bbd21a63a48fb08b7b3df446d8dcb006e0b340318347013a1fcc8c991051aa617b48d68fb10b7e16f47ee86d31d3245bc7834347840607f47e4921f1d6107a67be83791fa2236c6e582cd006e018c48f89790ada160c7d88fc91b063c1c4bf8eb100ae) (ReplayFast.packedGroup 6 0x55c089803d1b9640b47a78037202a45ac46f932f1fae1cb47ee81ad23b61ccc08c41ad8aa6159408cc9591f6100f601a8057265e3f5c01e872d1fba4bbc7be403d806a406c7f081130d423d9c8168f4f007a11b44f88f071b96082c0d6403d806a086c8168f4f1ece044c0ab901b1fc200f46e58553006e3ec480a811910763c1c882809e807b3d9c01a821b205a3d3c7be8057265e3f5c0898157043206b4783809f109245ac141803d1c76056c06241ad80ae1484343817300ea06b4017403d806a086c10c902d1e9e3df402b932f1fae044c0ab901b1fc20a0c01e8e3b017e167c2a7421b822610cc378803520361eba01ec2fb02b63d3c71d803d2029044e01a8f9102263d3c0e0c08702bf0be47be41139f22044c0af8f6705da3df20d6c0571b1e44d20afcf9102be044c0ab803520363f843508d510d9a3df41828dcb006e018c0d68fc923e20ab446f88dd11c645ac88287f911820a14155809d078a0f34264831b03f2104a0d6c1131efa0c146e580630d9a057c0ab803500ae354c10d932f1fae087c1f1859f02ee05cc71d86631e0e0a0c7268fb1038220ea0afc113006a354c7be83051b96159c2a985651f923ec47de821b07c605dc331411382263d9c0d68dcb006a015c0af83df0a421e9c97943df82ae00d402b8fc90a963c1c96e910e82bf07bc6698461249e3ec2089c1ad1b9600dc0ab803520363f843508063022607bc10d8fc90ace47f48f841139efa06b46e58063006e055c01a901b1fc21a84378815f1f92159c8f882ad11be0fe43d5916b09f2044c142415f82be06b46e5803500ae354c290868107be154c7d886030a790f7e01a8057265e3f5c0d68dcb00c61b340ab8d53162e087c1f1859f02ee38ec33182831f6220ec0e081731e0d057e0d68dcb02ae00d402b801f02be3ec403f917d07c6067c1ef8fbd1a46219c9a2454b8ace07e458b43e380ae45f40cf83df0b3e092a0afc01f00c61b3401b8157006a406c7f086a10aa62c5c1f18fbd02be39dc03d8f07038220ec8d3917c82bf3df40af8aad028223520afc13f02be469471d833110e10f8e3668037123d06b61348157006a015c1798e8724c6085c7b38f0700ba01cc03c80c51cee3ec47be8509206e056c7de8e3b0a9613d4065803d162e22940d6921882af00d416483e31f22021c7a782db059e372c1798f66810f1b0c80b4035810e3f4401a8f910b06055c1f1c2d90cf9055e33a8fb10b060f8c7838811006a3e447be80871fa23ac40ab8fe10cce35cc6e58f67009a4bbc66b86e59fba05843ec41578b0619d47d880351f22055c0438fd11d6248146e5902d0aa641dca0f8f4e8b0719d47d880351f22055c0438fd11d6214fc2c28dcb05ba01942c143e3806a3e440438fd110221b9449183e29023021c7e886a50cf90f8e33a8fb1006a3e440ab80871fa23ac43728f4f22e2210c3fc83e31fc248146e5855320ed0f8e01a8f91010e3f4475886e51e9e45c48b588df0cea3ec41f181571efa199c78d8dcb0a960134779874982c23ef2372c6751f6200d47c881571efa021c7e88eb10cce372c17d929e8ceb055c2b586750cfb40b47a7467582ae15ac01a8f911efa021c7e88eb100820b6433a8dcb009a48147f0867d1e0e35cc0f98f6724d21bb417795088cfb3bcca7b81610dca24947de467587c600d47c880871fa219d47b388e513e119d60ab856b1aa611fea13902b1a4d0f8e01a8f9102ae3df40438fd11d62354c36586cd0d8e3ec47b38fdd0ad627146a48d2725de0dcc7a78f070bda372c8a4917100c207c40b783f907c500d67be80871fa200d412dc6cb0f063ec201ac1571efa021c7e88eb11aa6096c7b382ed0cfa372c23f80351e9e01643618d59138a3c74724829b1f6201f40408e3b067a154c73b8f07199e05040f8867488ff3df412d8f6705da055c33e8dcb010e3f4416d847e8cfb01342c2821d1e1511fe0ab847f0f423f8223fcf7d04b63d9c1768157010e3f4475889c11076205423f87491b96013433e47498a7e0bb42a98fb1251a493c69392391e0d11fe75889c122d6237c04388a31fa1096e0438fd11d6209ac12d8f4f059e24244858dcb00c611fc0298e3b10223f844e0883b10861fe46d9903b1f7a39dc3a4897690231e840ab447f84d6096c7a780871fa20b3c484890b1b96018c758804102ae35444088e3b11a23f8435f85210ad615f47d88fbd200e1b4423f8db291a3018c0438fd1059e3ac44e0883b10861fe46d98fbd11a221a2408c26b04b63d3c0438fd1059e24244858dcb0d4a3ac44ad8fe1102227024adc0871fa20b3c758804102ae1afc290859f0ad63ef47d8891f86f21b4473b490b9d6201040ab8f7d009a161490283052542087494f80c312d2277c7f08e771e0e017471d89c10196465a484c25b1e9e055c7be80871fa223946e5804d060a19f2472c0871fa2018c2a985651f623ef4468c59d1fae234419888d58b3e38ea468c0871fa20b3c75880410542230441d9105055616c42d9834c84b7096c29f902c8cfb14fc10e80c3206e153e03c8fbd0a963ec212dc6c302ae021c7e8825b05aa466c6e5425b9efa016436182f90536354c14e91fb1ad23f5c7248e3b205e3f840ab80871fa23ac412d8dcb0b0a087481b821e84b71a84031803b0dea0ab446e88e307f244143fc82ab013a026c81d835903de)) (q (ReplayFast.packedGroup 6 0x21478b89db00d63d3c0008fa1227202867f0803d8f2e3f92014c53f00023e8400d8dcb00723e44370852300ca00a4a6693cb26be0b0473b8f07276607dc01e8d2324b100f62c482270c2a2cc458681110bba2a32014c5bd1f22006c6e5806b0a7e00f4014406b9aa60b5c7a78f7d00aa3a046c5836f07b2444a01ec01b1b96019429f8f9100023e842c48fc90a4e2294456913f0ff635947608fe120963d3a014cdcb00ca00047d080391a46495c04d401b84e601dc02493cb06b2006c0b681730a1e14fc2bd802f027e04847d880c91cee01ac9208526803701dc9e586e1288a136c6a98e851e9e3c1c745842b003614fc2bd8fb100de00a201ac5bd1ced00a60008fa10a4e229489f8d6c8037012413980770dc251141db802f092a4f2c26d8d53260a27dc99940019aa600d402b80011b96006c7d8803d1fa21ad490f85871f92406c7f080a11ece1b847428c6505e601dc17b82c3288a3d3c7de8f91018605b40148e11079215248cc8c8c814300d401e8fd1243e3f240008dcb0b0e006c7d882a100e21b64050816d1e0e46647be88db21b20a041a69037042e14b47c888ad08023cfa050c03d1fa20004043cdcb06123df201ec0011b9600f42c0801b01ca3df40438e4b1ecd021e01e80a11156238c0438f4f0d4a14fc16791f081cb021c7a780011b9600f42c08fbd1efa0de44968f66814302840008dcb007a16047de85851f9214fc00d8fb10d9600d431184f51e0e39dc28781551ef902860438f4f0002372c01e85811f7a006c7d880a111ba464c27a8e7706f23d9c1778f7c81430b240438f4f0d4a00f429f801b23b63ec2043c03d0002372c01a80871fc24e441f5904b21ca02ec0d04087807a14fc00d8fb10d9600046e585851f92021c78386231156238c2c08fbd11b21ccc1648fd70faa3df2043c6c30002372c01e853f00363ec4365803500ae354c0b98075041645b406480871ece0ba405e829b053a442c09f831f07b2126c21189d723ba39dc1ac9242810f00046e5803d006a05cc10588451fc21a8403a853f00363ec428182c905a6021c7c8401b8002372c660856f007a3f42000c0011fa202847a7801b0e063ec200dc03500023f440508f4f06023e446a9805702263c1c6ca8f6705a2018c135921f1f92080c13881811aa214242a8815f1cee034c00d8e3b019200cc6be87db131a4a8c3fa87f30bde1ff4882922107fe0fec0b8902d0afe3ef40a380e501ce12a418d848482bf02847a780011fa2354c01a805702263c1c6ca8f670db2487c7e4855106023e4416887071fba1b6c7be82fd247e35e471d8fbd00661b42089c03500023f4490f8fc901423d3c1808f91040602246a981a9044e044c7d888f11ece276c175807d0b6e3df2089c0011fa202843818f4e814300d40008fd10d6a015c0508cbd1f61028601b803500023f4490f8fc90112154408982c9059a0b5c7be8f671f224614370808f1cee35e47838d2303f21cf40504113806a00047e8921f1f9215440328523006e044c783919903f2386a089c15f1ece00d40008fd1243e3f242a880370112023c0408f910406044c7f0901b0afe16f473b8d2301423df20afc03500023f4435a805702be3ef42bf852082bf00dc01a80011fa2487c7e48d830db23c1c3688e7700f607a2089c6ad006e3b041e482d722f100060008f6702263ec401e853f011200d428e815f1f7a067c7a781ad043601f40408f911cee348c78384f5233a50420cfc0011ece044c7d886cb05b600dc3688e7700fa06b20afc03d0a7e00d42be859f0b3a3f2471d8fd702be3d3c16d8e4d03de0ab20afc59f007a15f428e80011ece022401a8057035a086c00f8081044e241c0cf4001807a14fc01a86cd05aa00040e087f50fe645ac8c9815f0afa15a42cf859d1f923ec471d8fd70c460a0c783820d1e9d057e01e851d000200d4130815f1e9d09867de81c10fe644143eb83590fea45ac00082d5011200dc46083791efa0ca43998fe51fae13e42d18163074d070603182d5007a14fc044803503823d3c01b8973013a07bc130857d1f920ab60fc8f0702e6015c2cf8907226909867de83791a45070600081c10069057e0af901680030b54366803d0a7e00d47c889f11efa3d3c13882ad04c238ec1a193911fc21a8478d846d11ba3c1c8c980d30b3e14fc0448d23236200047d882030ad63f22156c6cd007a14fc01a87f30ff24414471809f1e363c1c7f08173272243946e742618066018c29f8db31e1a0982089c085022509867de857d1f9106b60d68f7c84370b9c80b41ad806a015c6a981ad05ba0b6c7c88f1d1e9d06b60898fb10d9609cc01e853f006a354c10d8fdd0dce0dcc922876705ca3e447a781ad006e3f242be8fbd0da239dc156813f028e38ec0698261058e472a156c0372789086e0898fb10d96022401e853f0de200d402b8d5304363f242cc81ad1f220bb478e8f4f0b3e38ec1568f0703f2188c8ce89a2855b09cc01a805702e6357420d82bf06b2289c94e8e76843700f42be87d8835b00d41018cd31e9e1b0c1728e49133a38ec7eb80331ba9044e01e85691f7a044c492415781a638ea089c11302330b249228f7c8227044c7c887671ef9044e01e85691f7a15ac7e48d5304063df44e283731e9e452401b83f924d23f8449786bf143616ec3a2403d806a015c80d8fe10d42) (q (ReplayFast.packedGroup 6 0x3f842f686150d5646b403a81730a1e2294075913f017900f601e804f00023e8404c8f911fc21aac89b85ed014102660148dcb006a01847d8804f00363d9c0008fa105fe026205ecf1f1c7502860148dcb00363d9c01a80611f62013c0008fa1010e3ac401e8099a0e23f82043cf9100363d9c0148dcb006a01847d886d91a520c0c259804f212a3c1c5a38d5b2562451a030c6b70dbe4ff2027c03500023e8429f86011f92150c7d886df009e48947a7404f806a00a46e580011f4218047e485431f6215547de8cc71c7614fc36f92331fae0cc47be816124de2b6435980491fc23ac41e78286806b021c014c04f00363d9c03180011f4200e416880350052213c3fc88ab1e1a02747e481f71e0e47d404b4035806a3d3c0008fa10a7e151c7d886df022500a600d8f6705a2018c0008fa1007200a444b88a10ff63c3404e8fc903ee3c1c8fa88688053006c7b382d100023e8401c80291e0e19e428b402980023e840148fb1006a3d3c8fa8fc91aca3f8403087091d61018682582fd1ef900a601a8f4f04e2006c7b382d100c600047d08039118635ac9108f0706b20fe403088ad0ff63c34014809d01363f2475881ef027e01540b98099026e2fea04cc0351e9e006c7b382d100c60224691808f0b121e4c7be4061803606f201ac03500c21fd4037d13f00dd025e8d88fb0811f3d9c7ee834d1fe501be0008d6d1f41018600d8f6700023e8401a82d100723c349638fc91e0e47d47d8801b1ece39f44a4403580363d9c168806300023e8401c85470aba15647d88fc91f7a47d42d98f070f3a10047f090151076441415385b10699006e00d82f11ef900a62a3907680371b840008fa100363ac40148dcb00c23d3c7be91851cee017c01a8f91092e0b5c29f85470aba1c047d88fc90d6652bc0428fe128fa20fa01ac0611e9e00d40148dcb00363ac4047815f0f3e3c1c44e8fe102de204c66540619efa01840148dcb230a48fc73b81411c75018603080350052372c0008fa100363ac402186e11efa461473b805f00de1fd43fb913f22d645940af8f91012e3d3ca10853f0b1215cc7e48fb10dd23c3c78394491fb9025e16b841e80df00047d08099012e14fc2ae94211f923d3c3d482d71f2101ae0428e6080c301847be40658c6e08a2030c01b1d6200047d080291b963ef42ac8061006a010c8c28e7700be026423c87f480c316f469140358052372c00d8eb103fa07c47c8808f1e0d00a60008fa100363ac402186e11aa63a1403b94451e9e4f2c1ac80291c7616f473b80cb006a3ef40a18f7d25de3f7403080e706623f5c687853f0af614447d840618ffe226c3978d751fae14fc68740358b1a48cc7eb83311efa16340008fa1206e11847c883c7050d00a60008fa11aa63a147a786af00ee4f2c370944509b60fe400d8eb1008e00d4014918506fe0dec0a8838315b24c1405e8fb10a7e163c0e28fc91e0e01bc03040358b1a0572014ce77008e01dc370944500363ef401480351f6249cc2bd80c308c2493201acf0700ce00047d08d531d0a3d3c35786e1288a0fe403b801b1d62148c2a080611f92163c4b08035018501868cc8e5e806b006c7588223006a251a014c04700023e846a98e851e9e1abc370944500ee006c75892751f62150401485f0806b00047d085411ac600a644b91931efa0dac9778fdc80371b841398d53003617b40148dcb09fe01dca22804924e63f249e584db233205cc105850f084200bc08f8323093603641229134805303247de80011f42354c04480390ab200a47838061006a3d3c18089db20963e4403e8fe103ee348c128403580523c1c0648fbd006a013e0728f90806b00047d08559007205c4050402981923ef437082731aa605cc047808126be3e444ed835900d63d3c0148fb123ea3f24101803500023e842ac803900be0514801809d1c761fcc027880124c200ba014cd530102276c7a7808f1f221b849af806b02e600047d080c91f7a156401c808904e6148c0329003117638ec73b8d23009e00a404d85930fea083c40140c980361b840008fa102d2372c01c80c90a7e16242b98fc91f624664032808f01024d7c7c8806b040602743f991931efa461490a8e7706d63f72064c1691b96006c2f686e100023e846938fb10a8e03247e4879d1fc2055c783814700023e8401c895f02e34b1c16b828e82af1b840648fc90f3a3f840b48dcb00023e8400d85ed1a4e3ec42a392331aa6023c040935f0f463e444ed806b1e9e0f246728c0c819305a46e580011f42006c2f68d271f62151c37092331fae09cc6a99199011e02049af8f9113b6032403582031e9e39dc726815682d3006c2f684ff0b1a49cc7e4816d2331057e0008fa10f521e7c7e48d651fc1006e00d80e58f4a3f92014cfbd028a042c0008fa10ab2022455681691a1e0dcc7eb872f1fb9006e2de8e770052006c6e58f910dc2032478b935f05823ec478381f701ca0b5c0a3cf4f022750847be40e580023e842a38c1f12de2c5a064c6e124663f5c7c880011f42354c03580c91f620214a138d27249e276c26d8f4f01ca15747e491f50c0a1e742ff8e8b091212541db8fe124aa0f2471d8355132103960008fa10e021acc89c8fe081931b840008fa10072151c7be837328423f743808f4f06d61acc45285af1fc100a600d8dcb1f22354c29f80291f62) (ReplayFast.packedGroup 6 0x6c7e885571f7a15147d8804f0ab63f242af8dcb002e084c10c8f071d6245c441d91051d323d9c01e8f7c802f00747c880150a7e00047d0801b1fa2155c7de85451f62013c2af8dcb00f2156c7e48f7d007a05847b39251017e3ac400b91711076441474c8f070c0e16cc90e401d80363f440008fa1002a157c6e585571f7a156c7e4853f043a25747be401580023e8400d8fd1003a372c0218fbd002a1fd489f8f34802b006c000801d006a010c2ca8fbd1b963f4400a80291249005600d80350002007402185950b36372c01f8f911f423f442cb8f070c0e00e400a8fbd269239dc04e8db303de07f471d89ab116100fe00d8001003a3e846e580391fa24a6400d80011efa00fc7d080150e863f42021c01d1b9600540008fa100363f4435180430fe61fe48c988e30a52021a021c01d1b96005401a801b1fa200047d080430ae216cc29785331f9239dc02f8e451b5e3ac40f781f9257a3c1a021c0011f4200746e58015003602cc7e8402980be259a00ecf7d00363f440148fd7043e005401a801b1fa2000400e8fa0805333547a780431fba4bbc7b3802900363f4436680011f42011400a80350d523f848678fc90af2025a021c01b1fa200047d08015006a1cc47de801d8b1605842ba8fc911c23ec200ac03500363f44000801d1fae01847ee80151b961cc47be8fbd0b160dc200ac0431ece0b2400d8fd11aa60b7416d8f7d1f2200547a7404380363f4416a82cf1b96010c7a7406180363f447be80611ece0b541678dcb19aa3d3a030cf7d0592006c7e88d5300c200549778f4f05b6372a00ecf7d006a000400d8fd1003a3d9c16a8dcb06e2162c10f401d80363f4400e8f4f05b6372c9778346803b0b2400d8fd1003a49141a3406180363f447c883e112610076164801b1fa200047d08d53003a004c03e8077010a39dc6e58fb105ba3e446ac806f06860cf471d8ccf00c21a9a037cd59052e0a6c1eb86810d06459c160832711f900d601a8dcb00de354c164801b1fa23df416e8f9105aa3d9c16d8f4f002a3f5c3968fe51fba04641b99327002621e420a84191ab23c5200ac6bd068a35a414c801500260f741eb82c522ce1a2419388fd057d01be0008fa100363f44351808f01423ec403786f50f063df2037c0a11f6200047d080351b9600e400d8fd111c61fe403780991f7901be00d8fd101423ec4273806f0b4238ea037c01b1fa200047d080351b96237c89f88e30ff202847d88b55207601bc7de40a180023e8401a8dcb0036364c7e8408f806a372c00d8fd100023e8404780a10167364c7d8408f811e3ef40008fa1006a372c01c801b1fa21fd489f91888143023c7de80011f4200d46e5803900363f4404cd3491cee16fc492408f9f2200047d080351b96006c7e8809911ba238c83c91051f621fe42cb8f070b6216cc73b805f1b5e023c10189371a4d02660008fa100363f4435191db010f1bd40278fb080df16cc73b404f80363f44363894c807f006c12d8fd0806b3df4037803f1f6200d47b382ef284638ec0278fc900363f440008fa1123a1b8c3a4404f80363f4401a8f67007e3ec40278f4f05de1b2c03b92651d62021c3a08f90810f00d47b392ef05de00fc10e92a1206e1712037c0351ece006c7e882c900de3d3c16c8f7d1f224bbc7ee80871f92087481b87d8810f00d47b3801b1fa201bc7a782d91f220bcc7588f7d25de3f7401f8fb10d9600047d08895112e464c311836b1e0e39dc108887a80df00d47b38f7d009f364400d8fd125de1b9201fcf7d006a3d9c69385ed0dda509c03b827300023e8400d8fd10d460bbca118357249e3c5c73b83f9247600f47e4803f1d62225445087e9009e012c7a791711f224aa478380671cbd013e03b827312ea00bc0e983b726fd00fe024816d005e05dc309403da8460bbc78b923b06de0d6492783f90dda0d5c73b8d270bda01dc139801b1fa2269c3038eb11e0e05bc033803d1f2218140f983b7037e00bc40b804b22d645c47a7403da84638ec06580011f4200fc2838d53126a484c7a7813f04d21f7201ac0351e9e00f47eb804399aa3df201ec0351e9e012c00d8fd100023e843998f7d1f7a0bec4df8161206e3ec4060803d227e1a9c71d834326ba444414b403d80e2229493f403580363f44167806f11be00044258fa0805300047d0801b1fa20b3c441401b80023e8400d8f670052372c01a804f007a3d3c7be80431d62021c10b809924c6031403c815b1f6238ec8d8920d1ae9026600d8f67007a3d3c0148dcb009e00047d0857b225a3ec2043c0431d6200f47a7804f0052372c00d8f6700023e847c882cb01323f24043857b1f62112449c8f06810f00f47a7801b1ece3e4416580431d62013c01a80291b9605b40434099807a3d3c00d8f671f220b2c0148dcb00863ac4024804f006a163c21780879fda3c1a021c01b1ece00f47a7804f00023e840218f91059639fa021c04f007a3d3c0008fa11ada227447b879f1fc20f3c33b403d807a3f243d4804280c302cc7ee40438052372c01e8fc91d763c1c0308eb102de00047d08043009e3e440f99141128d01860148dcb007a3f2475d8f070b1e34a4027803500363d9c18082191f2210b40628401168630442238c97073a3df201ec0291b9600d40308fb11a5209c4027801b1ece00047d08619007a3ac4180904b010e)))) (q (q (ReplayFast.packedGroup 6 0x3e0c2008efa82a705549e741518716088c8f08b2c828f1e5c3d286f70df205b403a814707e634a491f833d052612cc06083f102aa0364604414780ea1be437b816d0f2e1e9436e86db0dbe0c0c0a38151059640d48198ebd1202407a0a8d0ab215a3b8480780f92145051609b86df0db61b8436e86f90f4a1e5c0a186f720c241cc83a814502da01d4767890120da051e46d88e702c217120a2c6df0dba1b8483a90611e4e10b4202812e82871e5c3d286f70df21b7437086df210a414c84982cb08063ffc09783031a5210b41d884b302da0fc209bc6f90dee307209ac635236d04be37b8c9e823f50f442341198c9a175c2e041158f2e4482089c071125246c207dcc8b16a6061c5d540f9879e4d8207ac2ef288903ae1e78759050900760a8945e8007000c00e401b8006006a073c0030e69034e00180d281cb000c74640d180061eea066c003205103260018a10817f000c4a740bd800603d205ac00301f102ce00184088143000c3b0409d80062b9204dc0030d7102660018a74812f000c537408f80062992043c00314c501e6001846680d3000c5284063800628da030c00308f5017e0018a30809f000c09b40458006289a01bc003141500c600189fc805f000c0eb402b80061a6a005c02f000700ac00180310782002a018c0031efd00ae00183a10015008626890fe8017002c001832d0061002e010800b12550086001802112fa02d42fa4021804227740158003070227442618037045a0cb44e6831b29862224445887d104a011432482b6808b09c4001832d1e763dfc4e68277048609044c9818107861ed43d983f513a9008600180210057000c022802b13b901164d0800b125600dc262800304e613ac44490f121d628643e4872513a100de001827504e2128425189cd01f625f2015c32d12a1008626c8a0e803312d4433400f9f5643cc86f400586365252001c003000a09cc13a8271047e443466c8045001e27744f183a3139a25f412c864922963d4426389a109d6222421390f121d650cc20584db13b1003e001800f0bb2001434a868f04e609c41ca8f691ea23efc00c802100563f64397872b1fbd008600c800f072a176434a868f004202e4395935680573efc09f81631b9a168c1448fa28033000c00785d91f7e35541388f5104e63da48868005027e042c0aa81531b9a467c71e85a700323e4c1838fd30aca1aea00cc2731ed23734031803304e23d44219831300321ef47f184b7202a0f244218a290ff2173404d40199aae1a1c00c87b7224a0c448038cbd1f65004607e865502562c3a001c23f001e17640088005027e1a543478273004209c40278153005646bc2e293570a7e0c4403080031b6a36dc6ce86d300d20d741558849227e35b403c8dbc800714fc139827100063ce4732803700be026c3fa913f1ada3d5c03cc72f0e62168c2b68fcc800714fc03c8e631fd6000c78c40798a7e00dc1448feb1cd6168c2b68e730e6639c2030c27304e23d0c6e08e6f1eb625cc03486d306ba3d32015c00f009e03f40a985d90022001409f868700320184892849d0f6a169429080db00561a6430485eb0c8e19345268997098e13ac4458a710c9253aa030c68704e6006413880d11a6a34cc6a18cc500c20a242908d3e80c314fc13982711a6a34cc6a18cc512e61fd489f8d6d1a7e27e42b687331a8d013e00785d9002200148cf87b5009e27741ca8a0900c244940b18235021626c4267845880c3013c007800513ba0e54504919f0bb2169c00884bf00c2042c095845880c31a3c34a91af0926003c1ca85d900420182027c00f0bb2169c8cf80110d2a1a3c0108087072a013c24991af00f201862e3806126ae19542b684e108be3a2203cc04f097e003c03c810b025643a412c84eb111243c412b89ba809f003c0438395233e1ecc3da85d90b4e01e400880050bea449412c8235198a013c01093ed0456003c09f868704e6006413884eb19be353c69a8d3311121ab4066887d078a0a1442187f912e614fc2904087801e01e42ec801124a501e607f851480ef176407e85aa80df43ac9b34011801e056c0aa8161000a04fc34a868f04e6004432185a70b8e34d467a8cdf21b201a40658d470d9a1cac1ac927680230044007815b02aa058403b80618d2a1a3c2e291af0f6a4492008c00f02b605842d54005847e01e4030801104e609c4037848d1abe00143e087971a8d01be007801100c2021c13b868f0d0e1a6416483a300de04540ad87b5233d01be007815b02aa058434a868f0d0e46bc03785c4810f003c13a827704a61d2a03cc2c90022003c030815502b613e40b086950d1e1a1c34c82770a2a16ac1d180770f6a001408a91af0b89018643b8010808b4e2c00740118592003c3478687008a05840ad80110e02161c2d340118022018203bc68700df185c2d3406184e23d42022c27104e61a32008c0450021013e26184c5135101161678fd280871204a61403f89a220f201cd0eb21e200e412a403d8c6645ca01cd32d1a3100a69278424803b1f3c2588a64803704d4097802f15ca521a00bc4230842126a00ac06701961f72000c0011f42006c7e880150a7e15142ab855f0ab63ec47de8dcb1f92005c7be803d137e062a00bc01b1fa200047d080150abe372c2ab8fbd0a8a3ec400b8f4f137e3df200bc01d1f22005429f80011f42) (ReplayFast.packedGroup 6 0x13ac444889121d6221c3e486610e3e172c2e7945d14c1086e9a58799108d08662d1884684274e2c4a1420f8ca6210426c90e92712034c282420d8302431a0e0c71f025a0d7a0dfc1bf133103a69c490e901d2077404d41bfa71606fa022c4df008a09720dfc1bf038212f44a185d30f9e47bc9b941c1833e3e6c4a541bf837e067c0e0894b14b6131c8728a010942075c4e481bb0e1a16d45208a171112082e23081fda0d600e40f9c2b10755075e9c490e903ba075a0e0ca4f038207a62e98942838343940e041d781e2026a0e0c4c70cc2234c44981c0837f06fc4b84125824a4eca0dfc1bf036206cc0d489bd146a13744aa41758e9e4482051c0a309b212bc119934b07b6360419f83a5093605d402241bf837a26640df81d70a1214342fd87eb119619840f4804b149d07a64d993530ba6249a0ebc5090a1a17ec4598893098e26e4512876522420706a6189f4837f142428685fb116620e4a6741bd833e29ca0d6c7a10f4e1ef20d3c4550225067e3e6910c83171f343354171834e17ea0b6c15302d317dc68c4035846a1934132813b1a2a00d4394916f26d905863e68cd88137063c04d415f8a1a142c4408d7082bb18cc8aa415b876250ea0abc64f0ce105563e6867082a708bc286850b0c7e20e412a4147828e042c12b8837122e49e42ed945c82a302dc0b141478a5e446a0a1ccdb111104de0488445041104be158845f09b652f41b4838a823b131c18d84a10551044e1d8908881f3142c286887e8197127c0c3942881871c4401540bd817a206406c40c1813a1412038c655009e08cc4a98646809712bc87c40358bae170a006cdf5191d002609b86f70dc21a043d187a50f2e050c0aa80c3001200d400690631dc641c4852902d21a60572006c7a30f4a1e5c01a86f70dba1b84340800d20fa3b44480906f205a3fbc16b90d31bb900363d187a50f2e00d436e86db0d8a0b2c006815d20823afc0a389010806408446d8e8306ba044a006c2d10f461e943cb80350df21b740258e151b5224042018df9001a04ba025c7970f4a1e8c37b86f90dc21b6c1818d2900960cf41a0815326620fc4097848f054610ec0a8838b18d201d41ce80c0806b1b74370907b2162435c16582d1080640fc01a8e128013030c0aa81430a121e5c3d281370dee1be436e86e10db61a04362800901f2056c83390b5216601c490b88a5227e032c80c8d6d02ae434c85340cb80e2485c45391f70de248fc72b80cb1be607fc45b40cb84f201c4135808900960b8c0a988531d2643c41ae8e3f0196533c08e415b8012030c0aa81430f2e1e943d181370dee1be436e86e10db6056c84090db05960b448278e19247e0c0c694804b1cb20cf41a0815307e23a54247835d0a22054409f93c882b704dc3d2879702aa030c00480f902861bdc37086db0d8a056c7b2400d889a0034695415b8be601c41658403235a22644568851055e1c94826902d218903e636e86e11dce3b4c77782cb05a2100c7618dab006b04bc1818d29001b0d04998400982aa050c3d281370dee1b7437086810d8a002400690d3006a3b2c6d282cd205a3ae201ac0351daa0b446d64035806a368416b902d1d6900d603885f30e7e100c0af400d8012030c0aa81430a121e5c3d281370dba1b8436d86c5001a3a741358071006a3ba47728edf0e7e485c355815a806b0b2c03886f70dba03e46458303088a22dc762400d806a3b2c76a8ecd1b421aac101800c806b01c40b0803502d23ba46d29217241a35920b4c07105a2111445b8dac82c3369c1688ede806b01c40b082d11b5a00d46d341619dd23b7c01ac6ab0ead00260a18009006903e61f986f70df21b8436d8d2900960cf41a0815326620fc4097848f05460e2c6384035828600d403887a50dee1b7434080f921a6058445b81ff1b75058636e800081f301c407c9217114a44fc6b18f8081f341c485440358186050c3d286f70df21b74370803520d21cfc0b0905f0d561f9407c800d077a3fa40ff83031bb1058637086dd20d217cc3628e471e4a0584454916524ba18946ec81ef00ea330a0b0c6db0dc24194362852b06d6376446d8e8e806b050c004c0090dee1b7401a40c382aa050c3cb87a50f461b7437080c320b6416482a905100123b22061c15502861e5c3d287a3026e1bdc37c86dd0dc21b6c36281611db6423484b82cb05a2391c8048de91e620c0c694804b00ea12cc06183f108a6123c09784fb0e360a8c21d8c6882c3050c0aa87970f4a1e8c37b86f90dba1b8436d86c502c201c476b90872116485c0b488b7114a26b40f78363227e01d46b180c3009a420a0b0c15502861e5c3d287a3026e1b6c36282cb05a2100c097816102d240041818d29076237820b4c071242e22a445688bf10a23474157873f0e4a42720b0cde71bc6368c004c3cb0011057e916921682af09ac1668df11be61cfc35688d682ab1e9409b86f70df21b743708681022a4a540aa815702da10b4097815f006a103477c415f85964b520aec15d1bde0b34808415d85960b446e941558d021be408a92950f4a05540abc7a502ae04da0adc8d71149055e3708dda82ab1bdc37c86dd0dc205b4216812f006a3d542028ef4828f42bc165903c82871b8436f8f5902861e9409b86df1f060b446df4145891e44a20a1c7a5026e1b7437086df028605140a3842d025e)) (q (ReplayFast.packedGroup 6 0x1f3c8d980a3061e05cc98640618caa3fd4030427f8e2200c20cbd3870ce500960cf8024832b43c424f84432315059e15d912a829f123c9fc4101a476002a012c025197503e6080800a804b009457485d3195e03e417993ab175d03e62e9871d258603e4178922281f3128c24f8b96804b2ba415680f9056e32bc2e982c5098a065c62a84a1298643d4444888b111e2244085810d021e43c4875886b1012221ca608255267e4d944e981a90e3e1c8430c8325004a32440b3824701b6053c044822508e611841d58697052a4e9c2ea8cb482cf1dac5348181032a063c13f800b02ce32920cbc4c5097a009c911844b0cbe127c46388d3187643c444981970eca09542768453080a3112162c2ad01f201145fb427f894a43ac9b286cf21e21dbca41840b036a0f4413ec27d04fe0b12012c19726161d9423592c3048e36140128cbf0e2e16841da83e509310ade0ef80f8823f1bc43cb811e81f30ab457490e5195e075c62a84a101f231da04dd389032a026c87442ad99762ba415b8caf055a174c17282f305f2128417b84c72756530c1698b6d1112224487890eb110e533c68c89d303521dac31090c9175a0eac8a642fb898e192440342f985e6452c17bc4a1098e530c4458825276252a45c542f389962e02156cae90ba60adc65782ad16b243a406d84c715d23154a618889111e22448788809110e053c4e981f921c22fda156cae90ba60adc65782f3164e1284a5482ac85e70adc65782f304661954132813b0c8e05ec48788470e1e131c477871f0b92171c04185d510e50bce5748c55074e131ca618889112243ac44389d30c4236348a68c7285df530404e42eb82f652c2173c17b0bd50ade65d82e7056e439457482eb0ba60b9417782f18c922eba177c4c71dfa197c251849f118e234c5b68b9721e243ac449800f267e533c2768ba10ed606a42198e8a85d70b9c15b90e515d22d3c5d38bed0ba61924225865f0ed6231c46490f1104a3eaca6793bf193606a464382e988aa3a2a173d14b056d0b962658afc856f32ec57485d321ca0adc66c871d22424b0c3cd81a105ca127c17394a916610b9e22193e51d410b9662f865b172d0ade8728ae9174e192415b42e38e321c4c01542dd8f363daa16dc70f1e410b662538242859b1c9401042c5858a0b3202dc51f00b50b56189879707e50b4e5b68987174103e63868bf6802b03e400a42d181f21242167c0f90fcd0b3607c88bc858f03e433f42c581f21f8a0a6c09302990b0e66e932f22c50b06319830a856f00fc63642ada2962cc2154c0911bd50a8621e920a853b43ac68c876b21e2533c0d4842d05764ae41db825a846309ec21b901c826b1f3409a40d3a712034c874409b81de026a10ac7d32219026632784d909621f44118821526dd01169c4818f21d2077402280f101310a062618efc84eb134c11790f121d6102c43e42538762114499041df863a0d941c691a0837b4ad479d416d828613aa0afc7d125a1046e3e992ea81f3143428581bd01f24ef4488829d105a19240ef8181048211dc3e3876b29f6057c0b68471045a046c30c87cf0f5a1d9451241df82be05b423881bd01f21924286850b277a08b408d8619106233843e289bc82db25c40de80f90c921434285822d02360a744168d7f02be05b426984cd137a09d45128a3503be0a020b6c1bd01f21924286850b045a046c3108a610a1a142c0de80f90c9208b408d827501f206f4324850d0a164ef4464865f0b96094a0afc15f054206f407c86490a1a142c9de88c90cbe172c116811b106224444d9936502da532c38f8a55054f042c65c415f82be0a440de80f90c92143428593bd1192197c15085d312750a860de80f90a1a142c9de888b050d057e15081bd01f2143428593bd11160a1c0de80f90c92143428593bd1192197c2e5822d122228bc49d84cd02be173c52a8251148d0a860de80f90c92143428593bd1192197c2e589110caa04ac67984bf0f921c7c2e3429d81f206f4324822d0a1a142c31f429b87724fd214bc77d0ef200aa149c0db0e1e467a147c655025617642e34289898e5292143c4a329450a1644494c685031e0422742598f9e03da089c181022508ae38c87c084271c4c86e41e98a5e1754a2d41bf8bc608cc32886091a3e191c09181270bd2002a07cc0f90379054e32982330baa18243238d1f0bd2013a057c0af06fa02940054109a232042207cc999037e1424109822b04ea25c43108a6101f2196412c40f992e2188453082750c3203e4527820f137a134c0a981a9035e1c5451a40f9827e131c0f487690cbe11f407c427592e21874536422b837e08ac13a4277893e131c3b4427594da09d432c816d03ae26f213aca6d0c362984284938921d2063c12d85d50a663e92139d4c303fa22220f9c1f320d508ae9c490e9031e08ac138c53904b508ae9c4818f04e208ac134946a845743a428385090f0a08ac42340f981f22322138d34b0a0e1424874822b8b463e5210cc4bd04564e9410c824684d30744130d0e904b703c4081800a84b314bc2ea8fa482db1434285822f1102134c0b64253922209463e4871f28b9087e18d8020837f06fc53681bd1332087c10789bd26a6250c2e98003048b198429b88c7047f19449cf421f837a266425e8a4f10ce250c872821e8457015c80d932f108d087e4fa84a1098e) (q (ReplayFast.packedGroup 6 0x94ca6b4195898a2e640ca8bb287ff52a463d4195832a33f2028c4bd26aa014217cc127001500a692793810c62194401482f887f736345ea43f59b1a319a1f6c4c725fd06660e9944e80cb02dc03241918322066400541518bba0542137c26d04de21f202ac65300a9047621a83af02390fae880933e87cf52a45994099a5ae02621f1c39519d50f8621a8af687bf42fc868855d1c190bde18e84db05ed0f7684d882f1a890d1e1a394ca87b70e7c42f40eb8d5a03aa1ecc6490df90ba630e84cd0eea0ba431d8cee85d335c40d982e887af234c449831e849b110c126438d836606c45f041e588520edc0f2412586460e32011c443004502f60948125223a075405e80b2879b44740ea830e87970fb422b41a3a39a45840d141a78eca069a030c1dd00c24e22174c775115d0ae625887c284d30e5415882b9297907860ee91cd2711076626991428337133c8a140c98b9a198203cc78109b608cc25a845501920ec4a3782e903c2489c01581d900f21b040cd800b07de0c8c13441138eca11540898b1083f7128c32481fb23c50f0e2e993aa854f172c15341ab8356038c00a43c18942127c55a43bb8ca604ec29b85c88773520c27643a184560c3a1cec2b106250e3626d91aa86d3530c5e0436386c6535a05cc45f072a0ac405c900c83f7128c1c68369278e208c0fd9042871b438c251836904024f1a1c5c5b516f50e0e2508b60868b1c7c0968344870309ec763437b89924daa1bcc22d10564e6a1b9c4d129bd035e06b85c086e314bc11f436f8a6e08fa1b5cb2f0c4231c2051cce10145032e22180ca86d3192436b432186424e0a12fc4a704bd09a61f39452838f071c13442c5802e0b1214dc77b05350076039801c80d734b4035436389b61e1a064c4db01910d7626291a286af117c7d44355821600821a6c64909460d22153c91110624d94a65871f054d0d1e0b78014868b17749f34343887a265214fc4c329850156017850480a30a7c02a8051048d0bf602382fc8683157c700433f8f1e1e9c30943219e2e107420d8614862b1c9470242138ca2084a0f5c1eb1b3e36ec1008dc28517191414542ffa9063e1a00bd1d5002d0b8e99785a6851b0a5c3d841e185760784925428b851a126a140d1490f461e2c37094990c29097e1d78187062908a62b3855b1bed08862c8804d0b31084e115805e83a3174c790417b9b1a2e2208ac5d30cbd005ea15801681f319245d2401799b2005c318865104be03e429792371c2205ec0e381d10776045207cc25f002e18c407c8957044236240e981d122421d743b1874715c604542e68212822b255c328860f022a19148a782290e96017c270425f802e18c40e6822081f3005c3188cd9002e03e4110422b846e2032110c9570c2a0c1c32889570c26179c17186451b1214e4110830100be16cc18591cb0b5508864ab83070ca204140f186130b5a179c17141e3809a015c11040f9802e07340e881c703a619440f1923707760454a23822900be03e411c84e10e9508a6082822a822b194408a825e83c7439400b81d1038e182c0f1822901f20c0411c927084530414026914483c707340e881c703a6078c07c8301034a03cc2d9805f0452221423983a883c714dc08281e3063a08ae25d871d296d078e08291591bca505c1d4847305160454189413d89761d8c115407b8ec600aa00bc0170c5e005c2978651246e07a430485d519b21c7489085a50b5605ec3b1851f01e601ec034802f027905ee25d852f0ca248dc30a87850efa014e17187c0802f43940f1893d21ca05ec890871d0ca21e043b1875d002e184c30a85e90a6e14e401584f30b6216fc029401799b244843cd8781000212ec38e8a532776068432881e103b20a0407d8d091d563aa475086470d3e182c751825f208a511c00b8e9c850307640f091210eba1d8c3c084bb0e3a294c9dd86510b9e084c307915f0c8a097c2dc944709e6005c17f425fa2421d7466c879b0ec61c7425d85c9060201a408285ad284a0134809835506261c2ca3b42138ca2182c29b86470056350c2d8821282f743940bd81e3927a0cfa0bdc93d21ca194466c84bb0e3a44843b1878502f61d7430986150c8a17a429b874700561c9c27983210b7e097c270417b99b244843c2879b09761c7452981a10ca217b41a0860f02f6078c07d8ea71d463aac7548ea129f21a7c292843b0882111c59a41e389761c7452991210b9e0d0c03d81e30276013c08285ad009a0a047e08fa70aa6370a140d4f90c422bec597864909460a021a1c3430602442403a8964868704148f99425280a43da1a0c6510c16020c29b91210ec61d74323802b046a47cc6b040538b4a16ac0298300867f06847b8832d1d4d0c0618080f300150cf61848590865b2a745458187159d0c9e25c800b01de50d20adc45502b50c06180800a863f131c4dc4311a73215dc43a90b68617013c2f492710c210c2637b86fb00550c1e29b877d0c290c0e2f3861286030c7c06c42ff8dde00aa17ec049048d0be69c0861085cb127c27240f983a20b92077c0ef01f10bde1db874a85e71c3c10d42f1812e123c9bf42e5838e002a169c63121a90b161568cd885731daca688384856f1a142389389031e44ec00182b904b50ab63e78024852b00949b9913b0b421f3c574837523ce05e2009c01f0026068a051c1dd261e) (ReplayFast.packedGroup 6 0x13e262846b0c6251bc14b87af00561b7ca3581a921c243c444494c7009d06fe8888080807743c4a4190e104ae4a2c70381b5007505f63248b88810b12f40ca408198ba527c040403b80760052040cb2f004202045e98c6b03f62e22040c021010212d4863942b17a631ac61785b5111206fc878944b18ed020625a90e51b1e092c1d380b31efe1d949618f7b0e2247a42d085a31eda01747b9836b039251bc29a833c80bb1aac02e87a70f461e347b58f750002155c39f89050ea63d4c4798081010a464c77b88c51edd018652483d52741013e2da8b7880430184010804f047a33c462d404f804205f456085d3009e028c3e78b8519b24eac613417da93e013e010806118d500860278cf1009e05440108061166e363448b8887009e4e2c5c8910707ce321a06bc64907e1013e0108061190a47540308021190a12c43e780a300061ef41d2868b09b208d432a82db0c8e10142ea853111fe035c24d817d009e17ac317822085b700842e68061190a1f3c25882db0f7d1016202864917250e9637c879f074a031a202c03f159901f603e93b2851b18bc14643f18ba613ba16ac46905a90d56128802483b70dec54c4021847a01843aa942b25860dec3878ab90e4a0c6c79080210b96042c32a81da805b005c32483f109a2192401681c106a90fc601f8abc86ab0c6c7b8860903871c941aa41c18c9200fa030c06102a207040e1806116560fc49c58b8487e3131c03084a304021c7c14741c180c207040e194ab01d22e520e0d4ab038601849c58af507e22e5c17481c1171d0fc603083e78ca604ac20941c9965e187463b41c3847a01820a8c3610256195489781c3039217642e180b50b8e054496742018c921f84a5687c904021fba1d9d4fd07b244c42508a9280c30ecc1f3806128562b02030c3e707660184a1594ab01362a5a1f3c3b300c20f9ca1584ad01362e121f3c4c307fe0dec04d8b948767018411a83e7080a2acc56084a108d612dc888876529fa2a5426394c31622488c44481810b96173432a90eb07e22b1432383b5076609442f54405880a0a2455a4405a22252ac1448a9287cf01841f38c5d0ba644442658b8887ff1924251876887eb35c456b406180c22cbc03083f507fe50ac54243ff80c20dec59d43f580c20f9c1448a8080c301845638061159e50ac0add4a909422af2030c3f500c250ac62e406187ea31742e984e302b6009430e8cfb11a6224c26383ff07b2530c26e806116f1056e961870f0ba6056c26383ff111e22443f688870e6e274c38f81e906d50ffea6190df18510fd62e983e7058a273c67d43e786f652a42508c3886f74b0c38781d086ef18848ae4333a3ca0cca17cc1c522c1058e2ec933305f2058a18bc10b062d030626e80c0865708a4195436389124a92114c36304520f7a1b1c5550ac2158c6fd43359d4e3a5c0fc8d9e865753cc70540cb81fe032a037c06f104503fe07f871d233d0bae87d837a85270ddc4ca429186e624420eac7cf2591066623081988253137c09482350caa09942ec83e705d506ae5218c1a819706aca4f80ca83570964065c0cb196106560df90c6829f194411540cb98ae4e2ca17814f019608d40d581d50252065496187170526194c148429383de137c175429186be09a632385e700d1065626382692986222c653843d032a324a134cba3173214ec40d8bb2832b08b40ca41d58196053c9c5942f03aa08f6961812b0caa17640ed41d5a2462224445882503aa08f406d812b0bb209a211ec23d030e52a463042698caa467c0edc5c702b2170a0ead48f1719039e0948d050caa09942ec85c703b607542e180b5259e48ec2d3851f01cd070626e812b0caa09742ec85c703b607542e180b502b2467a0d5c2910197053c19a80cb24b6530c44490f121d62fe40f781ab080906560c383af0655032e19a814f271650bc06592c30e221c5c018c4550061032e263937b2986222444590f121d6216c0658b6f17be110c0c3832b025a120c134829304f62efa065c195027e0d6406581ab825a49e41af40cb99fa325453b80ca832b07040ca40cba99e532c0d580ca866b053c9c5942f098e0d8ca61888921e20cd4328822b2406102219ac4c706c633f41ff43339a4a4d642d64293a9b60a4c199414f829e0cd48a58bf887cf191c30585c285d719541754335829e4e2ca178363066a0f9c1b084c72986222420584c7298622248758d7107e9102ea478c7a87cf0a245994335a85e0cd41f34363a9522f52175c235025609742ec864705d64aea0e0c1c10f9100c63b283b100620d8a0a7c14f098a530c44490f121d6095c3e483d5821619b20a7c3d5098a102c25b94c3111243c4875825704aa042c3e487c70e3e1dac1928419258611ac3b28717029e176406a85c50e9a1bb4015414fa1d643c450c8395029e4f6220cc24f08022d72205c3d5098a2d6c20c94c3111243c42058cbb24d6329a20cc46109b61314a61888921e209540d4885921d6136c2ec87c9257200e438f83b705760af419280b51a1a00aa20ac651082708ac204c6510bb20d7c2e181590a7210221ead38b28610f462d58d0d04fd0cc601580d505350cae4358825047a0f441ea8331065613c2205cc8312363252204c0b50b5510165ae94ce837f03f42ec81bf1199028638b80a088070c6c14f93f329b510061d8876508aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4bd2016c03b077a0024016804f293e0a24090403b96fe0ef4004949f009e52ac6254009806244448a58009179200245bf8031022e00241ac806b293e312c26284a30142311401d94ba814306ec621406b8c9200c408b8009035e312c4d780a10cbe01ac55b85cd06d63102035c6490cbe172c2518765006211ac035861906b200ec41190e3219a060406d83f30326415a050c4c50062231c46490f1104a095487181a903020b4a035c00916fe192432e88d311260a1c01881170c921974463800900d60284a4f8c3e814343c448d949f189901ae01881170c920024a4f8c3f006218c4235865d05fe231a004d14b00d62dac8a5806b00ba12a40c684c703d2186410684b70eca1f0438880a1268e00c4263846b22462c44444818121d642f41da802b001220cc3d7420d8b9a3bf20f4d14b016906368a5806b031906bea6e8030831b527c5f5412183763262035c4b7006206bc262806b0eca045c5cf94c3037622245d7823f28de14dc05080c30f8101ae0d7803108d601aa08bc46b096e04840d3403b8c9226bc262803b04da09d2035c4c529860f6458888890c32060403540df935e192426294c31622222444590f1104a438412b94ef00ce05bc07180df031a045c400880e835f06bca4f8ba4835f00c41e181af08c60284200812d193206ec657946f00d20d7a0d7d49f15bd064ea378765096e02843e08711052e0c243d740b5898e02d20c8d4cf002a532a092d24f06f6227a090c3b12686064411c812481db0e4418e832e806350ac01840818fc233bc9d093e3067500c63b284b704420ef40b5949f01421f04388803101da020498588cf032606bc0f48121164e06ec5904121824213142da888921e243ac12b936502161c7ca60800b0542083401242a18bb2449c03b41e9919e064c98583bd02d651bc015805f0a6e194403485c8835f0884585412183b62d3a040c3bd02d60884a4f80a1096e1d943e08711006203b40908b4d168a13141ac8afb164a25b432482fb010216d2090cb0715de2c1458084c70c92128c17d91231dfa29f444485cd21d604b45848d710c122c32076c0a1077a05ac25b87650f821c44018949f01da233c0c0819303d204841b781af18860d1465241af898a06bc150843d204e128430e8c5486df32647d58837122e35c46574121a61651bc0158121001e310c2da836f1111048664c81af02424f720f4c22103d22f941748bf683d30884467819328de00ac5f58be5087a08845e4930b077a05ac25094ad02431c7c29b865100be1722076c0a1077a05ac25b87650f821c44018949f01da07a40904345a89643cc2da4121824207ec1a1cbaf064706ec5cf41218cae0d9c07c81210cb907a607680a1077a05ac25b87650f821c44018949f03d207ec0078b9e83d3326407c81af27ba540c38f81e929f1048646388d321e2224c7d58c990b6a310a076c0a1077a05ac25b87650f821c44018949f044203b402e8121222a2fda090c8c711a643ac4498beb22462f2c6b88bc281db028425b87650f821c441de816b0062527c11080ed00ba2fac5e48b6b0cba128417d820102460d1455340ed91a6224c0768bc3178a0d0c5b040ed91a6224c8918bea80b7016c00540d98646048407680d886f71bac30a436b825a1822050c6810d06028219ec2130c1102ce6c780b28403131c10042eb8eb62322171d09b07ba20bc2ef90b88503187414042db9db24aca16ac3ff15150a0630d8b5284f31734571423d89521924120412981ce04a2110c3bd229605aa106c1b3161505aea4f816a83b706ec5a0416ba85600b4089802102d608340ed8195899e0652106c20d0c3a087e02e8beb098602d2106caef29562c1a0b5c11302d6076e5928289169906ce0dd8b4482d7044c0b584cf005a06568778cfc82d74d1c3b292c30e1e12dc0168113004205ac1d8845507de09e45f58403179105ae0108113161606cc1d3820d0c3a06540ed816b087a208486f41db85d22f820d9c021161600842f681e70226195c30e81951e563cbc31c81ad0f1a1e8c29f8f291e623cb439f86a10ea623d446f93db088e10fc5f0419583660e340b5c2891785056e9a98294824f134417587c8805b527c016407780ee03f4171412397e2188458540b5a2620f641c1405d8c922daa016c02d02260174657406ba1e245a4870405da8560a2462a402d822600b4a3784b70eca50ac3e087bd0e2e1c44015805d0ca2176420a85370456516c093812328ee02d400585a700ae016402683f305aa21e40b5405da8560dec0ad402d8042044c5f5802d00ba11ac70e85d90eca10540938123032202d400583f300b2169a02ec4cf0bb2194420a805d0456042c093812301f24e8405a800b29f2147c2d3405d896a0652016c02117d6044c00b83a728de12dc3b287c10f7a1c5c3888297005614dc016846b0c6201aca3587af0352071c140800927f603e42e6897b1c6100b600b83a7096e1d943e0871728de1c4401587bd022600b47bd81db0a6e19441158cc921d2363c8f4800b0b4616842e685d31eda516c2e18add001201748e041c98e4a087a0dfd4ab16d5044e62e804fa93e50ac027408180762222027c081004206fc5e98c6b0226013c63b406b8c621d9425b846b076238443c083e928360fbc03587ae809f1d9425b87c10e2e1c440274113898a2e240dd811318c5) (ReplayFast.packedGroup 6 0x940c9861b17ca2fc423084db0baa535417c8d1f04b6040203dc2330ca2071c1838647006e179c03d4077898e0d22021c43707a500b605d86ff0739009e003886709164e140c7935101fa1764999816301ca01da003c027189600b401380070216035c56f8117000e009c085812d0086134c12b883510ca0014635404383922f3a016c027022e2da40168a990ba6001c08584d301f2218a016c027000e2df4085812d03922e1a013c043004e03d44d7802d1579010e07a80070216131402140f5805a03d40138117095a2a8207ac02d004e192408b84c7100e2a9a016c027000e042c01684c504ae43c4142402d800e04b408b81a4804f001c0858009004e131412b90f1111203d2013c117005a2a442e98b6100ba009a016c02d000e042c262825721e2222400480f5a9920e2a016c117000e2d84016812d16c5037e4888831119205a432e400781be312c07a80df000e0f0c56f40f581be2e92071c3331485037e07184ad01ea038c003800901be2ad402dc4a3295213143248b1109d606240c288891116016ca7540df83de037c00ac4c509461924116801481bf128c06f40f5800e045c55340e396fe038c09081590b6a222487890e11122221c87584a10e1a4cfc4e990eb26ca1c7c0d480070c3217dc012865119724e74183817d1a360c942f3802b25e61d8c38b87c10912121c24593f122a650cc07a9025044d056625084c50ed1048608b84c701c62d84250805d0ed1038e08b80071522131454994fd0b6a22241d9802721e243ac2e585cd21c24cfc54d85f706a90366324865d062a02e206ac0d502b24aea05cc8c721e2533c46488250c9212a411e94ef01c605bc02dd0f1045e002e269826f0321001e02d800b01f2001c05c8ba518d64b0420a8caf0012321416c94fb01b6060408b8beb18d61764267861b195602dc0b283a308e608940d490ef04a902e607c831518d5016e00580f9000e045c00480d9031a2fac6428ba50bb2134c0d38cab016e18246578121017211842d4805b104606be87890eb02d305a4a67405b85b253ec06d8181044a073c0e2805a834f186c2e68caf0cda207a0c6c359001603e409f8117001206345f5865d118e23248788825190a292c62582d929f6038c0c28190831b002c5d240b588823fea04fc4351455002e05a80070016027c0c684a3098a52ec26290f121d6438499f87c90bee1c7c1af8c54831b02d4005818d09461924262822f027e00562da888911162c4487888250312061487082570486546ca548014831b002461c84a303de037ea5480de813f128c32484c5069a0cec32e84330352232441292a70481002e5bf8007016a002c26285b51112176487890eb21c24cfc3e485f70e3e32e45d7400b898a027c24f818d16fe16d4a548889112205f4875888701b2176499f87c90cc21dac38f85cd197203541928bab175e02dc191829b00160c2428f82b2816b045c05a81a5837e2f4a05ac117016a127c02e80d90bb22dac5e484c709d60834444888b17e243ac4128609267e53bc5fb876b0eea036c5f285a70a3e002a05ac00917b5001e00380b50b9a18dc65540b58c3202d426283d90b9a18dc5d5418d893e478a05ac619022e017405a409f80122e52003c619027e045c2ec8661118e232487890eb104a001c04f80f917d608bc269818d094e0b64a7d951b1896038c0c293670321063630c8661118e43ac9b2871f09a601842e29367174e2e1c0d393eb0101027e2ec8619000e19844698893022e127c4a0805d0319001e30c86611192209446390eb21e204fc08b8009000e2f6407c8b91186a2874a67936725ea53bc0718346800f04fc30c8661118e43c408b8e6f1f7e1e343d187a70f3218c431b80011f6e3e147dd873f0d421d4c47991052326200400390e1013e1b547ad8d271f49001e10f8006831b009c5e4417b834a08dc94241318f1a1e24979827f0f71002e23094d509b60be4005411d8c920f0c01f84ad1855045e0eb817b022e34848a5811d095a312c63593b12756134441185cb0b9e43ac1288caa823b05ec8a58021094e045c690822d02a22b1c55e8adf09a20a7c18d811d11161f7c56b83ad09ba4fc208bc17b022e452c0988ce10042129c3248c6b1896134418d93b106f2208c1d683af21d632643e381cb09ba118495b4131a29600840bd822d02a22b1c574818d1579045e0bd864902a2138c2518025035e008408b84c705f6064c6178c430a26072c26e846111122c4498b913104ba43ac0c085cf0c3204c499f822518a21dac17c80e4822f06bc010817b094608b40a88ac7098e2af414f831b022e222443e81cb09ba4ee42308861062d06be0bd8009035e0bec61c81932646310a0d7c15100122b3c0c9932315ad05ee0048b9516fe12940bd8d21174a452ca548b8882f72dfc0bd8ba509b2452c5c4831b0caa070c87b417b975e2dfc0048b95098e064ca618b9f111243ac991817a834f35c45cd41939ae2439c172418da922045e56b829107e902862308859271a10b4215837f057a1224192802b0ec6502a035cc4b06e63262027c65104d20e22016c28916d100261de800900624444a4f802d0042013c0df8bea807706ec56b402d806244441de8009009e527c016864916fe0a2407c402d8076527c1de8009009e00b41448ba4805b0ef4004804f007600b40d381812582)) (q (ReplayFast.packedGroup 6 0x3fe3248129033603fc59d85d90c92037c412819b02520b640d980db062a0f4422d80030f9e18640b78280832b07540648129032a2ebc0f6c415021624ca0cac19515f507560649353025202ac07f81d5010a07b20f9c49f088652b41ea885c83db527464841d5a6a603fc08ec085195d03fe094811d032a04a4a54849f094203fc58f411d832a2d32064c11d019207541628bd3000e174c6c684d10e4a245448b8bf71792219444391d90cc2042c304812283ab032408e81d5000e2f4c2e98d8d122e2c2c4438cfa83ab2f4c01f90e500b9047655380c981920026a158008819307cc16280070192075408e817d029e31da08ec2c5000e174c26981130cbe218c533881f1192042c38f8825041a04740f693bf07862c720f6c1ed1715047608e8b86841b0b14003820b852a053e0a7830e83e703240ea85d310162cbc00381f321ca05f20f9c00709a6044c53391d518d50756a2b80c9958e2b3c0ea80c883db146c00140c9899e363448b8837110e095c08582c5000e2ba43048f7101922b8a0eac72527ba06c40ea94fd03d3070c54541d59b1a1c949ee81b11222209428c85cb03a6001c54541d38e3a16ac06d810705b22a720e4cb1f03f62dea0e2c10300e1026e04d80068387439400341bf800e2c020d3c2c5000d06960188a84832312c41de832904f648d474d418d904a0b620b7c6f70f6105ae8f292bf048d05a624494e882cb18dc7a24163830e2e920acc2350bda19548a5912f051e191c34882e682a3187432e88d311261ce40ec831f16d104a607f8006821319240844127893e4cf208bc151025102f605e83cc8203186411440eb8e520eea06bc23705ed02663e780988177044c63040b783de00c2055c3bd02d5019626d829c808308d4185403b8afa148201cc04101d5001e01d80ab000e00e401d8abd022e2f245bf86490a025374617403b800e00e40048c39096211c43e781d50f863e4c6008437188500e601c8065015500e601d8007022e002405b80bb00720f0c3e784b108e2515c5c4929116ea48d41188b9f07d238441cd82bd0a5e1ac43804039800e11c401d8117016e00e41e1800901761f3c25883430ba6515c4e58b8907262dd491a827b0baa3d0a01cc3c317562ebc30d84d313a64ebc4638baf0646515c01c8b89057a000a05dc3c3172902de1e18b6a8077001c0328117154e2a74a7e847100762ba405b8ae30b9a02ea01dc0030f9e11c406b8ae30c6e1bdc3d8877f0075035e30d80d8816f1f3c258800325e61efc38886f7051901ee03d8b648157001c3e7800900a212bc23882b680f74ebc5514065816e019403d800708e202aa05dc65f0a3202e2055c22f001212c43e781d526c648d42528f511f2609ec1df890d180d019605d822d00ca01ec0038117096211c405581d526c62f945de835317a502ee08b8065000e11c405584b103aa4d8c0808b5e80cb01ec00380d7022e002425887cf03aa1f0c91a806519524c9203dc009022e001c06b80bb024e035c30c8007015611c400484b10f9e07549b192352706044c18d822f00f612a47c98f511ed20b2c60584e9059901ee5b8807b171d049e00381d5000e11c408b800909621f3c3e19363246a01949928f931ea20b2c16b943682430bac32e40ab8c6211c40cc81d30f0213546b780ab05f2461a084ca031a1504065b1807b16cd02ee258847103aa1f0c9b180ba81af035c05bd353000d019623880650c6e02dc1a5822702e607b206bc0070962045c0f7800908e2361c3e781d50f864d8c25f92351aaa3f2c7c98f510c6e035c08083c707923acc7f1834b203649943ce82bf1f4637347e983411ed104060898b9506361924254833b0cba231c43e83fd1901035e02e80bb0cba0efc13d88c908ae2ed205dc113176e2f5c03dc725024d010e252827b008500b608484e4800f02ec0038c4a804f11741ce40078242040405d8027000e002402880d70ba61984642945718d601ec01281bb0c36326465584610baa3d0c13d802d1831035e46390eb21e20484013800701ae0094a658d1926ca042c3b5871f1b120e24130407b8c6201ec388872681af040409088c721e2484487588c9045e17b448d84d3299e34640db876d0bf2056406b84a52a35035e46390f12422056487593650e423464367876b299e06a4a65810f021a174c003800900a202ec013827d1e86326423080d7085a0e9c2ea8d271ffd056605d80270012044c06b8c7c8243045c05d8bea820302ec0138ade81af134c10540bb822e02ec5e4800901ae43c44448941093e30e206bc007022e009c05d80d702422f2426280092422056401281011872246424f918082b318c403d87110e4e30ba090c0d70176045c46388d311262f241dc90f12422131405d80270012250424f8c330416044a06bc0bb004e2af205dc0bb098a009c00384bd01ae16d444490f121c2095c0d4810b02420094318865100f60c1c304803704561c4404782190f0a16b4138946a824316d444490f11122221c875810182d2274a06bc007097a009c06b80250c6203d60e3865100f60c1c01b822b0e22023c3c280e59ffa51ac10c853904b616b206bc0bb098a128401385b5111243c448d8ad708c252a401c81f3158d02ee0138007022e00245ed8aa70942131ca5494c317a6222444890eb110e4cfc3e489d30ed61c7c30c832500f6) (q (ReplayFast.packedGroup 6 0xf82055c02300d203ac162803f00620084055863d01f253f457d8baf173e2dfc26b84b1099a0ebc25289d3118e43c443e8fab063201741458235239102ae018802300d200fc0d080eb058a008432e88c721e203f40898baf173e3eac0558b6a822700c45768163087227a207ec65d119221ac018802115ee2be457984b10f9e4a443de8af10e9e010a034c069098e0f64056c19300622e7a034c02100d2192439c8d07118e232487588251ae20b6464c8b4501b6044c0034069806201a446390eb1ae22e7a034c03113a62a72011c03100d200fc07580ad016e53f40118afa81d70b1401f80310c9219744648825277e53ec19693af164902b601880ad057203e2056c069015a0ae432e88cb05ea00fc0188021004a2be49dd816317d604dc269808105622dca056c2b915bd01a6034849f015902de2638664815b131c018884d29fa39b44e9406980d202dc39c8a8b169a4ebc0568b24816f01a415c80b6815b12c4010831d071e4ce405640b78062008407c8af922960542034c0070e3a448466c893d027a1d743cb802100d23f0a055c0eb0005026e258802109ae001c1c7940080cb0dac6454031a716045401880b703de02ac87284c70136082c0328031016e18744e988c711a643c4449944b06d102ae018809b016e07bc0a7803100ca02dc14a861d05d2274c46390f10d262f6415c8bd68137019401880b7159d01be394851a80cb4e2c018811d0062019418f8891110e2224875806f00420a5467d809b0ba60fd204dc5d30b962a9c2e68ae304ca04ec68f82ee80df00c40328443093e131442e810b130e17f4a56871f00de026c1af8ca4813700c403780650886127c9e3888921d64cfc3b594ad0e3e0084262885d02160d740d4912b057a03f404d802080df01940188443093e4f1c44490eb267e1daca56871f098a2244443885d0216261c2fe84e3016e0084162829500de2b5c0ee8377067a327a037c22f09b604bc0fe83ab02d6280c7bf8f3b06321e6c43e83c51ef50196055806f0ba60192055c06f006202ac30e815b041e4d4c0f7812b1ee102ae010914b015601bc9a9812b0266054c0ad40ab815601ba0a9cae300061734122413380de4d4c01880ab04f2202a095c06f0042175468f812b067a056a095c06f26a600c4010853b015606c48f593dd15ae000c3b5871f057a1bdc8eb40aba6a62a9a051c0210cae02ac1b3406f80de04fc05182950062047605b81ef029d028e05180310a76326205ec1ad0859028e08a806f006207bc09f90e50042136c05b84bd00a207749c4830f03c206041db817701460a543c081a3035a4a4a051c13f004246341d580a3178a290c5dc40a38c3a134c0d881d9200a11141ad406f80de047456f409b864a176404d406f806214ec037938b15a501be0378adf006207bc05e802080df00c40108beb15be06c440580fd27ba172c2e6871f19560c940969471013501963e7834e8063070c01880a300de04fc0328b3b168a064c105406580de174c0e180311676070c051802100de04fc263849f09d6222444890eb110e1f244e9871f00ca4fdc32a813b052a171c2ea828080cb22240e1803100de04fc0108b0b21d24e241a7830f03c203fc0328177052a194419f40a380de04fc0e1812b01462d32095c13302561f3c1ba806e8257070c018806f027e04ac1054145a2962c0a099c2b903862d32095c1db160d04568a5802082271c7458a40ff911222440d7841080d704f403540ab86d653e204dcd0d066101be9c581e880d704cc18e84b90466136c06b91830e960c9c03482bb0272051201fc00702520b12010c06b013603fc01f806f004205f408a88c9104a4efc01f8b88813701bc0558cf1013502ae07f80ab01fe00fc0be806b00de008408981530256105463b4153958633dc54a4113807e05f403780210e7244541eb8b8681ff03fc037806b009600440b7829502a600fc089837718e1044e01f806f022600820b7c06f004201ac02580ff0c3a00fc2e986610227234c449831f18d503fe0378011013700fc563406b80d601bc670803f165d01ae035809b015700fc0be806f004209dc635409b813600fc03780ab025204ac20a8b30815700fc0d38a82813700fc0378159158d01ae01f806f01362cba01fc03f015607443879372807f00fc0f780ab027e13440378021139e274c30e80ff004a0b142ea93bb04a20e9c48889191a6e224c18f806a81ff5274a7c40ab807e01bc01080ab009633c40898a9c815700fc0378021022602ac037803f09a2008407f828f0e3e1f2448c8893063e2e9207fd49d153102ae03780210022527456f403f81fe00fc05581c115f500fe01f80ab00de008467880ff14f6129ca7e83bd065a4b0412040ff80de338401fc0ff015601bc010949d01f200fa07fc0ff00de0084a4e8a8702b204ac20a8b4e81ff01bc010949d019304a456f40ab80de012c0378021293a026c5a64085874e3a7a037c06f17a6021403780c9025202ac07f8b6b17b6044e96093be81ff01bc064812901562f6c9a9949d17d5021603780c902522c2a037c06f022603fc04286490e724efc41288c90cbe0a9c63b4085819201bc07f84d302de2e240428c7682df044c8a185fd02fa4d4c63540ff80de03240948b2e80df03240ca8129015603fc09480ab02de07b4648806f277d05be09481ed16b1) (ReplayFast.packedGroup 6 0x2e0018017093e00240438461004201440058179004e00c41be801521d100c60018bcd075602d45df4027898e07f4a5d400b80062afc230802700162ac2013d0e908c20df4078825b015e073c1ab90fc8047131c139402180d6002200bc009008a000c00b8c9d03762fba00bc00900d60144004800317de01ac6278ae108c2134c0fe88e9002e0eac0d54017800605e4230837d0562244c65685d1023e009c17e80af00be5302005c3ab0169002699580090016444405d400b83ae0024888800317be515c568400983ae0024005932b0006127c5ea8ac9262213ac87a88891116043c08690f121d609540db81af267e1dc43b6934d21d64d9439084e310b643940018a13077a0e9c0288c3104fa0cdc179900080174cac001800900162aa40bc81931b1a2f9c48c90e92712224c0c78127177e005600a825a8017000c261849f045e1c346c6819312222464874938915b6224c06d818f08c2049c8ca8ab100162afc07781cf056a0054216877f01a1005623081cf056a02949ca400980124c240048003077a0962005c85b07950026872932b00062fbc5708c6f25b6313a003c0f7000700240038021022e005401880170016001c010812d00de000a005c00b0042001c1cb8bdd05d2008a00ac03f0062001c0058021002a18840324015807e005432484d300c2001a01fc0150c9200c40ec800b192100c6003812900162cea00bc00b000e0054010801700622f6426384a304021c7c096835f07b218745ee4031802a19240038129001600840fd84d303b2321c1b594f900c1005e005800702520054324813f0062008459b8b0301da131c0e494c301b2176498b8889035e17348758b3d04a22ce2003c00b004200543248007159e005c2e983c318720b141c3861d17b6338459d4017959e12b46424007801600c400b8007022a01ec8ea8bc0800f005c00380150c92197400581d92a060b1401f93af057230ca01fc00b00420d6405c8ab4802f00540038021002e452c005805c802f192400581fb03b22b7c16293af1869001e00380150c92002c01081a50ba60f0c2568b1f166e0e1c0a24007802a192432e8021000e0c7400b84d7071e04240038021071e00fc005914b118e43ac6b8802393962f5a00bc00b002a192432e88c721d600fc6b88023000e005c010932300b6017655184ad17d5016e01084db063a192432e88c721d6134c9b2808114061c7c15e840709e6190414d813d0055008e63e84ad1595005600580311729002e0188021002a135c258800b025203b41cb87cf07b648d40d0802300b6061c76e405b96ea2a7c5bf4023964a2a7c58c400b802a1f3c01084b12522002c011805b00ba0b1491a82b9006206843de874f00d24efc0c3882710da097c6218191182501a6018806907862c92034c1a1150229fc196838080bb336430e8b2507862a2a02dc021002a12c43e792910046002c018806925e60b1414c8b7f19522dd2011c09b002b002c00a805b00ba028403b80230042045c094813f01bd01de005801500b6017403b80a1825218740c98b4480bb028c02dc01500b602ac05b805b002a002c05580a1004a00848a5805c815700fc050c193015a12b456b405b8016039c055801501ce192401f8c99019213343ba85d319d9008e32484c704ce04a409f802100b6045c58640158162008c2638021014203b4094813f0016005406b8f9f01bf037c02d812281bf0dac01040d78c92099c5ac40158c92131c1338129027e05645928015161502c605080a3801604a405140a18046028405880b78c92131c13382d481630284011800b0157195c1b3801715be0f0c62540a18046002c050800b007e186c263803f000e192401083ff15c64c8c2ea8aa703a6209406f40a18042001c230803f0c36035c32484db0c322b7c6558cd92242174c3c2865f29aa231c46481af104a2faca7d81cb0302028411280b10601008e0058023015601de010803100ee1884075836b175502ae094800b006201a630e8afa8047002c0188023007e00949dd8ba500bb00c40348621063e2dac5d583711111008e00580310c3a2bec0188021174a127c2638a9d0ba613ac07f932316d5002e02e86490cba232441293bf118e129c116800b0156008c0948021016e0e5c5a284cd075e1f8443e871f063225ac58540b780ba192432e88c9104a4efc46988930156008c09480b705ca2d3205bc02101da192432e88d3112604a45a0912316410176005802300424b4c05b80310042045c02e40b7816e0084018865d11a6224c18f811716d1002e011813f01f208bc01083590c92129c090865d0312061446388c90016063207cc023004203e426b84b1072e1f3c27e81ad213103e601180ab00ee00c4073849f130e2e7a073c031174902ae0108359004604fc055822d0c92129c32e88c71192209416c94fb0312061400593bf11a6224c07687cb0252008407381591f3e2d3c8918b2681cf2c1c89181be801743c400540b7825200c40108aef02b2206c57e40ab8042008c3e580e7004600840558f9f01d502ae0738023015602dc26980eb03e6134c01880f900c102de018805d016e2da2075c031175d039e01180210f96008c055802101ce00c40a880f90bfa0172055c02300ef04a4034c03115f5008e018802300d200fc07580ab093e03f4a8b8077112224fca7e40fd8886)))) (q (q (ReplayFast.packedGroup 6 0x3cc087823309c619342eb8d41009e2f44002810b043201aa027c4bd046608642d285a70e1e1c5c06d810301e20ce418c807b016235c401282130456013c12d407b89b6126c8c183b707ca01ea08ad0e501e6041455d8aa501af131c06b810e820b02fc08740fb8946131c0b640f3821e1f34980810e81af050ca6140bd86c602f2052c0a5088e111405c40a58136110c05240c981fe000e00180ca816304543e68115260202c464b8215022902c608a87cd01ae032498380b081af2b5406b8c41022a19ec09a80bf18fe2d0c5ce80e11445035e0b081148193175c08a40b1968604540588443019102c608a80b1019319ec63f40b197c62d0c08a849f2492192c650408d811a02e42518086811b127c253808c815300b40644055805a0092024c04902f5013629d81128083079c07d8bf31d2d00ce21e8443022d00b601680c30082194c1d0402d8186010401980870162068400180d72776023408e849f005a05d4091403381aa051409580c30066010408280f300aa00bc0d082f08067035401080c3019604ac061804103424eec25d91210e3a46a42d69425015201341a8893d0f361e5c08781eb0066039421a80b68257035406180410266038406c8137030e00840d0812a8267030c09980d701f2288c0654133808203fa095c7cf0247035409f8085a296021206bc14501ab016c08440c380b6025e01d810880f71c5c061406b81aa1692020d3b700d607343188223044e0124020406b86c201ac31681091a424f5c219846108e611ac0e6806b0c6218b403d8d89012e078c9da84bf1ffa18549db85b3064203e406b80fd021e048c15180ba82473d747ad85551ead035e07e810f124203dc04a888f0546215c7ae8f5b0ac20b82035c78f26324edc3c7876b08e64f5c235846106c2348408580210246035c095813300d618ac44482e4828f034422080aa815f02bc188857722e904e63c8805a825b080c77f411b866a046c0f881ff1dfd046e6e181f51b6102be18880af0ab2150470140af9bf6153485d40a9a65e44243e04079898e0faa013c4af0235002e12784c703de136c12982b101b201e40138ab5001630dc08592e529fe04e4054876b086607949c64079856204b41ca83e3070a125438f932126ca10cc881402780f202bc0a3802716fd051e26284a309d6222487890eb299e532c99f87c90352042c3b5871f22663002057c4c503de024c5558253156a0f0422189b9295a53fc1ae88890e3e042c0a94079828e053c08590f5029a02bc1e04027828e14fc27181ef00f2009c08594ff029a110c55a40278f02056401380a282b3432488b812e804f0eac06287cd1bd5002e0a7800b098a0dc405488890076009c275400b89b613145ff8253056230dc24f84431372002c1ae819d11120db40a9c1a921d620cc899414f89c6009434981b10bfa20dc9ee89170e3e4cfc3b580af025e2ff20a3c4c709c6201440481fd111e2512057c67b0076016c05740a98c52176c0a34007829e02a40a984f7000d054e0a984d726ed02a63e784ab0152054e27c8465000d053e02d814e82a308541cf8393029f04ac0a2c7cf0041028605581b10141000e0018182801b000c006414180062d7209dc00326f504de0018b288267000c56d412b80062b22094c00317a9049e0018b328247000c57041218006189a08fc00318cd04760018ba2822f000c64141158006328a089c0031939043e0018cb68213000c575410180062fe207fc00316b503f60018ca681f3000c65840f7800631e207ac003196503be0018bf481db000c5b740eb80062f7a073c00317dd03960018b5081bf000c65640d9800630f206bc00315a103460018b3e8197000c64940c98006325205cc003191102de0018b488163000c57f40af80062afa056c00318ad02ae0018b1a814b000c60740a38006300a050c003177d027e0018c168137000c60d408d80062ea2043c003173102060018bb080f7000c612407780062dda035c003156101a60018c2080cb000c637406180062b9a02fc00318e901760018c5280b312a44db405780ae0b0a01dc003011900ce6dd8f891a7a3ebc2b38f8708fe36ec7c485651f0a3ebc01985b31cd100ce7e28f551b763e242b38f870abe3e042b28f851f5e0174424803306261b0c02c803a80bb35dc2d88f8c80671ff48b580331e7a01742ce8f8a806754346958e2d0652050401990ca80bb0a0c2cf8e2c80b7000c065405180060fea022c00307ee032a00bc003002e3252004c009052a18c425e80f4806f002414a8631265100560018009052a00540bc81c70c621944183822b006e1e143d980e4807f0cac080803f07be1564860403f8aca45ea018c003189e4e3c644402780065142011c75d0f6644f40154021800605e2004d1110011005631a87cd032d002600493070f9a0022005c4c5105213aa004c003001600248a58015002f005c64140158006002c56881790f9e005200bc00303762f7a00ac003001632240048461010e2f7c03580231879002e00594dd0011002e00b80090016008402280510006009c0018015093e027c51e8c470b6a43d4444888b111e043c08690f121d606bc42d87ed299e34649b281b70ee21db4390827d02ca000c0bc8ca30ba2047c7a190e901b6168419b821b0e5a40e2013c19317cd00860ef8008802b000c554926b15b5) (ReplayFast.packedGroup 6 0x9240818489013a030408d86410f2a05fc218807d04b500c6003800b003e012c23a84dd003a0424018825d1706040c8e640318062147c0384031800e002c00f804b08ea137400e8047007e1e9c02f401d800e042400e824700f601cc45a401fa1ca05ac025800700160eac00f402fa1ca001c03b401f9ed63cec05280690061002e07480150211001e09c803702724394327823300ea022c664824b049203c4066848f0126018c00f8007237a055c01e800b0082191c69586290bd61d14914400b805e4be403f800a805f020c0054007a1ca04e4049801f00c6022c1248cc9049603c40668075046617842cf80070cd24e1a003c48f0c9e19bc01792f900fe001c3d2879705b500be327866f0c8e00bc04185eb000e1e9401c40938116092466491cd00e24be2045c263038a193c2438505096a091c0b9917d22c5011e3d2805e803b00740238e4104b9021e9788db880f70974123850f1705002e3d1800a80eb01ec03a850f28be091a03dc64f25f21414039848728c901de0258109002a04dc055816b01a209ec9788f3a80d702040c3804c801f003c02280e480ab03fc02d810900421f3c06481a1008a3a843d28ea90f4e3a9c23a8e9f060a367c03d805b021200843e780451d421e3c23a87a50f3600041648ea922423abc36486a11d3e510c18282ed074e23746cf8e9d06b2441404582aa809f013c019805b0212034405580210f9e03941d58441224201ac3cd80c9294d013e019819f00b6042406880ab00421f3c0728441009e0b74890404f815603440718136808b003c08984390171010e04b8116807b46f43d3815680730ed43af82da805336ec7c381f91df1009e04a805701550016080802717d61f4c8f3802717d6001423781010fa6031c0a8839917920c6c0198029061a0ae45ed8b6b17ee2f94252822d1cf500a697d85a12275009e08087cd008a2a9c013809300720d3c5b54027807a0402002c00500522f22002c045154e00145f580271616005401c8b6a804f04043e68005008a2a9c0f7832907562ef408082a905820312002c10126e204043e98bbd008a2a9c0198d9917b61d3c0138be5086e0b0404a8093000a1cec47588ed10d6215402182e117920a8c0af8bd2804f00cc5ed81010fa64dd422d8027161606845b58187088a3baa022c791020100e60148bc90476131c08094c31112223432685d721d60bd401c8aa700660114027818b0c962f6c0d08b0b0c322fdc29d8187049a36345f28edd03522f4c0988407017900e626380291792530c4478809111243ac080864d01c21f2438f8d150216052c0ae8092805305840804017802e0874994401788c2035401d8471027e005c01480311c4a0eac79d402980421e6c8904017801203f400b810909c610cc01d808d005208b403b83ed015100a6084803b09c6021c012c19300a9005e084803909c610cc044813b007613b40468889111e43c48758857002e021c076819304ea533c68c94ff26ca009420681b503721dbc3b9810b021a1c7c38282df05a20e2465c80291c9e3d5a00bc03908660424276888f10ae2224878803b0422022403b80eb0526005ca67876b081a3ff400282e080ef00e4219810909da223c42b8809111221bc27184c10422085c04483af00421e943cd878f0002026403b80dd10fa033c0a44099875e084410e8217086607bc044840f05c20b7c00286a5014e026c39f83cf0ea23a9c47c88b90131026e7e38f650bee0494012407784d610341528e971e0a3c04167873f0d4223ec3a8403988d611c402d800900ee042404d809f08660084276879b0f1e222c8908001104a028c71283ab0ede016479d80391ef5026629f8120800b1bcc0024095812a0012049c5d10009023e30f800480f7159c00240238ec6008a00fc01f016501ae09c8364802b04fc00a40338cf6030a007c033001d01a60688137016a02aa030c1390751017e010810880bb1de418140578126001201fc03f0b360012027c7cd00b5013601d80ca808334aca784035814a051c072400f816e10d4068400d8172013407a400b8b2a02bc002400785c6001600380051955001e005809900160034003949f001e1f4425881a125d64b5c020400f96a60036984800a800f00d4007804b26a6018401d800d01de12bc872805d28ae017c003860d037a09ec0344035842a003e9c5800501be003c98180bf17d2175c56e80151696134c0278c690222484441a8865006a1c7c8ec8c49020e474c02b85a6806b193401a9176809f001406f82331a82001406f800f260602fc5f48add002a2d2c01a8729097a023a01ac5e50c32175c32682330232171c291860302160a54a6581b102e1003e00287cd01bd002e02d814500c100162638005020a2eac25184eb111243ac035400581e6043c0028aa501ae003a002c0351756043c0798015001643940028cdb111216d48188b22806b131c08784a309d6222466d8bf08017002c087804f177600d4602807b05122ffa03dc00b021e013c5dd8035180a4394a558baa809f03cc005810f09c6336c444931b0b6a2eac1b28bfe8017002c5d5804f050e22248758bf100d7043c01a8d8d18e1013e07d810e801f058455d400b81e6131c08790e5022a0054002945701ae30b45918cdb001e222405889b90015001608290e5178e131ca61888b10b6222443090eb0942)) (q (ReplayFast.packedGroup 5 0x4322007c4c5001a127c275888921e243ac00780010ca208ac061804f28ae533c99f812703521dac864830f00a9003e00684c5093e13ac4458825027e0024040888921d643c41179457299e532c9b2933f04de06a4033810b021a1c7c390872301ee0c94318865100de017400a80fd00561dbc34e813d058e02b41678058801b030c065400388c2136c8958167226605a442c906b057a0042000c021027e000c00082ad001a17f4026400d828a03e2000c001000a001c9c4803b003100060a2803b001a000400780eb0886039a007c13f028a000401d80a503de011402f8003055a1a4c8788889001e131422194c328ae0364a1f80ba801f04fc02f8003055a05140008693106e245c0d8803b014a07bc022801b28ae34649ee80650ed61c7c86480d3025d000609f8145001a017c00182ad0002207417a90f1111a13b434980e6800300340c08145007604fc02f8003055a00041028209036217dc07580e7093e01e2000c13f00be000c1568181001e07bc0a2800d012200740008207035206c405080e709da2224875845f00a2005c3c690c88003024404481f9027e017c30c81ef003600ec0ee91cd000200a200ec13f00be000c1568181001e07bc006814103ce3be4000c78f0f4a1e6c0008f011e0a1b2439f8026801f015c0478208801b007c0f7803b028a001c007813f00be000c156800d09da2224875801d0326008a013c6a12372510a011c24f1b1a0994009401f83de00ec00380030fe2473200ecd710085006e01d81ef0341000e00d83f9007617b40f7813f00be00740358781000205140d0801f0f4a1e6c22f8ea91d5e1b2439f87771206214474f81ef034234241fc806107560d6426d84bb063a1d2c47e84171d3a000c03682ae803f00ec026806b03de0684750844301f10076328803b0741006e328803b03de0e8400cc1ef00a9005e044802903ee04b200ac05b0212030c0cc80170ca2005431880491add005e22e8016802704a408f800789ba016ca488019000e00cc0f0938921d2077412e80130036518200cd4910572016c02f93bb012e0ab406481a100323a9c00e91210e3a1e5c3c28eab1d52000439687330be63ab475285b11d450076a4882b900b6025c0d080c90109006604b805f07f218e43d3878d0f461e6449e8ea100023aa475780350d921a8474f82c9074e510c1ac82b111ba4bb474e4011875649140118052801703e4065926b01f9000e0d080031d2d001e003800b0032025a005c011003a1754872804b000e042400580c5004e0eac6dc401d805e4394003800b009600740628109004e021a00ec0070016007c025847509ba00746c78031048e) (q (ReplayFast.packedGroup 2 0x23426384eb111243ac1278d711b1a452c0094003800a0004262800d093e13ac44490f121d6003c12a870d0022131424f84eb111243ac68c84e30042131424f84eb027e0ab487a810b111243c412a81a90e1a1dac005800301ed002e27180c30015000e87593650e3e000a008c1a90282049c027933f0ed6) (ReplayFast.packedGroup 1 0xc00281550001001632680008007175c000c0d5028a03e42718001027e030c0018007000a034401280b6800b008409f8003005a0ab4061800909c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34795 : (runProg 6 (evenMask 217) (s34795,get4 s34795 0) p34795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h42 h47 h56 h63 h64 h80 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34795 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R Z7505 u24 24),(R u1 Z3 1)⟩,⟨Z581,Z4351,Z581,Z581⟩,⟨Z1368,(R (R Z5320 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2219,Z6849,Z2219,Z2219⟩⟩,⟨⟨(R u65 Z128 65),Z3594,Z7630,(R u65 Z128 65)⟩,⟨Z904,Z4736,Z904,Z904⟩,⟨(R u29 Z1474 29),(R (R Z5591 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),Z7086,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3856,Z290,Z290⟩,⟨Z1030,Z4922,Z1030,Z1030⟩,⟨(R Z1656 u80 80),Z6146,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2677 u120 120),(R (R Z7301 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,⟨Z1195,Z5096,Z1195,Z1195⟩,⟨Z1857,Z6562,Z1857,Z1857⟩,⟨(R u124 Z3035 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3437,Z7524,(R u65 Z26 65)⟩,⟨(R Z613 u80 80),Z4430,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1400,Z5377,Z1400,Z1400⟩,⟨Z2260,(R (R Z6902 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z167,Z3641,(R (R Z7687 u24 24) u64 64),Z167⟩,⟨Z936,Z4769,Z936,Z936⟩,⟨(R u29 Z1502 29),Z5666,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z329,Z3976,Z329,Z329⟩,⟨(R u93 Z1077 93),Z4954,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1762 u106 106),Z6238,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7319 u64 64),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4190,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1248,Z5132,Z1248,Z1248⟩,⟨(R u102 Z1966 102),Z6751,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z3094 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7550,(R u1 Z43 1)⟩,⟨(R Z694 u16 16),Z4495,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1424,Z5444,Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z6948,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z190,Z3739,Z7748,Z190⟩,⟨Z984,Z4813,Z984,Z984⟩,⟨(R u29 Z1554 29),Z5962,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z7209,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,(R (R Z4022 u42 42) u106 106),Z354,Z354⟩,⟨Z1132,Z4991,Z1132,Z1132⟩,⟨Z1819,(R (R Z6314 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2902 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z538,Z4229,Z538,Z538⟩,⟨Z1310,Z5209,Z1310,Z1310⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z6785 u16 16) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7468 u16 16) u80 80),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,Z7579,(R u1 Z90 1)⟩,⟨(R Z773 u80 80),(R (R Z4563 u42 42) u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1449 124),Z5516,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7054,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z261,Z3797,Z261,Z261⟩,⟨(R Z1014 u24 24),Z4854,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1604 u127 127),Z6046,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2605 113),Z7239,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z4072,Z398,Z398⟩,⟨(R Z1170 u24 24),Z5058,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1835,Z6374,Z1835,Z1835⟩,⟨(R u126 Z2979 126),(R (R Z7418 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z558,(R (R Z4286 u42 42) u106 106),Z558,Z558⟩,⟨Z1347,Z5247,Z1347,Z1347⟩,⟨(R u102 Z2067 102),(R Z6818 u24 24),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3324,(R (R Z7486 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3395,(R Z7510 u24 24),(R u1 Z9 1)⟩,⟨(R Z591 u16 16),Z4378,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1375,Z5335,Z1375,Z1375⟩,⟨Z2229,(R Z6855 u64 64),Z2229,Z2229⟩⟩,⟨⟨Z141,Z3614,(R Z7637 u24 24),Z141⟩,⟨Z920,Z4741,Z920,Z920⟩,⟨(R u93 Z1485 93),Z5603,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z7092,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z294,Z3868,Z294,Z294⟩,⟨Z1034,Z4927,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2714 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,Z4138,Z476,Z476⟩,⟨Z1199,(R (R Z5108 u42 42) u106 106),Z1199,Z1199⟩,⟨Z1861,Z6606,Z1861,Z1861⟩,⟨(R u124 Z3081 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,Z7529,(R u65 Z30 65)⟩,⟨(R Z617 u80 80),Z4450,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1408,Z5419,Z1408,Z1408⟩,⟨Z2273,(R (R Z6933 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z177,Z3647,Z7695,Z177⟩,⟨Z958,Z4779,Z958,Z958⟩,⟨(R u29 Z1508 29),Z5693,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,⟨Z1095,Z4961,Z1095,Z1095⟩,⟨(R Z1788 u39 39),Z6278,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2832 103),(R Z7332 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z512,Z4198,Z512,Z512⟩,⟨(R Z1252 u120 120),Z5143,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6757,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u124 Z3098 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7559,(R u65 Z63 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4516,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1437 u60 60),Z5454,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2333 45),Z6953,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z194,Z3759,Z7770,Z194⟩,⟨Z989,Z4821,Z989,Z989⟩,⟨(R u29 Z1564 29),Z5978,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),(R Z7215 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4030,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1137,Z4997,Z1137,Z1137⟩,⟨Z1823,(R (R Z6330 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u113 Z2933 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,Z4235,Z543,Z543⟩,⟨Z1322,(R (R Z5215 u42 42) u106 106),Z1322,Z1322⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6790 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7472 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,Z7586,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4649 u42 42) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1454 124),Z5532,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2478,(R (R Z7071 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z275,Z3826,Z275,Z275⟩,⟨Z1018,(R (R Z4883 u42 42) u106 106),Z1018,Z1018⟩,⟨(R (R Z1629 u16 16) u64 64),Z6074,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),Z7246,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4080,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1175,Z5062,Z1175,Z1175⟩,⟨Z1845,Z6414,Z1845,Z1845⟩,⟨(R u126 Z2990 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z562,Z4318,Z562,Z562⟩,⟨Z1352,Z5258,Z1352,Z1352⟩,⟨(R u109 Z2122 109),(R Z6827 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3328,Z7490,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z7515,(R u1 Z18 1)⟩,⟨Z599,Z4400,Z599,Z599⟩,⟨Z1382,Z5353,Z1382,Z1382⟩,⟨Z2237,Z6863,Z2237,Z2237⟩⟩,⟨⟨Z158,Z3618,(R (R Z7651 u24 24) u64 64),Z158⟩,⟨Z924,Z4751,Z924,Z924⟩,⟨(R u93 Z1490 93),(R (R Z5632 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R Z7114 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z3882,Z308,Z308⟩,⟨Z1038,Z4937,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6190,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z7310,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,⟨Z1230,Z5116,Z1230,Z1230⟩,⟨Z1865,(R Z6650 u64 64),Z1865,Z1865⟩,⟨(R u124 Z3086 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7534,Z35⟩,⟨(R u45 (R u29 Z637 29) 45),Z4476,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1412,Z5426,Z1412,Z1412⟩,⟨(R u124 Z2278 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z182,Z3722,Z7715,Z182⟩,⟨Z967,Z4794,Z967,Z967⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5733 u42 42) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2549 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3994,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1114,Z4973,Z1114,Z1114⟩,⟨(R u103 Z1797 103),(R (R Z6293 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u56 Z2846 56),(R Z7341 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z519,Z4210,Z519,Z519⟩,⟨(R u93 Z1281 93),(R (R Z5173 u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2009 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z3103 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R Z7567 u24 24),(R u65 Z67 65)⟩,⟨Z741,(R (R Z4528 u42 42) u106 106),Z741,Z741⟩,⟨Z1441,(R (R Z5466 u42 42) u106 106),Z1441,Z1441⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6957,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3763,Z7797,(R u1 Z207 1)⟩,⟨Z997,Z4833,Z997,Z997⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6002,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2587 49),Z7220,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z380,Z4054,Z380,Z380⟩,⟨Z1144,Z5007,Z1144,Z1144⟩,⟨Z1827,(R (R Z6341 u16 16) u80 80),Z1827,Z1827⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩,⟨⟨Z547,Z4258,Z547,Z547⟩,⟨Z1328,Z5225,Z1328,Z1328⟩,⟨(R u56 Z2049 56),Z6797,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3306 126),(R (R Z7477 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,(R Z7596 u64 64),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4654 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1458 124),(R (R Z5544 u42 42) u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7076 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u102 Z282 102),Z3830,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1022,Z4905,Z1022,Z1022⟩,⟨Z1637,Z6094,Z1637,Z1637⟩,⟨Z2628,(R Z7291 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z429,(R (R Z4095 u42 42) u106 106),Z429,Z429⟩,⟨Z1180,Z5075,Z1180,Z1180⟩,⟨Z1849,(R Z6466 u24 24),Z1849,Z1849⟩,⟨(R u63 Z3016 63),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z567,Z4332,Z567,Z567⟩,⟨Z1356,(R (R Z5270 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2193,Z6835,Z2193,Z2193⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z7519,(R u65 Z22 65)⟩,⟨Z606,Z4422,Z606,Z606⟩,⟨Z1391,(R (R Z5366 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2242,Z6881,Z2242,Z2242⟩⟩,⟨⟨Z163,Z3633,(R (R Z7672 u24 24) u64 64),Z163⟩,⟨Z931,Z4757,Z931,Z931⟩,⟨(R u93 Z1496 93),(R (R Z5656 u42 42) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z7174,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3886,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1042,(R (R Z4945 u42 42) u106 106),Z1042,Z1042⟩,⟨(R Z1736 u42 42),Z6222,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2778 126),Z7315,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z499,(R (R Z4163 u42 42) u106 106),Z499,Z499⟩,⟨Z1238,Z5122,Z1238,Z1238⟩,⟨Z1869,(R Z6706 u64 64),Z1869,Z1869⟩,⟨(R u124 Z3090 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,Z7546,(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4490,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,(R (R Z5436 u42 42) u106 106),Z1416,Z1416⟩,⟨(R Z2290 u106 106),(R (R Z6943 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z186,Z3730,Z7734,Z186⟩,⟨Z972,Z4802,Z972,Z972⟩,⟨(R u93 Z1534 93),Z5774,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z7204,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4006,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1119 u24 24),Z4981,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1809 103),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z529,Z4216,Z529,Z529⟩,⟨(R u93 Z1293 93),Z5197,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7464 u16 16) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R Z7575 u24 24),(R u65 Z71 65)⟩,⟨(R Z750 u47 47),Z4534,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1445,Z5494,Z1445,Z1445⟩,⟨Z2446,Z7034,Z2446,Z2446⟩⟩,⟨⟨(R Z244 u101 101),Z3773,(R Z7831 u64 64),(R Z244 u101 101)⟩,⟨Z1004,Z4843,Z1004,Z1004⟩,⟨(R u93 Z1582 93),Z6022,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2591 49),(R Z7234 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z4064,Z389,Z389⟩,⟨Z1148,(R (R Z5036 u42 42) u106 106),Z1148,Z1148⟩,⟨Z1831,Z6350,Z1831,Z1831⟩,⟨(R (R Z2971 u42 42) u62 62),(R (R Z7414 u16 16) u80 80),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩,⟨⟨Z554,Z4266,Z554,Z554⟩,⟨Z1341,Z5236,Z1341,Z1341⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6807,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z3319,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R Z7611 u64 64),(R u65 Z118 65)⟩,⟨Z883,Z4674,Z883,Z883⟩,⟨(R u29 Z1469 29),(R (R Z5567 u42 42) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2494 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3848,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1026,Z4910,Z1026,Z1026⟩,⟨Z1650,(R Z6122 u24 24),Z1650,Z1650⟩,⟨(R u124 Z2663 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1184,Z5088,Z1184,Z1184⟩,⟨Z1853,Z6518,Z1853,Z1853⟩,⟨(R u124 Z3028 124),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z574,Z4345,Z574,Z574⟩,⟨Z1360,(R (R Z5293 u42 42) u106 106),Z1360,Z1360⟩,⟨Z2209,Z6841,Z2209,Z2209⟩,⟨Z3357,(R Z7500 u64 64),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z7506 u24 24),(R u1 Z4 1)⟩,⟨Z585,Z4352,Z585,Z585⟩,⟨Z1369,Z5322,Z1369,Z1369⟩,⟨Z2220,Z6850,Z2220,Z2220⟩⟩,⟨⟨(R u65 Z129 65),Z3595,(R Z7633 u24 24),(R u65 Z129 65)⟩,⟨Z906,Z4737,Z906,Z906⟩,⟨(R u29 Z1477 29),Z5593,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),Z7088,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3857,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1031,Z4924,Z1031,Z1031⟩,⟨(R Z1657 u80 80),Z6154,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2682 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,⟨Z1196,Z5097,Z1196,Z1196⟩,⟨Z1858,Z6574,Z1858,Z1858⟩,⟨(R Z3051 u127 127),(R (R Z7435 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,Z7525,(R u65 Z27 65)⟩,⟨(R Z614 u80 80),(R (R Z4442 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1403,(R (R Z5397 u42 42) u106 106),Z1403,Z1403⟩,⟨(R (R Z2263 u42 42) u60 60),Z6903,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩⟩,⟨⟨Z172,Z3642,Z7688,Z172⟩,⟨Z941,Z4771,Z941,Z941⟩,⟨(R u29 Z1503 29),Z5667,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3978,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1082 93),Z4956,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z6254,Z1765,Z1765⟩,⟨(R u63 (R u56 Z2792 56) 63),(R Z7320 u24 24),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4192,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1249 u120 120),Z5133,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u102 Z1969 102),(R Z6752 u24 24),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z3095 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R Z7551 u64 64),(R u1 Z44 1)⟩,⟨(R Z695 u16 16),Z4496,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1425,(R (R Z5447 u42 42) u106 106),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6949,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z191,Z3741,(R Z7753 u64 64),Z191⟩,⟨Z985,Z4815,Z985,Z985⟩,⟨(R u29 Z1555 29),Z5966,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z7212,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,(R (R Z4023 u42 42) u106 106),Z357,Z357⟩,⟨Z1133,Z4992,Z1133,Z1133⟩,⟨Z1820,(R (R Z6318 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2921 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,Z4230,Z539,Z539⟩,⟨Z1315,Z5210,Z1315,Z1315⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z6786 u16 16) u80 80),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,Z7581,(R u1 Z91 1)⟩,⟨(R Z774 u80 80),(R (R Z4564 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1451,(R (R Z5525 u42 42) u106 106),Z1451,Z1451⟩,⟨Z2466,(R (R Z7068 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z264,Z3799,Z264,Z264⟩,⟨(R Z1015 u24 24),(R (R Z4861 u42 42) u106 106),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1606,(R Z6054 u24 24),Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z7241,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4074,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1171 u24 24),Z5059,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1836,Z6378,Z1836,Z1836⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7419 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z559,Z4294,Z559,Z559⟩,⟨Z1348,Z5248,Z1348,Z1348⟩,⟨(R u102 Z2069 102),(R Z6822 u24 24),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3325,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3399,(R (R Z7511 u24 24) u64 64),(R u1 Z10 1)⟩,⟨Z593,Z4384,Z593,Z593⟩,⟨Z1376,Z5340,Z1376,Z1376⟩,⟨Z2230,Z6856,Z2230,Z2230⟩⟩,⟨⟨Z146,Z3615,(R Z7640 u24 24),Z146⟩,⟨Z921,(R (R Z4744 u42 42) u106 106),Z921,Z921⟩,⟨(R u93 Z1486 93),(R (R Z5610 u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z7093,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1035,(R (R Z4930 u42 42) u106 106),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2720 113),Z7307,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4142,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1200,Z5109,Z1200,Z1200⟩,⟨Z1862,Z6630,Z1862,Z1862⟩,⟨(R u124 Z3083 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R Z7530 u64 64),(R u65 Z31 65)⟩,⟨Z618,Z4452,Z618,Z618⟩,⟨Z1409,Z5420,Z1409,Z1409⟩,⟨(R u124 Z2274 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z178,Z3649,Z7702,Z178⟩,⟨Z959,Z4784,Z959,Z959⟩,⟨(R u93 Z1527 93),(R (R Z5710 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3986,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1101,Z4966,Z1101,Z1101⟩,⟨Z1789,Z6282,Z1789,Z1789⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7336 u24 24),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z513,Z4200,Z513,Z513⟩,⟨(R Z1253 u120 120),(R (R Z5150 u42 42) u106 106),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z6761,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u124 Z3099 124),(R (R Z7456 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R Z7560 u64 64),(R u65 Z64 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z4525 u42 42) u106 106),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1438 u60 60),(R (R Z5457 u42 42) u106 106),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2409 109),Z6954,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R Z7775 u64 64),(R u1 Z195 1)⟩,⟨Z991,Z4826,Z991,Z991⟩,⟨(R u29 Z1565 29),Z5986,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),Z7216,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4031,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1140,Z5002,Z1140,Z1140⟩,⟨Z1824,(R (R Z6333 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2939 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z544,Z4236,Z544,Z544⟩,⟨Z1323,Z5216,Z1323,Z1323⟩,⟨Z2030,(R (R Z6791 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R Z7587 u64 64),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4650 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1455 124),(R (R Z5535 u42 42) u106 106),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2482 u110 110),(R (R Z7072 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z276,Z3827,Z276,Z276⟩,⟨Z1019,(R (R Z4884 u42 42) u106 106),Z1019,Z1019⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6078,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R Z7247 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4084,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1177,(R (R Z5066 u42 42) u106 106),Z1177,Z1177⟩,⟨Z1846,Z6422,Z1846,Z1846⟩,⟨Z2999,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z563,Z4322,Z563,Z563⟩,⟨Z1353,(R (R Z5261 u42 42) u106 106),Z1353,Z1353⟩,⟨(R Z2133 u106 106),(R (R Z6828 u24 24) u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3333,Z7491,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,Z7516,(R u65 Z19 65)⟩,⟨Z600,Z4401,Z600,Z600⟩,⟨Z1383,(R (R Z5356 u42 42) u106 106),Z1383,Z1383⟩,⟨Z2238,Z6866,Z2238,Z2238⟩⟩,⟨⟨Z159,Z3619,(R Z7658 u24 24),Z159⟩,⟨Z926,Z4753,Z926,Z926⟩,⟨(R u93 Z1491 93),(R (R Z5633 u42 42) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),Z7125,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3883,Z314,Z314⟩,⟨Z1039,Z4939,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6194,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u126 Z2769 126),Z7311,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z491,Z4150,Z491,Z491⟩,⟨Z1232,Z5117,Z1232,Z1232⟩,⟨Z1866,Z6658,Z1866,Z1866⟩,⟨(R u124 Z3087 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z7536,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4486 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,Z5431,Z1413,Z1413⟩,⟨(R u124 Z2285 124),(R (R Z6939 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z183,Z3724,Z7727,Z183⟩,⟨Z969,Z4799,Z969,Z969⟩,⟨(R u93 Z1531 93),Z5738,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3996,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1116 u24 24),Z4974,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1798 103),(R (R Z6294 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 Z2852 56),(R (R Z7342 u24 24) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z522,Z4211,Z522,Z522⟩,⟨(R u93 Z1286 93),Z5178,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2010 103),(R Z6778 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z3195 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,(R Z7569 u24 24),(R u65 Z68 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4530,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1442,Z5468,Z1442,Z1442⟩,⟨(R u109 Z2421 109),(R Z6958 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R Z7802 u64 64),(R u65 Z221 65)⟩,⟨Z998,Z4838,Z998,Z998⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6006,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2588 49),Z7224,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z382,Z4056,Z382,Z382⟩,⟨Z1145,(R (R Z5014 u42 42) u106 106),Z1145,Z1145⟩,⟨Z1828,(R (R Z6342 u16 16) u80 80),Z1828,Z1828⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z548,Z4260,Z548,Z548⟩,⟨Z1329,(R (R Z5228 u42 42) u106 106),Z1329,Z1329⟩,⟨(R u56 Z2050 56),Z6799,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3309 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7602,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4655 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1459 124),Z5545,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R Z7077 u16 16) u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨(R u102 Z283 102),Z3842,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1023,Z4906,Z1023,Z1023⟩,⟨Z1641,Z6102,Z1641,Z1641⟩,⟨(R u56 Z2647 56),(R (R Z7293 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4096 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1181,Z5077,Z1181,Z1181⟩,⟨Z1850,Z6494,Z1850,Z1850⟩,⟨(R u63 Z3017 63),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z568,(R (R Z4342 u42 42) u106 106),Z568,Z568⟩,⟨Z1357,Z5271,Z1357,Z1357⟩,⟨Z2197,Z6836,Z2197,Z2197⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,Z7520,(R u65 Z23 65)⟩,⟨Z607,Z4424,Z607,Z607⟩,⟨Z1394,Z5368,Z1394,Z1394⟩,⟨Z2247,(R Z6882 u64 64),Z2247,Z2247⟩⟩,⟨⟨Z164,Z3635,(R (R Z7681 u24 24) u64 64),Z164⟩,⟨Z932,Z4758,Z932,Z932⟩,⟨(R (R u93 Z1499 93) u125 125),Z5657,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2521 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3973,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1044 29),Z4947,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6226,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u102 Z2779 102),Z7316,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z502,(R (R Z4164 u42 42) u106 106),Z502,Z502⟩,⟨Z1239,Z5127,Z1239,Z1239⟩,⟨Z1870,(R (R Z6716 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u124 Z3091 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7547,(R u1 Z40 1)⟩,⟨Z671,Z4492,Z671,Z671⟩,⟨Z1418,Z5437,Z1418,Z1418⟩,⟨(R u45 Z2298 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z187,Z3732,Z7735,Z187⟩,⟨Z979,Z4803,Z979,Z979⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5838 u42 42) u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2554 113),Z7205,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4007,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1121 u24 24),(R (R Z4984 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1810 103),(R (R Z6305 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4226 u42 42) u106 106),Z531,Z531⟩,⟨Z1304,Z5198,Z1304,Z1304⟩,⟨(R u103 Z2020 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7465 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3528,(R Z7576 u24 24),Z87⟩,⟨Z767,Z4535,Z767,Z767⟩,⟨(R u124 Z1446 124),Z5510,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7038 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z247,Z3774,Z7849,Z247⟩,⟨Z1005,Z4844,Z1005,Z1005⟩,⟨(R u93 Z1590 93),(R Z6026 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R Z7236 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z4066,Z391,Z391⟩,⟨Z1160,(R (R Z5037 u42 42) u106 106),Z1160,Z1160⟩,⟨Z1832,Z6358,Z1832,Z1832⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R Z7415 u16 16) u80 80),(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩,⟨⟨Z555,Z4268,Z555,Z555⟩,⟨Z1343,(R (R Z5240 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u103 Z2061 103),Z6809,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3320,(R (R Z7483 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,Z7615,(R u65 Z125 65)⟩,⟨Z894,Z4733,Z894,Z894⟩,⟨(R u29 Z1470 29),Z5572,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2496 49),Z7082,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z287,Z3849,Z287,Z287⟩,⟨Z1027,(R (R Z4914 u42 42) u106 106),Z1027,Z1027⟩,⟨(R Z1653 u80 80),Z6126,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u124 Z2668 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1186,Z5089,Z1186,Z1186⟩,⟨Z1854,Z6534,Z1854,Z1854⟩,⟨(R u124 Z3029 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z575,Z4346,Z575,Z575⟩,⟨Z1362,Z5298,Z1362,Z1362⟩,⟨(R Z2211 u47 47),Z6842,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3359,(R Z7501 u24 24),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R Z7507 u24 24),(R u1 Z5 1)⟩,⟨(R Z586 u16 16),Z4370,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1370,Z5330,Z1370,Z1370⟩,⟨Z2223,Z6853,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z130 65),Z3596,(R Z7634 u24 24),(R u65 Z130 65)⟩,⟨Z907,Z4738,Z907,Z907⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5601 u42 42) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2509 113),Z7089,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3861,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1032,Z4925,Z1032,Z1032⟩,⟨(R Z1658 u80 80),Z6158,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2694 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z465,Z4134,Z465,Z465⟩,⟨Z1197,Z5102,Z1197,Z1197⟩,⟨Z1859,Z6578,Z1859,Z1859⟩,⟨(R u124 Z3079 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,Z7526,(R u65 Z28 65)⟩,⟨Z615,(R (R Z4443 u42 42) u106 106),Z615,Z615⟩,⟨Z1406,(R (R Z5398 u42 42) u106 106),Z1406,Z1406⟩,⟨(R (R Z2266 u42 42) u60 60),Z6918,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩⟩,⟨⟨Z175,Z3644,Z7690,Z175⟩,⟨Z944,Z4774,Z944,Z944⟩,⟨(R u29 Z1505 29),(R (R Z5687 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z3982,Z331,Z331⟩,⟨(R u93 Z1083 93),(R (R Z4959 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),Z6266,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7321,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4194,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1250 u120 120),(R (R Z5141 u42 42) u106 106),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6753,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u124 Z3096 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7555,(R u1 Z45 1)⟩,⟨Z714,Z4514,Z714,Z714⟩,⟨Z1427,Z5448,Z1427,Z1427⟩,⟨(R u109 Z2324 109),Z6950,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z192,Z3756,Z7763,Z192⟩,⟨Z986,Z4816,Z986,Z986⟩,⟨(R u29 Z1556 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z7213,Z2575,Z2575⟩⟩,⟨⟨Z360,(R (R Z4024 u42 42) u106 106),Z360,Z360⟩,⟨Z1134,(R (R Z4995 u42 42) u106 106),Z1134,Z1134⟩,⟨Z1821,(R (R Z6322 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2927 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4232,Z541,Z541⟩,⟨Z1316,Z5211,Z1316,Z1316⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z6787 u16 16) u80 80),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,Z7584,(R u1 Z92 1)⟩,⟨Z776,Z4568,Z776,Z776⟩,⟨(R u124 Z1452 124),Z5526,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2467,(R (R Z7069 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z269 u38 38),Z3800,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1016,Z4862,Z1016,Z1016⟩,⟨(R (R Z1627 u16 16) u24 24),Z6058,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2613 113),Z7244,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,Z4076,Z402,Z402⟩,⟨(R Z1172 u24 24),Z5060,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1837,Z6386,Z1837,Z1837⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7420 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z560,Z4314,Z560,Z560⟩,⟨Z1349,(R (R Z5251 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2083,(R Z6823 u24 24),Z2083,Z2083⟩,⟨Z3326,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3408,Z7512,(R u1 Z11 1)⟩,⟨Z594,(R (R Z4394 u42 42) u106 106),Z594,Z594⟩,⟨Z1380,Z5342,Z1380,Z1380⟩,⟨Z2235,Z6857,Z2235,Z2235⟩⟩,⟨⟨Z147,Z3616,(R Z7641 u24 24),Z147⟩,⟨Z922,Z4745,Z922,Z922⟩,⟨(R u93 Z1487 93),Z5611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R Z7094 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z302,Z3880,Z302,Z302⟩,⟨Z1036,Z4931,Z1036,Z1036⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z7308 u24 24),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R Z483 u42 42),Z4144,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1228,Z5110,Z1228,Z1228⟩,⟨Z1863,Z6638,Z1863,Z1863⟩,⟨(R u124 Z3084 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z7532,(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4470,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,Z5421,Z1410,Z1410⟩,⟨Z2275,(R (R Z6935 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z180,Z3651,Z7703,Z180⟩,⟨Z960,Z4789,Z960,Z960⟩,⟨(R u93 Z1528 93),Z5712,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3990,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1102,Z4969,Z1102,Z1102⟩,⟨(R Z1791 u39 39),Z6286,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2841 56),(R Z7337 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z515,Z4202,Z515,Z515⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6762,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u124 Z3101 124),(R (R Z7457 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,Z7561,(R u65 Z65 65)⟩,⟨(R Z722 u110 110),(R (R Z4526 u42 42) u106 106),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1439 u60 60),Z5458,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6955,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,Z7776,(R u1 Z200 1)⟩,⟨Z992,Z4828,Z992,Z992⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5990,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2579 49),Z7217,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4050,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1142,(R (R Z5005 u42 42) u106 106),Z1142,Z1142⟩,⟨Z1825,(R (R Z6334 u16 16) u80 80),Z1825,Z1825⟩,⟨(R Z2942 u125 125),(R (R Z7408 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z545,Z4254,Z545,Z545⟩,⟨Z1325,Z5217,Z1325,Z1325⟩,⟨(R u56 Z2047 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7474 u16 16) u80 80),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,Z7588,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4651 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1456,Z5536,Z1456,Z1456⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7073 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u102 Z277 102),Z3828,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1020,Z4889,Z1020,Z1020⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6086,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),(R Z7277 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,(R (R Z4093 u42 42) u106 106),Z406,Z406⟩,⟨Z1178,Z5067,Z1178,Z1178⟩,⟨Z1847,Z6426,Z1847,Z1847⟩,⟨(R u63 Z3011 63),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z564,Z4324,Z564,Z564⟩,⟨Z1354,Z5262,Z1354,Z1354⟩,⟨Z2189,Z6830,Z2189,Z2189⟩,⟨Z3335,Z7492,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,Z7517,(R u65 Z20 65)⟩,⟨Z601,Z4402,Z601,Z601⟩,⟨Z1388,Z5357,Z1388,Z1388⟩,⟨Z2239,Z6867,Z2239,Z2239⟩⟩,⟨⟨Z160,Z3620,(R (R Z7666 u24 24) u64 64),Z160⟩,⟨Z929,Z4754,Z929,Z929⟩,⟨(R u93 Z1493 93),Z5638,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z7170,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3884,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1040,Z4940,Z1040,Z1040⟩,⟨(R (R Z1734 u38 38) u42 42),Z6206,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u102 Z2770 102),Z7313,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,⟨Z1233,(R (R Z5120 u42 42) u106 106),Z1233,Z1233⟩,⟨Z1867,Z6666,Z1867,Z1867⟩,⟨(R u124 Z3088 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,Z7537,(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4487 u42 42) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,Z5432,Z1414,Z1414⟩,⟨(R u124 Z2287 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z184,Z3726,Z7730,Z184⟩,⟨Z970,Z4800,Z970,Z970⟩,⟨(R u93 Z1532 93),(R (R Z5768 u42 42) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z7202,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,Z3998,Z343,Z343⟩,⟨(R Z1117 u24 24),Z4979,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1800,(R (R Z6298 u16 16) u80 80),Z1800,Z1800⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7376 u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z524,Z4212,Z524,Z524⟩,⟨(R u93 Z1287 93),Z5194,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2011 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z3199 126),(R (R Z7461 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,(R Z7571 u24 24),(R u65 Z69 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4531,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u124 Z1443 124),(R (R Z5488 u42 42) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6981 u24 24) u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R Z7816 u64 64),(R u65 Z226 65)⟩,⟨Z999,Z4839,Z999,Z999⟩,⟨(R u93 Z1580 93),Z6014,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),Z7225,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z385,Z4059,Z385,Z385⟩,⟨Z1146,Z5015,Z1146,Z1146⟩,⟨Z1829,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1829,Z1829⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R Z7412 u16 16) u80 80),(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩,⟨⟨Z550,Z4262,Z550,Z550⟩,⟨Z1330,Z5230,Z1330,Z1330⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z6805 u64 64),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z3317,(R (R Z7479 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,Z7603,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4656 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1460,Z5546,Z1460,Z1460⟩,⟨(R u49 Z2490 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z284,Z3843,Z284,Z284⟩,⟨Z1024,Z4908,Z1024,Z1024⟩,⟨Z1643,(R (R Z6110 u16 16) u80 80),Z1643,Z1643⟩,⟨(R Z2652 u60 60),(R (R Z7294 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1182,(R (R Z5081 u42 42) u106 106),Z1182,Z1182⟩,⟨Z1851,Z6506,Z1851,Z1851⟩,⟨(R u63 Z3018 63),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z569,(R (R Z4343 u42 42) u106 106),Z569,Z569⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨Z2198,Z6839,Z2198,Z2198⟩,⟨Z3352,Z7498,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R Z7521 u64 64),(R u65 Z24 65)⟩,⟨Z611,Z4425,Z611,Z611⟩,⟨Z1395,(R (R Z5375 u42 42) u106 106),Z1395,Z1395⟩,⟨Z2249,(R (R Z6886 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z165,Z3637,(R Z7682 u24 24),Z165⟩,⟨Z933,(R (R Z4761 u42 42) u106 106),Z933,Z933⟩,⟨Z1500,Z5658,Z1500,Z1500⟩,⟨Z2522,(R (R Z7189 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z326 u39 39),Z3974,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1070 93),Z4952,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1750 102),(R Z6230 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2780 102) 126),Z7317,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z506,Z4165,Z506,Z506⟩,⟨Z1241,Z5128,Z1241,Z1241⟩,⟨(R u102 Z1962 102),(R (R Z6733 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z3092 124),(R (R Z7449 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7548,(R u1 Z41 1)⟩,⟨(R Z692 u16 16),Z4493,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1419,Z5438,Z1419,Z1419⟩,⟨(R u45 Z2301 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z188,Z3733,Z7741,Z188⟩,⟨Z980,(R (R Z4806 u42 42) u106 106),Z980,Z980⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5954,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2555 113),Z7206,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z347,Z4008,Z347,Z347⟩,⟨Z1122,Z4985,Z1122,Z1122⟩,⟨Z1815,(R (R Z6306 u16 16) u80 80),Z1815,Z1815⟩,⟨Z2893,(R (R Z7400 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z533,(R (R Z4227 u42 42) u106 106),Z533,Z533⟩,⟨Z1307,(R (R Z5201 u42 42) u106 106),Z1307,Z1307⟩,⟨(R u103 Z2021 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7466 u16 16) u80 80),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3530,(R (R Z7577 u24 24) u64 64),Z88⟩,⟨(R Z771 u80 80),Z4536,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1447,(R (R Z5514 u42 42) u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7039,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z249,Z3793,Z249,Z249⟩,⟨Z1009,Z4849,Z1009,Z1009⟩,⟨(R u93 Z1591 93),Z6034,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z4068,Z392,Z392⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨Z1833,Z6362,Z1833,Z1833⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7416 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z556,Z4270,Z556,Z556⟩,⟨Z1344,Z5241,Z1344,Z1344⟩,⟨(R u103 Z2063 103),Z6811,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3321,(R (R Z7484 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7616,(R u65 Z126 65)⟩,⟨Z900,Z4734,Z900,Z900⟩,⟨(R u29 Z1471 29),Z5587,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2497 49),Z7084,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3854,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1028,Z4915,Z1028,Z1028⟩,⟨Z1654,Z6130,Z1654,Z1654⟩,⟨(R u124 Z2669 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4126,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1190,Z5091,Z1190,Z1190⟩,⟨Z1855,Z6542,Z1855,Z1855⟩,⟨(R u124 Z3033 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z579,Z4348,Z579,Z579⟩,⟨Z1363,Z5314,Z1363,Z1363⟩,⟨(R Z2212 u47 47),(R Z6847 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3373,(R Z7502 u24 24),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3393,(R Z7509 u24 24),(R u1 Z8 1)⟩,⟨(R Z588 u16 16),Z4374,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1374,(R (R Z5333 u42 42) u106 106),Z1374,Z1374⟩,⟨Z2224,Z6854,Z2224,Z2224⟩⟩,⟨⟨Z139,Z3613,(R Z7636 u24 24),Z139⟩,⟨Z908,Z4740,Z908,Z908⟩,⟨(R u93 Z1484 93),Z5602,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z7090,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3866,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1033,Z4926,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,⟨Z1198,Z5104,Z1198,Z1198⟩,⟨Z1860,Z6586,Z1860,Z1860⟩,⟨(R u124 Z3080 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,Z7528,(R u65 Z29 65)⟩,⟨(R Z616 u80 80),(R (R Z4444 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1407,Z5418,Z1407,Z1407⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z6932 u16 16) u80 80),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩⟩,⟨⟨Z176,Z3645,Z7694,Z176⟩,⟨Z957,(R (R Z4777 u42 42) u106 106),Z957,Z957⟩,⟨(R u29 Z1506 29),(R (R Z5688 u42 42) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3983,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1091,Z4960,Z1091,Z1091⟩,⟨(R Z1787 u39 39),Z6270,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2829 103),Z7323,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z511 u106 106),Z4196,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1251 u120 120),Z5142,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z6754,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u124 Z3097 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7558,(R u65 Z62 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4515,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1430,Z5449,Z1430,Z1430⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z6952,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩⟩,⟨⟨Z193,Z3758,Z7769,Z193⟩,⟨Z988,(R (R Z4819 u42 42) u106 106),Z988,Z988⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5974,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2576 49),(R Z7214 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z4026,Z366,Z366⟩,⟨Z1135,Z4996,Z1135,Z1135⟩,⟨Z1822,(R (R Z6326 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2928 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4234,Z542,Z542⟩,⟨Z1321,Z5212,Z1321,Z1321⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z6789 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7471 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3542,Z7585,(R u1 Z99 1)⟩,⟨Z830,Z4570,Z830,Z830⟩,⟨Z1453,Z5527,Z1453,Z1453⟩,⟨Z2469,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z270 u38 38),Z3823,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1017,Z4863,Z1017,Z1017⟩,⟨(R (R Z1628 u24 24) u64 64),Z6062,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2614 113),Z7245,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4078,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1173 u24 24),Z5061,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1838,Z6406,Z1838,Z1838⟩,⟨(R u124 Z2987 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z561,Z4316,Z561,Z561⟩,⟨Z1350,Z5253,Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R Z6826 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3327,(R Z7489 u24 24),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z7513,(R u1 Z12 1)⟩,⟨Z595,Z4398,Z595,Z595⟩,⟨Z1381,Z5347,Z1381,Z1381⟩,⟨Z2236,(R Z6862 u64 64),Z2236,Z2236⟩⟩,⟨⟨Z148,Z3617,(R (R Z7642 u24 24) u64 64),Z148⟩,⟨Z923,Z4746,Z923,Z923⟩,⟨(R u93 Z1489 93),Z5612,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),Z7096,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z305,Z3881,Z305,Z305⟩,⟨Z1037,Z4932,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6186 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2734,Z7309,Z2734,Z2734⟩⟩,⟨⟨Z486,Z4146,Z486,Z486⟩,⟨Z1229,Z5115,Z1229,Z1229⟩,⟨Z1864,Z6642,Z1864,Z1864⟩,⟨(R u124 Z3085 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7533,(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4471,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,(R (R Z5424 u42 42) u106 106),Z1411,Z1411⟩,⟨(R u124 Z2276 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z181,Z3719,Z7714,Z181⟩,⟨Z962,(R (R Z4792 u42 42) u106 106),Z962,Z962⟩,⟨(R u93 Z1529 93),(R (R Z5732 u42 42) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z340,Z3992,Z340,Z340⟩,⟨Z1112,(R (R Z4972 u42 42) u106 106),Z1112,Z1112⟩,⟨(R u103 Z1796 103),(R Z6290 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 Z2843 56),(R Z7340 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z518,Z4206,Z518,Z518⟩,⟨(R u29 Z1255 29),(R (R Z5172 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2008 103),(R Z6763 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3102 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7564,(R u65 Z66 65)⟩,⟨Z724,(R (R Z4527 u42 42) u106 106),Z724,Z724⟩,⟨Z1440,Z5459,Z1440,Z1440⟩,⟨(R u109 Z2412 109),Z6956,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R Z7781 u64 64),(R u1 Z206 1)⟩,⟨Z993,(R (R Z4831 u42 42) u106 106),Z993,Z993⟩,⟨(R u29 Z1567 29),Z5994,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),Z7218,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4052,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1143,Z5006,Z1143,Z1143⟩,⟨Z1826,(R (R Z6338 u16 16) u80 80),Z1826,Z1826⟩,⟨Z2946,(R (R Z7409 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z546,Z4256,Z546,Z546⟩,⟨Z1327,Z5224,Z1327,Z1327⟩,⟨Z2048,Z6796,Z2048,Z2048⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7475 u16 16) u80 80),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,Z7590,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4652 u42 42) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 Z1457 124),Z5537,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7074 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z281,Z3829,Z281,Z281⟩,⟨Z1021,Z4904,Z1021,Z1021⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6090,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2626,Z7290,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4094 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1179,Z5068,Z1179,Z1179⟩,⟨Z1848,(R Z6458 u24 24),Z1848,Z1848⟩,⟨(R u63 Z3012 63),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z565,Z4326,Z565,Z565⟩,⟨Z1355,Z5263,Z1355,Z1355⟩,⟨Z2191,Z6832,Z2191,Z2191⟩,⟨Z3337,Z7494,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z7518,(R u65 Z21 65)⟩,⟨Z605,Z4403,Z605,Z605⟩,⟨Z1389,Z5358,Z1389,Z1389⟩,⟨Z2240,(R Z6868 u64 64),Z2240,Z2240⟩⟩,⟨⟨Z162,Z3632,(R Z7671 u24 24),Z162⟩,⟨Z930,Z4755,Z930,Z930⟩,⟨(R u93 Z1494 93),Z5653,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3885,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1041,Z4942,Z1041,Z1041⟩,⟨(R Z1735 u38 38),Z6210,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 (R u102 Z2777 102) 126),Z7314,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z497,(R (R Z4162 u42 42) u106 106),Z497,Z497⟩,⟨Z1235,Z5121,Z1235,Z1235⟩,⟨Z1868,Z6694,Z1868,Z1868⟩,⟨(R u124 Z3089 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z7538 u64 64),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4488 u42 42) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1415,Z5433,Z1415,Z1415⟩,⟨(R u124 Z2288 124),(R (R Z6942 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z185,Z3729,Z7733,Z185⟩,⟨Z971,Z4801,Z971,Z971⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5769 u42 42) u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2552 113),(R Z7203 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4002,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1118 u24 24),Z4980,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1808 103),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7382 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z525,Z4214,Z525,Z525⟩,⟨(R u93 Z1292 93),Z5195,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2012 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u126 Z3202 126),(R (R Z7462 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R Z7572 u24 24),(R u65 Z70 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4532,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1444,(R (R Z5489 u42 42) u106 106),Z1444,Z1444⟩,⟨Z2435,Z6989,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7830,(R u65 Z232 65)⟩,⟨Z1003,(R (R Z4842 u42 42) u106 106),Z1003,Z1003⟩,⟨(R u93 Z1581 93),Z6018,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),(R Z7227 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,⟨Z1147,Z5016,Z1147,Z1147⟩,⟨Z1830,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1830,Z1830⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7413 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z551,Z4264,Z551,Z551⟩,⟨Z1335,Z5235,Z1335,Z1335⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z6806 u24 24),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z3318,(R (R Z7481 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,(R Z7604 u64 64),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4673,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1468 29),(R (R Z5566 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z285,Z3847,Z285,Z285⟩,⟨Z1025,Z4909,Z1025,Z1025⟩,⟨Z1647,Z6114,Z1647,Z1647⟩,⟨(R u124 Z2662 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4102,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1183,Z5083,Z1183,Z1183⟩,⟨Z1852,Z6510,Z1852,Z1852⟩,⟨(R Z3023 u60 60),(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z573,(R (R Z4344 u42 42) u106 106),Z573,Z573⟩,⟨Z1359,(R (R Z5292 u42 42) u106 106),Z1359,Z1359⟩,⟨Z2199,Z6840,Z2199,Z2199⟩,⟨Z3355,Z7499,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z7522,(R u65 Z25 65)⟩,⟨(R Z612 u80 80),Z4426,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1396,Z5376,Z1396,Z1396⟩,⟨Z2251,Z6887,Z2251,Z2251⟩⟩,⟨⟨Z166,Z3639,(R (R Z7686 u24 24) u64 64),Z166⟩,⟨Z934,Z4763,Z934,Z934⟩,⟨(R u29 Z1501 29),(R (R Z5665 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z328,Z3975,Z328,Z328⟩,⟨(R u93 Z1076 93),Z4953,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1751 102),(R (R Z6234 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2787,Z7318,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u106 106),Z4166,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1244,(R (R Z5131 u42 42) u106 106),Z1244,Z1244⟩,⟨(R u102 Z1963 102),(R (R Z6749 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z3093 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7549,(R u1 Z42 1)⟩,⟨(R Z693 u16 16),Z4494,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1421,Z5443,Z1421,Z1421⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6946,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z189,Z3735,Z7742,Z189⟩,⟨Z983,Z4808,Z983,Z983⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R u113 Z2556 113),Z7208,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z4012,Z353,Z353⟩,⟨Z1125,Z4986,Z1125,Z1125⟩,⟨Z1818,(R (R Z6310 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2895 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,(R (R Z4228 u42 42) u106 106),Z536,Z536⟩,⟨Z1309,Z5203,Z1309,Z1309⟩,⟨(R u103 Z2022 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,Z7578,(R u1 Z89 1)⟩,⟨(R Z772 u80 80),(R (R Z4562 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 Z1448 124),Z5515,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7053 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z255,Z3794,Z255,Z255⟩,⟨(R Z1010 u24 24),(R (R Z4852 u42 42) u106 106),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1593 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),Z7238,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z395,Z4070,Z395,Z395⟩,⟨(R Z1169 u24 24),Z5057,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,Z6366,Z1834,Z1834⟩,⟨(R u124 Z2976 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z557,Z4275,Z557,Z557⟩,⟨Z1345,Z5242,Z1345,Z1345⟩,⟨(R u103 Z2065 103),(R Z6817 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3323,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7617 u64 64),(R u65 Z127 65)⟩,⟨Z901,Z4735,Z901,Z901⟩,⟨(R u29 Z1473 29),Z5588,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z7085,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3855,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1029,Z4916,Z1029,Z1029⟩,⟨(R Z1655 u80 80),Z6142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u124 Z2674 124),(R (R Z7300 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,⟨Z1193,(R (R Z5095 u42 42) u106 106),Z1193,Z1193⟩,⟨Z1856,Z6546,Z1856,Z1856⟩,⟨(R u124 Z3034 124),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z580,Z4350,Z580,Z580⟩,⟨Z1365,Z5317,Z1365,Z1365⟩,⟨Z2217,Z6848,Z2217,Z2217⟩,⟨Z3375,(R Z7503 u24 24),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34795 ok34795)
