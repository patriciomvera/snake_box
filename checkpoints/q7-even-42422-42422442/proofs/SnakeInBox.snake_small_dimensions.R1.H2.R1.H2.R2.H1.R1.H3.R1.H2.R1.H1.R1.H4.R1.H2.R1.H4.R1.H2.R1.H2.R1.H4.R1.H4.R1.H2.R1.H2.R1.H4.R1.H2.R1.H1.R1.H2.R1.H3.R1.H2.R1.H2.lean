import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359083) (lf 57349) (lf 57349)) (node (lf 131404458762415) (lf 1080962874132037648) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 1135017065582428232) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 7305658340891777351716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1188989885118226438) (lf 131952334995472) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 135801968418967) (lf 819749694476828716) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1130517866820010022) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 891820490170613828) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 1080959575597252654) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1153022668803866632) (lf 7315693637) (lf 7315693637)) (node (lf 17249042672) (lf 8707800059272789360708) (lf 17249042672) (lf 17249042672))) (node (node (lf 15637815461) (lf 139651063988300) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035269) (lf 900819985864589366) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 9076626824669780443150) (lf 68727060930637) (lf 68727060930637)) (lf 3408183))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 131953275027628) (lf 131948912050192) (lf 131953275027628) (lf 131953275027628)) (node (lf 102762974708232082422267924) (lf 1144052852273938508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986913395) (lf 8560226089090658467876) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 94564442988588) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 900814488574951468) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 138005219508342) (lf 8389369941) (lf 8389369941)) (node (lf 1693418338862825560) (lf 127555160834136) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 303139) (lf 116561319460928) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 9298113871936450363438) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 140746615881736) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 1107994367903858758) (lf 3178761) (lf 3178761))) (node (node (lf 3020251147) (lf 1080981571400237142) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162635) (lf 1144014369366573110) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994218402152620) (lf 936838887815544852) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 963886874261880848) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 1144046255204073568) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 7305739406784581795878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 954858784151683107) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 8855401020266358947884) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 1130538759554515012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 9002893914660080746552) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11611185285) (lf 139648916504640) (lf 11611185285) (lf 11611185285)) (node (lf 14430036103) (lf 7896026217641687826484) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 9076861010750892507148) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 1153056758496673872) (lf 3293461) (lf 3293461))) (node (node (lf 11068316684945203691532) (lf 1144052852273938499) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966988943) (lf 1080973869248479296) (lf 14966988943) (lf 14966988943)) (node (lf 140203907735787) (lf 108857557303316) (lf 140203907735787) (lf 140203907735787)) (lf 3457357))) (node (node (node (lf 9597689991) (lf 4496818192) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508503) (lf 6715398563727063498796) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 138001997414420) (lf 6510288983) (lf 6510288983)) (node (lf 7986896951) (lf 8560226090190170095654) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243022085866012676) (lf 98961147322420) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 516151) (lf 8855247898978539700270) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 140754334613612) (lf 1876131) (lf 1876131)) (node (lf 141304358953183) (lf 9003056044246666379320) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15503515783) (lf 116561319460940) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 98962489573428) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 9076545759876487626766) (lf 7449976939) (lf 7449976939)) (lf 3309863)) (node (node (lf 1062946280693858444) (lf 95661806960656) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 1135024762163740736) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 1098975076168925206) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539291)))) (node (node (node (node (lf 286727) (lf 3211631) (lf 286727) (lf 286727)) (node (lf 105015105872015) (lf 100060658843664) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1080980466318344268) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 936845490522816548) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1122437) (lf 138546787147792) (lf 1122437) (lf 1122437)) (node (lf 135801968320663) (lf 819749696624312364) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1130537658029604902) (lf 1827027) (lf 1827027)) (node (lf 1144050110474928310) (lf 140750643134532) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1515671) (lf 1080963977066709046) (lf 1515671) (lf 1515671)) (node (lf 1614019) (lf 7822320302841473335342) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8560172030501967134728) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 1062957271447437380) (lf 3260675) (lf 3260675))) (node (node (lf 12416589961) (lf 116554675683395) (lf 12416589961) (lf 12416589961)) (node (lf 8560226109437932765320) (lf 100062001102902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 59930162339885) (lf 891790797451083790) (lf 59930162339885) (lf 59930162339885)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 954873077803057168) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120960574963908) (lf 1135023662652194900) (lf 120960574963908) (lf 120960574963908)) (node (lf 16443662547) (lf 9076734923155465437220) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652990688889487364) (lf 1144008874291871788) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 516157) (lf 954857684640301100) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 138001058037816) (lf 2072797) (lf 2072797)) (node (lf 1693417238545760312) (lf 135251742343256) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1351843) (lf 117660831105088) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 9298122879135705120814) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 1153051256106614792) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 9076861042636729712710) (lf 3326217) (lf 3326217))) (node (node (lf 90068884478223274941366282) (lf 131952334995552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 8855401025763917086774) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 101166881374228) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 131952334995523) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025331) (lf 1144030862041055248) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609976533143) (lf 138000521560072) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 1153022670817132582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361882121) (lf 95663954616366) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362575925) (lf 1135001672419639340) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 1130533262130511942) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224719069) (lf 8560181064089500958776) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413499013) (lf 109964249628744) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 9371765743541136310324) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 792716007318929422) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 1108015258624950360) (lf 3440927) (lf 3440927))) (node (node (lf 11068532865973856010252) (lf 819749693805658128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040681615) (lf 117653516156992) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 17180590100) (lf 16175194343) (lf 16175194343)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 5100822544) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 7895990184446622285868) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 138005219033108) (lf 5973385289) (lf 5973385289)) (node (lf 7986798679) (lf 9076861025044543668262) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243039680132456452) (lf 98962489499700) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1040447) (lf 819750794793762862) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 140754334695542) (lf 1892515) (lf 1892515)) (node (lf 140204310388959) (lf 9003083065844430651448) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8486322024707295297670) (lf 117660831105100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 954862083492184116) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 936845489046421518) (lf 16040960235) (lf 16040960235)) (lf 3391789)) (node (node (lf 61026049810447) (lf 963865983540641808) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418129) (lf 139646433230912) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 828744800714293270) (lf 62129856913489) (lf 62129856913489)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 8781442908838841073806) (lf 1080963973643681808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076821) (lf 1080981565829988428) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303419314353) (lf 7674674287159932289060) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5033287691) (lf 139651063988240) (lf 5033287691) (lf 5033287691)) (node (lf 9076626847213796245654) (lf 900814488306450476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 138001058758712) (lf 2056403) (lf 2056403)) (node (lf 7986913337) (lf 1098987172541661254) (lf 7986913337) (lf 7986913337))) (node (node (lf 1810573) (lf 109955995140131) (lf 1810573) (lf 1810573)) (node (lf 1613893) (lf 954858784151928878) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 1153049061109858372) (lf 3326211) (lf 3326211))) (node (node (lf 828759099600830600) (lf 1135023665269669972) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 7896107283534492270646) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 1044913185855569934) (lf 132507057873069) (lf 132507057873069)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 1135017065582231568) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 9372081013107238862932) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 9076861023945032040484) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 516147) (lf 1135001672419475500) (lf 516147) (lf 516147)) (node (lf 794719) (lf 1130537659237564472) (lf 794719) (lf 794719)) (node (lf 1007723) (lf 140753059053672) (lf 1007723) (lf 1007723))) (node (node (lf 1351717) (lf 13087014976) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1144009971320225838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 9002839847275296391180) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 1098992666073038928) (lf 3375377) (lf 3375377))) (node (node (lf 11745452171) (lf 138549404860512) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1135007169977778230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856897071) (lf 134152230699028) (lf 62129856897071) (lf 62129856897071)) (lf 3260743))) (node (node (node (lf 1543577607) (lf 98959536447504) (lf 1543577607) (lf 1543577607)) (node (lf 1098979476296319140) (lf 1144031961552699408) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553951382) (lf 137997836812296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041812513980628) (lf 1153029267886997542) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1225023080250834952) (lf 1135002771931029550) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8389107765) (lf 9372080991117006307372) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 114357464399952) (lf 876647) (lf 876647)) (node (lf 1153060609606910172) (lf 8560226100085774745656) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10846928735012479320070) (lf 109957605818435) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 963869282075672628) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 792723703900438542) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178789) (lf 9076861061328427384936) (lf 3178789) (lf 3178789))) (node (node (lf 97318390243469) (lf 954857684640038928) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159878) (lf 139646433067072) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194287) (lf 792723704437309462) (lf 16175194287) (lf 16175194287)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 117653515821072) (lf 13355901063) (lf 13355901063)) (node (lf 93696104703966975552176150) (lf 9371729710346070769708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 1130504671606538262) (lf 761939) (lf 761939)) (node (lf 69826975031351) (lf 936849889374634040) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691175943) (lf 1144013272338382900) (lf 3691175943) (lf 3691175943)) (node (lf 139650796011694) (lf 8855256906177794457646) (lf 139650796011694) (lf 139650796011694)) (node (lf 1990851) (lf 7674584199774221926408) (lf 1990851) (lf 1990851)) (node (lf 9445881521099733975230) (lf 1153056756886061112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637733541) (lf 131952334995532) (lf 15637733541) (lf 15637733541)) (node (lf 99135164195684672269221896) (lf 8855401024664405458996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 1098975075632054286) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359023)) (node (node (lf 11142328850567594852366) (lf 1144009971319816208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192721) (lf 954873077803089992) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792527921232) (lf 891795195497594902) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 11879702701) (lf 5100797968) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 138546787385420) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014896) (lf 882795692824231972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13624254603) (lf 94568939257900) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558581) (lf 94564442964012) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 16845766744) (lf 6510321749) (lf 6510321749)) (node (lf 7852597337) (lf 1044949474571255888) (lf 7852597337) (lf 7852597337))) (node (node (lf 157236471513110) (lf 5100822592) (lf 157236471513110) (lf 157236471513110)) (node (lf 97926090784102505085681668) (lf 1135002771931103278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 9002947931467330224136) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 936857580050448454) (lf 3482023) (lf 3482023))) (node (node (lf 1044936280432230536) (lf 1144030866671910996) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1925323) (lf 963870381587398710) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 9076842997451894620174) (lf 139104396091565) (lf 139104396091565)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 6443073552) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 9298239994716249522262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 936845490657034278) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3154239499) (lf 107214061174830) (lf 3154239499) (lf 3154239499)) (node (lf 11585104751533025017898) (lf 8855392013067104190508) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827031) (lf 1130512371275055172) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 140753864360052) (lf 2056427) (lf 2056427))) (node (node (lf 10773348923200854310916) (lf 131954482479168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512007) (lf 819754092523339828) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 8707745985290935238668) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 9076843033735778336848) (lf 3522833) (lf 3522833))) (node (node (lf 1417261) (lf 139648916504672) (lf 1417261) (lf 1417261)) (node (lf 14966988999) (lf 9372080996614564446262) (lf 14966988999) (lf 14966988999)) (node (lf 13503521126143666995246) (lf 140749836845076) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3293515))) (node (node (node (lf 4764852231) (lf 100066497314832) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 1135039055815114768) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 137998238908430) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041811574325428) (lf 9002902911963730853926) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161436819) (lf 98966985769012) (lf 14161436819) (lf 14161436819)) (node (lf 4362592303) (lf 810743595539005486) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 17181925464) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902398014) (lf 1044936275599753272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745419399) (lf 1135017065582231619) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 1144013269854847028) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145189) (lf 7305658328797149446158) (lf 16175145189) (lf 16175145189)) (node (lf 3326245) (lf 9076870070726705397868) (lf 3326245) (lf 3326245))) (node (node (lf 792728653582860428) (lf 1135001672419213328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978771065127054) (lf 1135023662652096576) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 828759098526203926) (lf 17114718439) (lf 17114718439)) (lf 3211609))) (node (node (node (lf 40133315338247) (lf 6442737680) (lf 40133315338247) (lf 40133315338247)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 140754334023716) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 1071957878195994680) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282159251) (lf 900819991971561526) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 95662612414510) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 1044931879700856840) (lf 7315726437) (lf 7315726437)) (node (lf 141304291885296) (lf 9002902928456405270596) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 15637880999) (lf 138546787221571) (lf 15637880999) (lf 15637880999)) (node (lf 110514274869385) (lf 1135006070466150452) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 7305739393590442262542) (lf 68726792478765) (lf 68726792478765)) (lf 3375413)) (node (node (lf 105015240155303) (lf 98961147199504) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1144024264971223112) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 1044917583902081046) (lf 141303419363561) (lf 141303419363561)) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 96218744414351) (lf 1135006070465789968) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1144024264971386952) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347177) (lf 7674593222366639472676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1188989885118226436) (lf 131948912074768) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105015642742935) (lf 819749695282135084) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 137999850078246) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 936856486444400708) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118209782145171) (lf 100066497658934) (lf 118209782145171) (lf 118209782145171)) (node (lf 581699) (lf 1135002771931004974) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 7305793433487435923464) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 8781587035567761784900) (lf 3162371) (lf 3162371))) (node (node (lf 12416491657) (lf 963886874261880899) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 100060658925622) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1153022669206519822) (lf 68727060930605) (lf 68727060930605)) (lf 3424567))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 138546787123216) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 9298122900026426048596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896947) (lf 8707800041680603316260) (lf 7986896947) (lf 7986896947))) (node (node (lf 24740152582155) (lf 107213927219244) (lf 24740152582155) (lf 24740152582155)) (node (lf 12416639157) (lf 7822320301741961707564) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 17181311099) (lf 8389369933) (lf 8389369933)) (node (lf 1693418338862825528) (lf 129754184122456) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 319523) (lf 117653516058659) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 9371900848231422787630) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274567) (lf 9003056017858387312648) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 140750776631366) (lf 3211529) (lf 3211529))) (node (node (lf 7181017131) (lf 1135024764781297750) (lf 7181017131) (lf 7181017131)) (node (lf 59928551710789) (lf 954863183003811894) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399415980) (lf 90165859352596) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337380) (lf 116554675683344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1144052852273938528) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 7674674288259443916838) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95667109314694) (lf 954870335063883822) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056371) (lf 9298122878036193493036) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517712) (lf 140754334285892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 1153029269094957112) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15369347237) (lf 139646432993344) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 819754094670823476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1153055654421626892) (lf 16577781927) (lf 16577781927)) (node (lf 3277079) (lf 1062977062656868440) (lf 3277079) (lf 3277079))) (node (node (lf 11068532865973856059428) (lf 1144052856904466556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040730767) (lf 1135017065582231616) (lf 16040730767) (lf 16040730767)) (node (lf 16175194347) (lf 140750776483860) (lf 16175194347) (lf 16175194347)) (lf 3490125))) (node (node (node (lf 10134560903) (lf 13086752784) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 783720897457799212) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 16845045780) (lf 5973401673) (lf 5973401673)) (node (lf 8523800679) (lf 9076734924254977064998) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243039678052057092) (lf 954862087988478004) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523341879) (lf 9297969756748374245422) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1130538762373087342) (lf 1925351) (lf 1925351)) (node (lf 141304358953151) (lf 1153049060304551992) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 100617059360903) (lf 117653516156963) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 1080962874132234292) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 828759097989333006) (lf 7315742763) (lf 7315742763)) (lf 3326247)) (node (node (lf 1433647) (lf 900815587817930768) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 1144031961552699456) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 140749300744214) (lf 1974385) (lf 1974385)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3244399) (lf 548871) (lf 548871)) (node (lf 131403384938639) (lf 954863182198259728) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1135023662652096588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347121) (lf 96768029818916) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13490004101) (lf 139646432731152) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 8855256905078282829868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1130538757541249062) (lf 1827019) (lf 1827019)) (node (lf 9372058511608756486326) (lf 936857585956028486) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12416376969) (lf 1135007169977540662) (lf 12416376969) (lf 12416376969)) (node (lf 1630403) (lf 900815589428756526) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 1071964470836396100) (lf 3285391) (lf 3285391))) (node (node (lf 15637881009) (lf 116561319559252) (lf 15637881009) (lf 15637881009)) (node (lf 1044945627757707400) (lf 1080963973643763766) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 8560181040999756775438) (lf 68726792233005) (lf 68726792233005)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 963880277192015888) (lf 12282405043) (lf 12282405043)) (node (lf 134155184283858) (lf 1144030862041153620) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443662515) (lf 1153035864822644772) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988683) (lf 1144021519279570988) (lf 11610988683) (lf 11610988683)) (node (lf 499763) (lf 963864884029259820) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 1130531062167699512) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 17181311064) (lf 1024123) (lf 1024123))) (node (node (lf 1368227) (lf 6442975267) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1153055654153191432) (lf 7449927719) (lf 7449927719)) (node (lf 3391755) (lf 1044949469739286608) (lf 3391755) (lf 3391755))) (node (node (lf 11745468587) (lf 131948912312387) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 9298122883533751631926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574827) (lf 108863462883348) (lf 69826572574827) (lf 69826572574827)) (lf 3162439))) (node (node (node (lf 882795696314450053) (lf 94568939094032) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 134702322573477) (lf 117654187327504) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 1130504670667014152) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 7305793449980110340134) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224988445433233416) (lf 107214061436974) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362575917) (lf 1144008871808598060) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 1130534361642156102) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445872513900345131228) (lf 9076689898154307928120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229502117) (lf 954873083104755784) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 900818886352961588) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161895) (lf 6789077437138304417806) (lf 7584161895) (lf 7584161895)) (node (lf 3473695) (lf 140753326932056) (lf 3473695) (lf 3473695))) (node (node (lf 97318390292621) (lf 94562295316496) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966907023) (lf 6443073600) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 1108015258624950292) (lf 132507192058031) (lf 132507192058031)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 13086851088) (lf 11208351879) (lf 11208351879)) (node (lf 93694038668630720082395158) (lf 783720899605282860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 17181925396) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 1153055656166457382) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 107214464090164) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 7822239238048180518958) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 792711608869699592) (lf 1990891) (lf 1990891)) (node (lf 140204310388927) (lf 1153052358839484472) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879637157) (lf 10939531340) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 9298113875234985246772) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 96766553423886) (lf 15906726091) (lf 15906726091)) (lf 3457325)) (node (node (lf 61026049777679) (lf 95663954444304) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 1135039055815114816) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 9002839852772854530070) (lf 62129722695761) (lf 62129722695761)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651726) (lf 1135007169977434128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 1135024762163740748) (lf 64327403610181) (lf 64327403610181)) (node (lf 132506789224625) (lf 9002839860469435924516) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9814001136676590682123) (lf 783720904101576748) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 9076653869361651826838) (lf 94563100786732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 138001864065092) (lf 2056395) (lf 2056395)) (node (lf 7986815065) (lf 1107994371796418630) (lf 7986815065) (lf 7986815065))) (node (node (lf 1802380) (lf 109964249595968) (lf 1802380) (lf 1802380)) (node (lf 46734412161093) (lf 963865983540887598) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1153030365385375752) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 9076861041537218084932) (lf 3350935) (lf 3350935))) (node (node (lf 1044936280432230564) (lf 1135023662652096579) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7181279307) (lf 900819987475267638) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 1098956382189322254) (lf 139104127639725) (lf 139104127639725)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 16308953267) (lf 1144024264971190288) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 1080981565830070358) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 1153055656032239652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 95661806960675) (lf 1140973579) (lf 1140973579)) (node (lf 516139) (lf 1144008871808434220) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 1130538758749208632) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 1108015262517346412) (lf 2072827) (lf 2072827))) (node (node (lf 29140078338053) (lf 131948912050211) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504384708614) (lf 9298239972726016966702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1153022669072302092) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 1107999865461997648) (lf 3408145) (lf 3408145))) (node (node (lf 15772016811) (lf 138546787385411) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 1144014369366736950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 135251742343188) (lf 69826572574767) (lf 69826572574767)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 98966985670672) (lf 2617319431) (lf 2617319431)) (node (lf 134152768102578) (lf 131948912312336) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108003719927611542) (lf 1130531058946473992) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135041812513980596) (lf 7674737338654227218470) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1543675923) (lf 1144009973803499566) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 6715425586424339398702) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 138004279394392) (lf 843843) (lf 843843)) (node (lf 1139548161054703836) (lf 9002947957855609290808) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10847144907794593103878) (lf 1080973869248479299) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 98962489475124) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 1153011674090078222) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 1153051262549065832) (lf 3195173) (lf 3195173))) (node (node (lf 130304007577765) (lf 963864884028997648) (lf 130304007577765) (lf 130304007577765)) (node (lf 999913480043151502) (lf 963886874261880896) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718443) (lf 7674584207470803320854) (lf 17114718443) (lf 17114718443)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 117658683621392) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407757334) (lf 6715425585324827770924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 1130512368188047382) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 101166881636408) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5838659591) (lf 1144021519816441908) (lf 5838659591) (lf 5838659591)) (node (lf 1441187619047702584) (lf 9297978763947629002798) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 7305658325498614562824) (lf 1990819) (lf 1990819)) (node (lf 9445881521099197104318) (lf 7674737355146901635140) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416589991) (lf 131948912148547) (lf 12416589991) (lf 12416589991)) (node (lf 99135754527527676485861384) (lf 9298122882434240004148) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 1107982274886811662) (lf 1941613) (lf 1941613)) (lf 3457327)) (node (node (lf 11142328850567594819598) (lf 819754091852234768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473473078755400) (lf 963880277192048712) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 8560181045397803286550) (lf 141303419363565) (lf 141303419363565)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 132503030849709) (lf 116553870213136) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 139646433230924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8892402629997261095088) (lf 7674737337554715590692) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476787339) (lf 900814494413422636) (lf 11476787339) (lf 11476787339)) (node (lf 3825655861) (lf 1080958476085624876) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 138004279984232) (lf 6510321741) (lf 6510321741)) (node (lf 7852597305) (lf 1098992670099800144) (lf 7852597305) (lf 7852597305))) (node (node (lf 157236471513102) (lf 13086851136) (lf 157236471513102) (lf 157236471513102)) (node (lf 97926681079912863791333380) (lf 1144009971320061998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1153035862943596552) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))) (node (node (lf 1044936280432214152) (lf 117658683703382) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663115) (lf 100062001201206) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 1153049057485979662) (lf 139104127590573) (lf 139104127590573)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 131948912148496) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 9372026971011221946454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566549) (lf 96768164036646) (lf 8389566549) (lf 8389566549))) (node (node (lf 3154239495) (lf 95668450983982) (lf 3154239495) (lf 3154239495)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 936856482887630916) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 140753998577782) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927598900822020) (lf 138549404860480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 7379517383576880857140) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 891789697939456012) (lf 16577847527) (lf 16577847527)) (node (lf 3178773) (lf 1153049061915164752) (lf 3178773) (lf 3178773))) (node (node (lf 24741897609229) (lf 139646433230915) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730823) (lf 109956263641152) (lf 16040730823) (lf 16040730823)) (node (lf 13503584177088541573166) (lf 936856480001851412) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3375437))) (node (node (node (lf 2617434119) (lf 100060054863888) (lf 2617434119) (lf 2617434119)) (node (lf 31339772796951) (lf 1144046255204073488) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 1130511268139532302) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 9076689888258703278118) (lf 2023543) (lf 2023543))) (node (node (lf 115460667523219) (lf 98960543318068) (lf 115460667523219) (lf 115460667523219)) (node (lf 532543) (lf 7822230230848925761582) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1130537662458789992) (lf 1925349) (lf 1925349)) (node (lf 14093884496544365527102) (lf 1098979471933505592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15503581351) (lf 1144024269602144328) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 900818887963639860) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 7674593210272011567118) (lf 15638241481) (lf 15638241481)) (node (lf 3162407) (lf 9076897092324469669996) (lf 3162407) (lf 3162407))) (node (node (lf 1062946280693907620) (lf 1144008871808172048) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071978770662473870) (lf 1144030862041055296) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773452463) (lf 891809493309505558) (lf 140203773452463) (lf 140203773452463)) (lf 3277145))) (node (node (node (lf 1188959098322862084) (lf 10939531280) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 135802102669463) (lf 810742497369554988) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 1130504672680280102) (lf 1007711) (lf 1007711)) (node (lf 140204310323383) (lf 1098979475960266808) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429642899) (lf 100066497495094) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028280) (lf 954858784151830574) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 1098975075229401096) (lf 7047258181) (lf 7047258181)) (node (lf 17249059068) (lf 1153030369411907652) (lf 17249059068) (lf 17249059068))) (node (node (lf 15637733513) (lf 138551552344140) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035271) (lf 1144013269855109172) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930564993069) (lf 7674674275065304383502) (lf 59930564993069) (lf 59930564993069)) (lf 3391797)) (node (node (lf 97318524477583) (lf 954862082686615568) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 954873078608461896) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 1153049058022850582) (lf 132507192074417) (lf 132507192074417)) (lf 3178857))))) (node (node (node (node (node (lf 548869) (lf 3195245) (lf 548869) (lf 548869)) (node (lf 131403384971431) (lf 1144013269854748688) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 963886874261880908) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 828759099465728036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1122439) (lf 138546786885648) (lf 1122439) (lf 1122439)) (node (lf 135802505322663) (lf 7822239236948668891180) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 1130531060959739942) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 107763951403076) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870385950048390) (lf 100062001127478) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 1144009971319963694) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 7674728314962298044424) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 1153035866970128452) (lf 3195139) (lf 3195139))) (node (node (lf 15637880997) (lf 963886881576763476) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476249747652) (lf 954863182198341686) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129722466349) (lf 882783598196326414) (lf 62129722466349) (lf 62129722466349)) (lf 3522871))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 139646432968720) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 9371909876321398472788) (lf 134704470319301) (lf 134704470319301)) (node (lf 111830139851395719213236274) (lf 8781587017975575740452) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 42332338626571) (lf 1080971124496269356) (lf 42332338626571) (lf 42332338626571)) (node (lf 1515703) (lf 900814489917128748) (lf 1515703) (lf 1515703)) (node (lf 16980353237) (lf 1130511270958104632) (lf 16980353237) (lf 16980353237)) (node (lf 1693418338862694456) (lf 130853695766616) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 352291) (lf 117658683621440) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 963865984212058158) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 1153049057083326472) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 9076843028238220197958) (lf 3260681) (lf 3260681))) (node (node (lf 3154468875) (lf 1135024762163740739) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162629) (lf 9298113876334496874550) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598572) (lf 891803990382395412) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 117660831105059) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 1080980466318344208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 9372081028500401651824) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 828753596807315494) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9346855575561) (lf 963877534318641198) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056363) (lf 9371909854331165917228) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 138001997561926) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 114852565098911132447113276) (lf 7674737348549831868472) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12148056197) (lf 139651063988288) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 8855256909476329340980) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 96766552866830) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1099005860212703320) (lf 3359007) (lf 3359007))) (node (node (lf 11068532857727317475340) (lf 783720896249823248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040681671) (lf 1144024264971190336) (lf 16040681671) (lf 16040681671)) (node (lf 132507192090799) (lf 1044949469739221012) (lf 132507192090799) (lf 132507192090799)) (lf 3539277))) (node (node (node (lf 11208302727) (lf 109962102112272) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258007) (lf 783720898263105580) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 138004279394324) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800663) (lf 1044926379995103270) (lf 8523800663) (lf 8523800663))) (node (node (lf 1243039680132456466) (lf 963869282075697204) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 516143) (lf 9371756733043346669614) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 140754334629998) (lf 1990887) (lf 1990887)) (node (lf 141304358887647) (lf 9076861034940148318264) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005875364007) (lf 117658683621452) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 1135006070465986612) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 882802293517877262) (lf 7449960523) (lf 7449960523)) (lf 3326251)) (node (node (lf 25841409253391) (lf 95662612267024) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 131948912312384) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 7305739397988488773654) (lf 62129856946281) (lf 62129856946281)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 7010555477762724118670) (lf 963870381587218448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 1144030862041055308) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 1107982276363206692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1646729) (lf 139648916504592) (lf 1646729) (lf 1646729)) (node (lf 9076653869361651925158) (lf 9297978762848117375020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 140754334040102) (lf 2056415) (lf 2056415)) (node (lf 7986913385) (lf 108863463030854) (lf 7986913385) (lf 7986913385))) (node (node (lf 1515657) (lf 1144014369366499382) (lf 1515657) (lf 1515657)) (node (lf 1663171) (lf 8855337970971087274030) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 7674737322161552801800) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 1107993268392230980) (lf 3293443) (lf 3293443))) (node (node (lf 15637815433) (lf 1080980466318344259) (lf 15637815433) (lf 15637815433)) (node (lf 1044949476249747592) (lf 1135007169977516086) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 110016824881924623630630956) (lf 936826793724870670) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 109957605818384) (lf 12148170899) (lf 12148170899)) (node (lf 134155184283844) (lf 9298239993616737894484) (lf 134155184283844) (lf 134155184283844)) (node (lf 16577880275) (lf 1044925280483475492) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988677) (lf 810743593928343587) (lf 11610988677) (lf 11610988677)) (node (lf 499755) (lf 94564443062316) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1130533261190987832) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 1099005864239333480) (lf 1040507) (lf 1040507))) (node (node (lf 1400995) (lf 10939531328) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 1080959575597514798) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 828759097855115276) (lf 7986798663) (lf 7986798663)) (node (lf 3195149) (lf 1062963868517204048) (lf 3195149) (lf 3195149))) (node (node (lf 11611234443) (lf 131954482479200) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 9371909859828724056118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856929839) (lf 114361021104148) (lf 62129856929839) (lf 62129856929839)) (lf 3211591))) (node (node (node (lf 1105927) (lf 95668450738192) (lf 1105927) (lf 1105927)) (node (lf 134702591025317) (lf 1080981565829988368) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 1130511267736879112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664330421) (lf 7674728331454972461094) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1225023080250851340) (lf 1080959579020197934) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8389140541) (lf 9298239971626505338924) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 1130538759688732742) (lf 843877) (lf 843877)) (node (lf 1153060609606975724) (lf 1153030368606601272) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8412526040113556504708) (lf 954873085252239432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 98961147297844) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161893) (lf 675618015336906766) (lf 7584161893) (lf 7584161893)) (node (lf 3490079) (lf 1108019656671527000) (lf 3490079) (lf 3490079))) (node (node (lf 130304007577771) (lf 900814488306286608) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040648847) (lf 131948912148544) (lf 16040648847) (lf 16040648847)) (node (lf 17114734831) (lf 140753326931988) (lf 17114734831) (lf 17114734831)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 116559171977232) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 8855220876281263800364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565960) (lf 1130494776001740822) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975260759) (lf 882806693846089784) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691175955) (lf 1135006073083625524) (lf 3691175955) (lf 3691175955)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 6124994647185017716744) (lf 1925315) (lf 1925315)) (node (lf 9445881521099734106334) (lf 9076897063737167347768) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416508069) (lf 6443073603) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745161) (lf 9371900851529957670964) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1044931880103510030) (lf 15906726059) (lf 15906726059)) (lf 3506477)) (node (node (lf 11142112669538808283150) (lf 1080959575597105168) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 1144046255204073536) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662171728) (lf 882787996242837526) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715618958) (lf 1144014369366392848) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 1144031961552699468) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419117745) (lf 1153022670682914852) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 954857684640202796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967398977738) (lf 138001998282822) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 7986815033) (lf 140750777352262) (lf 7986815033) (lf 7986815033))) (node (node (lf 157234323701774) (lf 5100797987) (lf 157234323701774) (lf 157234323701774)) (node (lf 55531042086981) (lf 95663954690094) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 936823495189987336) (lf 15906676933) (lf 15906676933)) (node (lf 3416479) (lf 1153051260133146692) (lf 3416479) (lf 3416479))) (node (node (lf 1044931881714614408) (lf 1135023667417153620) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5167996939) (lf 9371846809433940754486) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091621) (lf 1107963581578280974) (lf 139104396091621) (lf 139104396091621)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 16308920467) (lf 116553870311440) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1135024762163822678) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 828759099599945766) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 95668450885678) (lf 1140973575) (lf 1140973575)) (node (lf 1007679) (lf 7896161321232462676012) (lf 1007679) (lf 1007679)) (node (lf 778327) (lf 140754334187576) (lf 778327) (lf 778327)) (node (lf 2089211) (lf 140753327489132) (lf 2089211) (lf 2089211))) (node (node (lf 55528894341157) (lf 131952334995520) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430052551) (lf 9372026949020989390894) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 7305793435686459179020) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 140751447720016) (lf 3457297) (lf 3457297))) (node (node (lf 15771984011) (lf 138551552344160) (lf 15771984011) (lf 15771984011)) (node (lf 14027415751) (lf 9298239977124063477814) (lf 14027415751) (lf 14027415751)) (node (lf 69826438324271) (lf 17181310996) (lf 69826438324271) (lf 69826438324271)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 98960543219728) (lf 4764803079) (lf 4764803079)) (node (lf 134152566751396) (lf 138546787385360) (lf 134152566751396) (lf 134152566751396)) (node (lf 1108007568553853078) (lf 1130538755527983112) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135041812513849524) (lf 891803991590617126) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3422740499) (lf 1144021519413788718) (lf 3422740499) (lf 3422740499)) (node (lf 1564735) (lf 810743594733699118) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 138005084799064) (lf 876611) (lf 876611)) (node (lf 2089087) (lf 9076734934150581715000) (lf 2089087) (lf 2089087))) (node (node (lf 10847144912192639614982) (lf 1080973874818842696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 1080962874132135988) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145191) (lf 792724803412082702) (lf 16175145191) (lf 16175145191)) (node (lf 3260709) (lf 1153055660595642472) (lf 3260709) (lf 3260709))) (node (node (lf 130304007577741) (lf 94564442800144) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074081079438) (lf 116554675683392) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140203773485231) (lf 7305658333195195957270) (lf 140203773485231) (lf 140203773485231)) (lf 3539287))) (node (node (node (lf 7305658333200028598407) (lf 117653516083216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957927) (lf 810742495222071340) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 137998776336406) (lf 1007709) (lf 1007709)) (node (lf 140204310421687) (lf 1044936280431722552) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5838921751) (lf 100066497396790) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702584) (lf 9371765740242601426990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 828759097586679816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9408965512754617893054) (lf 891820484265033796) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11879637129) (lf 131954482479180) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614661) (lf 9371909858729212428340) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722712141) (lf 140749300678670) (lf 62129722712141) (lf 62129722712141)) (lf 3506479)) (node (node (lf 97318524510375) (lf 98960341893136) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948553) (lf 109957605851208) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 936831191771381782) (lf 132507192107217) (lf 132507192107217)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 16174686383) (lf 117653516058640) (lf 16174686383) (lf 16174686383)) (node (lf 102762089264516544363790356) (lf 1135039055815114828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 891802892078989348) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13624270987) (lf 107213927055404) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 1135001672419377196) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 138004548419692) (lf 8389402717) (lf 8389402717)) (node (lf 7852466233) (lf 1107999869354557520) (lf 7852466233) (lf 7852466233))) (node (node (lf 1288081174635397134) (lf 116559171977280) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 97926681115941660810297348) (lf 954858784957300782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1044909887320686600) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 117654187327555) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 1080963973643862070) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399416036) (lf 9076861011850404134926) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 138546787221520) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 9372081014206750490710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 1098975077242667046) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961448974183116652550) (lf 95662612439086) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564843) (lf 9371900847131911159852) (lf 1564843) (lf 1564843)) (node (lf 2089183) (lf 138001863344196) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 7305793459875714990136) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274414894044026257412) (lf 138546787147840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 819754093328646196) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1044912086343942156) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 9076861048134287851600) (lf 3195157) (lf 3195157))) (node (node (lf 59926403964965) (lf 139651063988320) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027382927) (lf 954873077803057216) (lf 14027382927) (lf 14027382927)) (node (lf 13503584177088541540398) (lf 107758045659156) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3391821))) (node (node (node (lf 4764917767) (lf 4295254032) (lf 4764917767) (lf 4764917767)) (node (lf 31339772698647) (lf 1144052852273938448) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 137999849668628) (lf 5973401685) (lf 5973401685)) (node (lf 8523800691) (lf 1153030367398641702) (lf 8523800691) (lf 8523800691))) (node (node (lf 46732801122323) (lf 900818892459933748) (lf 46732801122323) (lf 46732801122323)) (node (lf 8523358271) (lf 7896017207143898185774) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1130538761970434152) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 1107986671322464312) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282290311) (lf 116559171977292) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 954862082686812212) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 747675609374965774) (lf 16175145161) (lf 16175145161)) (node (lf 3227943) (lf 1153056760375722092) (lf 3227943) (lf 3227943))) (node (node (lf 1062946280693907596) (lf 810743593928343568) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 117654187327552) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 936845489583292438) (lf 16040911023) (lf 16040911023)) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 6442999824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617327796375) (lf 9297969755648862617644) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 1130511269750145062) (lf 680011) (lf 680011)) (node (lf 140204310192311) (lf 1107986675215024184) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282159239) (lf 100060658950198) (lf 12282159239) (lf 12282159239)) (node (lf 175926223011896) (lf 963865983540789294) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258149) (lf 140749300629512) (lf 7047258149) (lf 7047258149)) (node (lf 141304291885296) (lf 936856480538820676) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12416589989) (lf 139648916504652) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614601) (lf 9372026952319524274228) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722662989) (lf 828740402667782158) (lf 62129722662989) (lf 62129722662989)) (lf 3424565)) (node (node (lf 131403519221927) (lf 963869282075574288) (lf 131403519221927) (lf 131403519221927)) (node (lf 7718215763) (lf 9371900862525073948744) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363537) (lf 9076861016248450646038) (lf 141303419363537) (lf 141303419363537)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 131403384971407) (lf 100059853537296) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 116554675683404) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856689) (lf 891809494249029668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13490004103) (lf 138549404860432) (lf 13490004103) (lf 13490004103)) (node (lf 135802505322647) (lf 7896026213243641315372) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 1044942877501489220) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237129) (lf 107214598307894) (lf 1237129) (lf 1237129)) (node (lf 680003) (lf 900815588086579246) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 882780299661443080) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 1044942872669519940) (lf 3219847) (lf 3219847))) (node (node (lf 15637717129) (lf 116559172075604) (lf 15637717129) (lf 15637717129)) (node (lf 936859236700815496) (lf 963870381587300406) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792429645) (lf 8560172033800502018062) (lf 68726792429645) (lf 68726792429645)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 7717969971) (lf 109956263641104) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206597) (lf 1080980466318442580) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 9002947946860493013028) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217707533) (lf 1135001675037114412) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515701) (lf 9371846803936382615596) (lf 1515701) (lf 1515701)) (node (lf 1810645) (lf 1130512370469748792) (lf 1810645) (lf 1810645)) (node (lf 1693418338057388088) (lf 134152230699096) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 417827) (lf 117653516083264) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 8855401021365870575662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 9076861008551869251592) (lf 7986864231) (lf 7986864231)) (node (lf 3293449) (lf 1153049061244076102) (lf 3293449) (lf 3293449))) (node (node (lf 7181033515) (lf 1144031966183538774) (lf 7181033515) (lf 7181033515)) (node (lf 44535388872717) (lf 963870382258569270) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399366828) (lf 936839987327189012) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 13087014947) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740197) (lf 1135023662652096528) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 1130494775062216712) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 9002839861568947552294) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44531361898505) (lf 95668451147822) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451705614506) (lf 1080958476085887020) (lf 137451705614506) (lf 137451705614506)) (node (lf 1585320401457348688) (lf 1130531063107223622) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719085) (lf 891813887195267128) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369412773) (lf 109956263641155) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 9297978767246163886132) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 6124994650483552600078) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 140753058463832) (lf 3408159) (lf 3408159))) (node (node (lf 11068532865973856059404) (lf 810742494416699408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13624729743) (lf 116553870311488) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735783) (lf 140751447654420) (lf 140203907735783) (lf 140203907735783)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 10939367440) (lf 13355786375) (lf 13355786375)) (node (lf 34638307581975) (lf 7822203208151649861676) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 138004682096660) (lf 6510288981) (lf 6510288981)) (node (lf 8523800631) (lf 1153049059096592422) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981059645083369476) (lf 98966986031156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523341871) (lf 819750793988456494) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 1130538762775740532) (lf 1892547) (lf 1892547)) (node (lf 141304358887615) (lf 1153051259327840312) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127005338427527) (lf 117653516156995) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 1144013269854945332) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261412394) (lf 891809492772634638) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375405)) (node (node (lf 61026049810471) (lf 954858784151683088) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 138546787385408) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 7674674279463350894614) (lf 62129856946257) (lf 62129856946257)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 100062001020944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610195) (lf 117654187327564) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419314385) (lf 140749300858916) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1006739467) (lf 139646432993296) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 9371765739143089799212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 101166881923128) (lf 1728715) (lf 1728715)) (node (lf 7986913369) (lf 1044943977013116998) (lf 7986913369) (lf 7986913369))) (node (node (lf 12349259912) (lf 1144021519950659638) (lf 12349259912) (lf 12349259912)) (node (lf 1728707) (lf 9298059828740921819182) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 891787498916200456) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 140750642413636) (lf 3318163) (lf 3318163))) (node (node (lf 15637880969) (lf 1080980471888609364) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249731208) (lf 1144014369366474806) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091627) (lf 8560226076996030562318) (lf 139104396091627) (lf 139104396091627)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 16308936883) (lf 1080973869248479248) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 9372026969911710318676) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 140748494929956) (lf 16577880243) (lf 16577880243))) (node (node (lf 94567463469188) (lf 810743601377476654) (lf 94567463469188) (lf 94567463469188)) (node (lf 1007677) (lf 1080958476085723180) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 1130534360702631992) (lf 8523620447) (lf 8523620447)) (node (lf 1007731) (lf 1108013063494090856) (lf 1007731) (lf 1007731))) (node (node (lf 1466531) (lf 6442999872) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 1135002771931267118) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 96766419206156) (lf 7986798631) (lf 7986798631)) (node (lf 3244303) (lf 1071971067906162768) (lf 3244303) (lf 3244303))) (node (node (lf 15772000427) (lf 138546787385379) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1080963973644025910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574823) (lf 11811880980) (lf 69826572574823) (lf 69826572574823)) (lf 3227975))) (node (node (node (lf 1006706695) (lf 107214061027344) (lf 1006706695) (lf 1006706695)) (node (lf 101167217918116) (lf 1135024762163740688) (lf 101167217918116) (lf 101167217918116)) (node (lf 999917328870719638) (lf 1130512367248523272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 134705544077493) (lf 882796792335859750) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1225023080250851336) (lf 1135002774548742190) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4094074925) (lf 9372026947921477763116) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 140754334302278) (lf 827427) (lf 827427)) (node (lf 1153060609606975708) (lf 936849883469054008) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368103) (lf 963880284506996808) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 954862082686713908) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 8559964868217642598414) (lf 7584161865) (lf 7584161865)) (node (lf 3522847) (lf 140753863868504) (lf 3522847) (lf 3522847))) (node (node (lf 95119232770189) (lf 94563100622864) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 138546787221568) (lf 16040845455) (lf 16040845455)) (node (lf 140203907735727) (lf 140753863868436) (lf 140203907735727) (lf 140203907735727)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 116561319460880) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 9297942734051098345516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 138000521674774) (lf 778333) (lf 778333)) (node (lf 69826975162455) (lf 891813893100847160) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5838659603) (lf 1135006070465912884) (lf 5838659603) (lf 5838659603)) (node (lf 17114325167) (lf 819750796135940142) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 7305586267904576503816) (lf 1925283) (lf 1925283)) (node (lf 9445881521099734106302) (lf 1153055657374416952) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11208532105) (lf 13087014988) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485877828) (lf 963869282746941492) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 1062946278613024782) (lf 16040943787) (lf 16040943787)) (lf 3522861)) (node (node (lf 11142328850567594852390) (lf 1135002771930857488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 1144052852273938496) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662138960) (lf 1153029266813255702) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 109955995140112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 131948912312396) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445818464107210014928) (lf 7674728330355460833316) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476770955) (lf 819749701120606252) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 963864884029161516) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 138002669371472) (lf 1810525) (lf 1810525)) (node (lf 7986683961) (lf 114361021169744) (lf 7986683961) (lf 7986683961))) (node (node (lf 157236471185422) (lf 10939367488) (lf 157236471185422) (lf 157236471185422)) (node (lf 46734412128261) (lf 1080959575597350958) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 1153055658179723332) (lf 3449251) (lf 3449251))) (node (node (lf 1044936279761125512) (lf 1144030862041055299) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12175328511995280900106) (lf 954863182198439990) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823917) (lf 140747018534926) (lf 132507057823917) (lf 132507057823917)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 117653516156944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 1144031961552781398) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679253) (lf 891809494383247398) (lf 7852679253) (lf 7852679253))) (node (node (lf 3154255887) (lf 95662008434734) (lf 3154255887) (lf 3154255887)) (node (lf 417835) (lf 954857685445673004) (lf 417835) (lf 417835)) (node (lf 1040479) (lf 891820486613844036) (lf 1040479) (lf 1040479)) (node (lf 2056435) (lf 140753461706862) (lf 2056435) (lf 2056435))) (node (node (lf 10773132750418740527108) (lf 131948912074816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503794375) (lf 9372080992216517935150) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 882782498684698636) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 9003056057440805912656) (lf 3490065) (lf 3490065))) (node (node (lf 8633859947400709554314) (lf 139646433230883) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730827) (lf 9372026953419035902006) (lf 16040730827) (lf 16040730827)) (node (lf 13503584177088541573222) (lf 1098979471933243412) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3457353))) (node (node (node (lf 1543626759) (lf 100059182293008) (lf 1543626759) (lf 1543626759)) (node (lf 134152768102564) (lf 139646433230864) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076798001593970114710) (lf 137998104690700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 8560181054193896308774) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 7379508373079091216430) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 138005219033176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529086) (lf 1153035866164822072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282355879) (lf 1135017068199903304) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 1135006070465888308) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 6789149494732342476814) (lf 15638257865) (lf 15638257865)) (node (lf 3309861) (lf 1153056760107286632) (lf 3309861) (lf 3309861))) (node (node (lf 130303739076749) (lf 1080958476085461008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159822) (lf 1080980466318344256) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943791) (lf 7674593214670058078230) (lf 16040943791) (lf 16040943791)) (lf 3178841))) (node (node (node (lf 1122313) (lf 117660831105040) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 810742496027377708) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 1130538756467507222) (lf 778323) (lf 778323)) (node (lf 135805995245751) (lf 1062950678941237304) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777044238822162438) (lf 100060054945846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 900815587818078254) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 96766150770696) (lf 1876069) (lf 1876069)) (node (lf 141304359002353) (lf 8560181070686570725444) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15637815463) (lf 138549404860492) (lf 15637815463) (lf 15637815463)) (node (lf 128106595147973) (lf 1080962874132398132) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 7231952417295469838350) (lf 68726792478797) (lf 68726792478797)) (lf 3326259)) (node (node (lf 97318524510351) (lf 900818886352863248) (lf 97318524510351) (lf 97318524510351)) (node (lf 16107839688) (lf 1080973869248512072) (lf 16107839688) (lf 16107839688)) (node (lf 132507192107185) (lf 8560226081394077073430) (lf 132507192107185) (lf 132507192107185)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 16174686381) (lf 6442975248) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632852) (lf 1144046255204073548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 936838888352776228) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 909820592747806859) (lf 94568939520044) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362543157) (lf 1144008871808335916) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 138005085290612) (lf 6241820749) (lf 6241820749)) (node (lf 7047159865) (lf 140751448440912) (lf 7047159865) (lf 7047159865))) (node (node (lf 1335331) (lf 116553870237760) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 8855392014166615818286) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1098953083654438920) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 1044943972181147718) (lf 3383707) (lf 3383707))) (node (node (lf 3154485291) (lf 117660831187030) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 1135007169977614390) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167084) (lf 1153055654555844622) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 139646433067024) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 1135039055815114848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 140749300875302) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745222795) (lf 107214061273134) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 963864884700430380) (lf 2056383) (lf 2056383)) (node (lf 53332690018385) (lf 1130531062973005892) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050675347516) (lf 882806687940509752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12148121765) (lf 138551552344128) (lf 12148121765) (lf 12148121765)) (node (lf 15503909063) (lf 7822239241346715402292) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 9003074034455920082956) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 1153055658985029712) (lf 3277077) (lf 3277077))) (node (node (lf 59926403915789) (lf 1144046257687216240) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845521) (lf 109957605818432) (lf 16040845521) (lf 16040845521)) (node (lf 13503584176538450182190) (lf 140750642249748) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3440973))) (node (node (node (lf 4765048839) (lf 10939269136) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 6641611587432091074604) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 138001057775636) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986896983) (lf 936839987864404006) (lf 7986896983) (lf 7986896983))) (node (node (lf 46732801122309) (lf 98966985867316) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228309039) (lf 810743596881182766) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1130538762238869612) (lf 1876163) (lf 1876163)) (node (lf 141304358953199) (lf 140749837107256) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15503646887) (lf 116553870311491) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 963869282075770932) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 8560036925811680657422) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260711) (lf 1153055660998295662) (lf 3260711) (lf 3260711))) (node (node (lf 1062944631225090188) (lf 819750793317302288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 1080981565829988416) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 96767090294806) (lf 17114718383) (lf 17114718383)) (lf 3391835))) (node (node (node (lf 1188989884648439812) (lf 13087014928) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968418983) (lf 9371756731943835041836) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844770111562) (lf 1130512369261789222) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 135805189939383) (lf 140749837828152) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429642887) (lf 963870381587324982) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 95663954591790) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 9002839845076273135624) (lf 7852630117) (lf 7852630117)) (node (lf 17249059056) (lf 8560226106682844512324) (lf 17249059056) (lf 17249059056))) (node (node (lf 11879620745) (lf 139646433067075) (lf 11879620745) (lf 11879620745)) (node (lf 128106595147913) (lf 9372080995515052818484) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662957) (lf 8560117990604973473806) (lf 62129722662957) (lf 62129722662957)) (lf 3359031)) (node (node (lf 105015240155279) (lf 98962489376784) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933395) (lf 1080973869248675912) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363505) (lf 1153055655092715542) (lf 141303419363505) (lf 141303419363505)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p33247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe047038e8104763eb41d480a71add012e0fd812b021204046ad400b8136080c061400780960c2c064807900a6013400580070002042418c837b1b4e390c72f86970d3e398c730844b0a820d0c1bb81811c9a380c20a8d7298b708cc163437b8212012c029804f009a0ef46ab8d5d0d2e1a7c6b08d5f08960c2c1bd853706851cfe115828c8633012c0648053009e35541de8e3884ef0b3417c404b8e7e0a2413b8319009603240bb87a58f4a3b3c76886931da91e963d28f2b0d2e3ce23d2c69f0d2a3cca39fc31900960324027804d1f8a07ec0bb81731af6363c34f8d8c8633012c064873f0096032418c8e83009e35a42a2812b061601dc0268fc5040608240848e711d2e351c0848c970616316a39fc277051239c474e86971d2d0c6602580c900f204246d6404b8a8a013c0268319077a012c39f8fc504ee05dc3d24d6d837208823d2c30b009a04041a183751aee361c34f8d848e7f0c64026821d0096028402780770e7e0fda025c319077a1514095830b009a1e941a183b507ea35b47e2816b0622028403b804d01f2012c015809f035a08826b6c545009a0c2c3d2834306f60ef4004828904ee013c6b68d991b2a1a7c6c047a58632028402687a502023f123d2c3350f4935b66b68d910d2a35f26b6c6970d2635fa37ac6b50de90c6602785450616013418c8343021235b218cc33502120c626bccec50d3e3c62194c3090651352e02a804f021235e46c48055009e38026a3c3770686112c34b8e9c990320a439e4c5b8336012405f8fbd00551d66413880687730ed41dc844309291cfe1da81fb06160dd462d873f01ae07e2222c3bd1a8d0f060298055009a04243ac8c811a96030c011802507360f040828d5b18fe3954720869f1cae184c34b8e5b1cba11143808d8b895212526adc04d02d2150c29c8d4d9a9a3c7c76486971e49353e41487529a9b353476386931d95353634f86951e41352e0298055009e01346ac8d891af204ac0b485390d3e362a640c053009e01341858fc5077a35746ab869f1abe0dec6d2475980a60154027804d0eb238dc7378e8d025605a429c869f1d1d1d667e283bd1aa91c4e31386868e17353c6a5869f1a9907fe389875880130024064805300aa042438581ff19023ebc7294c818192014c027804d061632047218e5f0d3e398429b834308961a5c7314c8183f635ec6c681770d3e363a0ffc3110192014c0278077009a0e1c1c7833502ee356c64081ff03ee04147dec0d7058d1c2e08480090142014c02a870b0f4a3ebc72a8e410d3e395c30983f69f5f015402781fb1af23624700c69f02ee362a3d2c1090622014c0278077009a0c2c1da83bd0f4a355c6ae869f1abe369629b834308961a5c6b047a5861604ac0fa8545068605ac07d804b013e00aa385c1090e16002239fc12b03ea027c0b5804b00551c2e18880790142014c02a80770016001c0008faf071605dc6d28e55082a038c39f870b0f4a0c742848e009f5f014c027804d077a0cd41bd810501ae044c24381f91aae357434f8d5e83f307e40fa82c6801303240288055009e3f4c0648079021200246d6c0530016001c0008e391b5a39c474b84150d3e3a640b88d731c110026084807900a6015400580070002002418c8e371cde36ac74684150d3e3a3c0b88e071ae7142411d8fbd06390c66029804f009a0c2c1de8d551ac635ac2a2834308961a5c6b94009821201e402a804f1ada002418c4d6d877a0dec6b18d6b0d3e35b23edc80d0fb5002605380088e8b3ebc3a243198016001c0008dab06323a32700c37b030238027e6cfcd0e893f5e2d482129adf014402780771ade002238fc7450e3e3f563f284c69adf0fd41bd83bd077635246b78213021206cc0d5819b0a2e1682004c31100a6015403b8009000e000471b8dab07163a3420a80e302e21cfc703870b0a121d5409c4fd39bba3eee6ed83bd1a910c6620a80e31f760c627e8c12b02d13f3e0d5821904253f3641d87e49f9706ac1094fc99f62131a7e3c6b5097a177c3794fc5825615140b44fc38dee2f9a7e0c4fb0a0217c2216c4a708593efe25481129f7b039c7ddc7a51f73203439f4fb78c4e19427d5cfab08d93ed635986d09f6720a43d047cf90761f3a3b4c82f0ed13ec67b787e69f5f20ec41547d38fde1f4a3e8c7170fa13eb600580090002142418d813b0f4f1e9c3f187569f571e8441487d88ddf1ad43774fa98c7a0b443604fa78ad2167a409c8130bd920e63be882310611de641c883b0ef13e960d5820e9f47136434148178a761a0a409c8391076204a38cc719102d3e867b1882a9f3f0a547cec2c1042d3e6e096812f058d3e660d581dc9f2f02c410b4f9585ae3df27c9c7190e6a03327c8cf7f05e91cde3cc80cd0e371c6c39b4f8f827e07627c6c7930ef720bc3bd4f8b861a0c3c24a4f8988ba0fec20f4f8787f610f240ac8150be13e161158f8383560b1a7c0c6ab053e18f417a86bf1eff3dbc3c94f7d844a09ba7bdc7511ef3209c3ad4f7785f60aa27bac8430f370bd438ec71d0f351dce40c87728ee320ec3b84f73880210aa7b8c5ed0d86205640a8f6f905e20b27b6c2db05f23dae08d8f698f223d9e41d87449ecb21043a6c7ef0e993d8e41d883885fb0be417dc83910761e42154c2fd05520bea265c4b105b60462264c4cb08de13227b0c39907a1) (ReplayFast.packedGroup 6 0x5e60bc80628e5f1cbc40340639c363fa40328e030a6238440318dd304ba0c0c02687b08f5f10cc3d74fe999e2386c026810f00de3fa470147af860614c43d7901b84ba1caa016ce21005a40666789017831a3822296c05f0a593fd6240844c8f63387c21983310f6220343a18ff4a02b14d438947af9fba0cc2397c0bd0e5e1eba809c48f09161132801c7a11052017c801402d805a3882267c4cf099a404612e8154a01b0c2402383268a5b14b47ee8081824602027fdc0d301ed09d613a82c69e730c0c1348f390e563f767ee87b29fe3014403f402d9fa6380c8068e1b1fe20c2c01680351c2e143c1bb83269fe33fec70f80531fe201fa800c50f2001403e2208494a01b3f4c70180531fd33fa40298504a01712e424a45058a0a01fa804c0531fc336b46bdcfe10f55201e2948daa83ef35ec40341cd83ee073404d81b6a00f015429642858c560b1a13fc27f050a0b1a802c8290fe6135a801c7ad1b59376e3088e2a8107048c02980818a5e376a000c0810002020a800c3770abd3ffe180803506393ff631386c70ca13fee7088ff9831638227f8c72310521e8439387e30ec2014c34b869d1c5638a471386270a1a3fdc12c825d1fe2112c6e94ff7824614dc0aa852b1c4a17e436f855f066a1a027fac0f701a636827f9c1b3058d3fc629b830b06861a1c1bb86271c2e3fbc7134d819b021e827f7c03508253fb629385b88e57048c298815481271cac0494d91824609746c880809fd71ecc7ee81529fd31ca43c787b51b5914b6181852d08620cc27f3c519064d3f961b68e1e9fc73f1c03f4fe1904e1c8403f4fdf83960b1a7eec7e30ec13f6e0ea80ae9fb336ac6b487fa8a0b00c46d0441386021414209831c9fa705dc7044fc78e521e3c3da8daa865b0c0c19644558d06175427a445388a6122422a4fbd880211427ddc6270a3213d27d7c41506393eb602880f7000601fa7b8c03500fd3d361348ed49e7314b421b83309e6701fc792c7e30e4d0a4e2a0806706850a4614882bb05253c8601f8df29abf04846af4edd8ca208bc2d34ed582463b2a3aec75d0e5f207c3974ed18246054c6c7807e9d97149402d81549d93048c069825d02aa03dc762c75f1d5f20343a14ea9828a095a74ec6ad095e0ba436c8e939eca0462748c4b9066a1132731c4a70855398625e85cd0dd9397e1778fc694fb0b3416482cb14f91966243848105da1bc232ac2db0962355a2d3c65909ba19522d1c5a709b6168a72dc6ab0946029c6a3858b038e3966419876b90321daa72bc63d0c7e2f6204ec3d907a20274061476f8f3a1dba729c51d0299392e31386529c87189c28c86529c730bac1454df79bee390c71c8f2a9c8737dc7684e418a2a169a71cc69d1e6d38de39c83ad0f3a1f12703cf2f1e5617947964e018f1e1ffa6fbcdf71e621a6c7674df78d3e1a647694df5812a030a6f9c095015d1a2635a86b30df51a1634284e50d11379e09581698a8605a26f2ce9b1d321a6474b478d90860ae43ce878c8f07208c3c144038a761b7c341437b880618ca18cc31906f5377636f85e09aff01546bf4ddb84be05526ebc01f09e936b62988dab86060cba100c2010dce17826d3cda70d361a6476e4da79dda1a7c7a64da58606017c1984d9984560b1a6cac12b0a7e13d26c8c1551b1f3de43904d8d80c235726c4cd89140618ec4fd4d898c7a18fc5234d8780fa1d4e3a98d8190521c8a6bfc303065e01f46bec7ab1af7209c39047cb90461f2a6bcc5df01860f4a6bbc4f50d6e18b424a413d824200dc27e813c9ae7003c3a888270e0520b616c82f48e2b20b438a87e70989208635287178e2e20826b7c49d0d790c6e180831a9ad3209c3d54139824204e235fc6ab0d7d1af635586bc9acf1aac16886be9ac31adc31484949abf08ec27e8039027535760d5809b0185356e32686ce9ab30f9c0664d5788e613126a6c6b5097619f4378427785b209da6a5c6490c8613d26a3c2d30b161b0a64bc4c708e70be41d9c7ed0fde1e621d6c3ad08e60eca3e8c4a30b023dc23a0c43d0e1f1f443a4470b87321ae425e85d30de60af42b846d18d661b3c36886270a2613d2383c7230e0b003c3838704888b02640574425898e1b6c1e0cf630fc90dee7508e750d2e3aba18cc3191ce61a5475443198d3e1a4c73e428785de1bd2104c50f0645002627e8138800f001c028800900aa014c6ea8ddb02ee37cc0b98de50d3e37c203cc2ed0ddd002600380c900a2014c0048ddd1bae05dc6fb81731bce1a7c6fa404b8e1e1d02004c00700a2014c0278445000e0144027800902ee05cc1de870a8013001c0288055009e3eea003c0c900a6015400380091d16394c0bb8f1b021235e2004c00700a60154027804b1ab238dc0268009063201e4061809b1caa082434b82871cb50c6617581f71caa082603c8c7f0d2e396c14082c684071094213849480f304247204009800e014c02a804b1c6e042472083c11caa1a5c34f869d1cb6395c72c85350c2614342af80090702392a025c00700aa013c0258d4b1acd012e0038055009a012c03c81fb0186008c0848105051205dc6a640798096001c02a81091cde3a3434f86970d3a3a3c7498e910a720a24389404b800e0154025812b000e01e402a804d021204046d58e6f1d1a1a7c34e8e8f1d2a3a4429c860f0a1a05a42af81710412)) (q (ReplayFast.packedGroup 6 0xa3a7cfcf951a4e014c0bb8e6881cf3e7c073483b9eb205dc734852b1f2a349c02981811c6200cc800883b02a607ac6ce83bd1e523f147f0483b9f2a349c01987611e4a01fc1a28f4906c63c4c023883a9f8b3e546938fc5069a011c78950019f2a349c79e8ffd1eb205dc734852b1f2a349c02981811c6200cc0c58ee51e7a3fec6ce8095200201fc3908f791fea37f403480c29adb35b409b50019f2a349c0f187f49ffb0da47a44ffb8a56014c0638ff983d601f46c781529fef3e5469383571e913f167ca8d27068a0d347e2403b807608ec09d4ff580b609740aa4feb84560bac1474fe9890211427f3c0fb01b53ea601d8fa88f53100480541ff807a14247f2823b0f5207fc09d4fe5882a0c727cacf951d653f1641d8f129a8f14cc6a34fbb827638c27d7c4b908993d762ff8f5c9f531054801831c9f2b06347ca8f509f3f3ee43aa4f9583123e167728f398d3e3d220fdc1fb01853b5604a81d1015d3b4629281529d97014c7e9420b841614fc7e84e2180ba3882762c4c50eca1f9a730c22b049d396e119837a9ca706cc27a4e2b84260b040d8802b01b638a6244848f07ad389e07c802a9c4b0bb41634e2380b63fda6d0cd691b59356e2e883d49a8f17e42af47b98a6a3fa23d1c7b90f4520ee2878326905f0bac7cf482985820a521d3c3a70635209e27d8550904736b440fcfdd0e551d8e3b18dac903b1454193475d8912123c1e940bd83d602f43ae81528ec71ed43b18152903303847dc800e900315141a147f98a6e0d0a22ac53b08a91fde1bc8da08feb014c76847d18d561f423f7c5291fd51ebe02f87ae8fdb0b4c72d44cf80b6133a3f1c3091f751f8602f8f388fbf017c80d42018bfe0802004c12100111f763558d468f8f1acc6ad46c58d561b1209bc121026d04ee090813a82a30a647ca412382460542198c3030661054e09181528daf1ab436b46dd8d5a1b7236cc6ad0db11e763558fa88d831aac360433386060cca361c6ab0d851b6e35686da8a0b0d8428247858f3a1e123a7c79d0e9d1ce63ce87388f871fbc3f6478f8fde1f0a114c78f045106a63c781a88e231e3c38847298f1e1ca21cbc7e3072d1c363f1870c8f671f8c3d947c190321f023dbc8190f6d1cd640c87348efb208c3be4765905e1d92384c82f0e11024e41780928f7b20bc3de45679076159a3bbc83b0eed1dfe41d877e8f73207c3e3472d90521cb2381c8270e05189640e86248acf20042b344d78ff2135a3c5c7f709ad1e263fa84d688ff1f8423f47778fba11fa3b2c7df08fd0e5e3dc839685731e2c15c47098f120ae2114c777045106a63b281a8801f1c2400747038e06003a386c70d001d1c46388800e900f0164403472b80be1caa149c30b0525387e1ab90069c3704a4729437b8d6e0dea70bc6b51cc136b602f8dac84130c24104400b80d6002a319c6b70c6506de09681b68ddb1ad437646f18d6a1bc2379c6b50de50536094814c864b0c2419245718d7215c2367c6b30d9d1b3635986cc8d971acc365434386160d0a11bc12f046d102e187840a8da71acc369432786120c9a191c3090645203625e880c8fe715043f941cd825a07326a6c2ed1a9938460398fc49c130b0415e828c9c0710042264dd3890a0f5a6d0c04306163f9a678c5d10c351ffe02d81231ff63b147654505807614123e4c51520191eae1758f848ec71e3c3b147a189063fd2016ce11021a00b239ec48f08ad09ee25c8450805b33c40168fe504f51c9e20d84038fce0a2641787c884f733c43938e0300a633c470f827b051210bc01686930d3238a47138e2b0896374c2018da08e4f38440b98e088807189c01680311fa6018c06987230e520964414878f08061e8439e87ff1c4a14842828e170e4e388c27c85e50aa11c9e28c8ffd0d8e1034721823901cd141618084fb1f5d0a2613d842f19e200b470d83030a4601543d5427b9c22387c678802d0d261a647148e271ff2380c29280530a0a374c13d87130a82386c1818da105123f4a282c02d0d2638a434c8e271ff2380c0298505005a3fe470185250e521c9c3c787e30f6a1d8476a82590e26150470d8e21860638827fcc54304f21c4a708ce1f1c221a7c016431d86020c720aac12302a93fde0918525202107362b681cc9fd7048c40381eb1fd50a26394878f05110cbe062807c85131ed4197416980de04ac14481689fb3148c6d5406380a23f4c0318ffa9fa700c403f4ec9817e00aa710c433066138062918fd89bb71ca47008550901b177c143480b9b0201fa223c447201d00b67108ff900592016390807a87970f2c24a47f3861601c422583428f63149c2b087878b72135c40488290fe5104e02d8ec8805b388480b878719e23884209802d1c3e0d8c70b875b1bb60642212c4af08491e1e7e98e2087b320a440243d587aa122c1ec4743903e202a209ce1b005a388470f8357203105e625e8f8a80cf20ec3c382b880c71d0c4068724805b388401680631ff201cc0338cf100e201347018e111ba6097470481790a5e14ac7148e250bf6387c3ad8e17006a01fc391872710521f8c3d087610826389c715850d0c4e3fda3adc537200105e612e812302aa1ec43ad4063805a018c0868e2102f200b27f4c6270d0105e6031810902f2380c0268dd319e2386c29883031c3e10cc3d5c3310f561ec641387210a09) (ReplayFast.packedGroup 6 0x3aca7f1c2dd0db1190616886410d813f1e3e9843c9f8b08ac7ddc13f049d3e862d986da9f3f08ac1294f959f421afa1cfc7770f960e7c20d4f859efe1b027aecf910d813d6e32d80eb05213d6625b883a9ea3089441cc2d110721b0208ec2e1096a03d4335811d04de3d263c187489e7b14641934f398cce1b6467686a29e533d8c36d4f138462101406d4ee58e3a209276acf6f0d813ace33286d89cd304fc6fe8e318d8e076a6fec13f04a1376e200844e9bab18fc3524dcb867e13d26d6c06b0055204e2d988129b57160435e4d9d810a066a3e8c3e90fa136462cc8fb4906b20d43e184c09027204c36d4d7f88c213226bec2e90db23d9408d4d6d9ac2195a41cc8390489356641e8f6f0f393506250863b0d81349e23c83ae99e73e843604cef8d4a33b638b883e99bf3e8441d46718ce21b6241dc2e30ff7199c36c47f5844a019a3e9c7d310811cb63c788348c0320cc3e083ae8a5303ac32d828e899b055c106432f814e02dc08d8d5904eb1cd43a5420b85d609d410b41238246082c02f805d19d9082e0918cf300b633ba091c05100a601546ea408f80a60d5c298807f1afa0cc2026cf951a4e14a4026808f079a3ca47ca8d2707863cf41a9812282ab366432b41239d66055404781771cd2048c0268f951a4e0f347f08f28824701340478f950246349a0aac08f009a3e546938155024701540914155811e01340918f951a4e14a47ca8d271ea20d642918fc702a90826035820a82ab3e5403f8d26800f001c03f4123879a3ca205ec4eb0cad02a60338767038d023e6e58f951a4e1fec772832f1cd200c46ce804f0246133405e8f3d018e01ec39187211a9e3de40a98eb303c602a411081b9011e04dc71840a99eba0132047cf951a4e372c0188d9d009e031c03d87230e5a06e40e88d41011e02a205ec123099a372c7ca8d270ff63b941978e690062367402781551d6602f403f87f50e46078c3968d4f044206e409b8cdf1c6107ee3c882f8826f08ec09b40bd9d66372c0aa8f951a4e1fec77280311b3a20ec7a880bd0e461c840c08d4f1ef238c4300823b03c635b2091cdcb1f2a349c0188d9d009e08247a8812303f601fa091c32f1cd208247a881231e7a3acc6e581551f2a349c3fd8ee50062367402787230e421cb46a78f791abe3b4471881e3044206e466fc1d11a82023c06280a88413048c79e8eb31b9605547ca8d270062367405e87230e42353c7bc8cdf03c6180205ecf951a4e013c026820900fe03146a08fc5017918061978e691f2a349c6ce804f009a054c29880bc82ab01343008eb28247372c7ca8d27065e39a40188d9d009e0134063807b1e4a1ff409185e31d6617ec7a8852506d61542091ceb31f2a349c7fe87fb1dca0cbc7348f951a4e372c0188d9d009e031c03d87211ef21c8c6a781551ea2337c0f181231ad23ecc6d68f291e923f947898377142e060414c8fba99bf08840c081b9027238c20aacf951a4e372c018832f1cd21fec7728d9d009e031c03d87211ef21c8c6a785251abe3b440aa8e311d66078c110829b053a04fc4fa47fb9f2a349c6e58031065e39a46ce804f0ff63d442928eb31e920db476587230e423c946a78f790ffa3b440f18cdf0aa2178c110817d037200247184cdf89fa05f471847fb83163aca2f4c62b046d16f60238324865f0cbc759456f8a3a012419444db8ade06da197cd7f02ee3d4205ec3bb1e5101f627584db0cad0136759804d0bd239a46ed81731dc901362de804d1a823e5469387fd1e4a001c7ca8d27009a35042de87fd1e4a0cbc6ce87fb1eb202f47a88dab1c6213f403e8d911e7917a67ca8d271eb2014c2de804d1a8202f47a88dab1c6213f401785210aa2178c2f487230e42353c7bc80090372337a6edc0bd1e723d42197c02f009e0cba6d5cdab1e91001e00380008bd316f47ca8d27009a17a46a04dab817a3d44759869f02fa3b926c8cd690b7a3d6405e8f510a420ef46d58f288bd300bc03f407d805e148406485e91bb601f241dcf9503f6349a2decf951a4e02f40fd8f50809b02f47a88f951a4e01340fdc36d1e91039e073813a809b3acc7ca8d270b7a013c6ce809500a639a402681fa8b7b02f47a8883b1c6213f42de8f590a423e54693807f0e461c847928d4f1ef21ff400485510372178c7598cdf1cd235fe0b98f8499bf02f47a88ed103c6088241dc5bd1f2a349c66f8d9d009e01fc66f8d9d10763aca66fc0451daa3aca41dcf951a4e013c05e8f511eb21c847bc816b1cd207ac76845bd9f2a14a469345bb86ea4032294c0311b9502f605e8eb289a3143c1c0900c87970f1c1e544438a1a157a1d3c5bb09a216f2104cf9500f6349a05ecf591f2a349c7cf883b1a8205dc734852b04120e9c6ce808f018a02f21d3cf951a4e3fdc79483bd1ffa3cf2104cf5902ee39a42958f951a4e20ec6a0802f1f3e082479e83a71b3a0ef47f144278a120c6a1d3c52b005e03147fc42099eb205dc734852b03163b940c08e311f2a349c41d8d41005e3e7c66f80c90a523fec6bf807d1b22367479487231bfa01b47d98d4f0ff20e9c2248443078e3c4c24a8dcb047604ec2838f5b084e0822801c34d1b553f8e7f18f288a530d147ca8d27107635040178f9f1eb2032403e87231f660e9c2948f12874f14241d3452986ee3ca42948d7f805e03246bf50018456))) (q (q (ReplayFast.packedGroup 6 0x20545bc8b532212441c8878573059a2d8425186c3106e1c7488d827715bd446e17785cf04363e9488d82a8a20f2d4c5bc87010ae60b3472f8adf05b209dc3c887931ece3dbc6a086bf220e2da288bc67509e944265bc8815222e2d845a982cd2212443c2e782ef059a086c7d2911b05521e4c7b78d4116d22d840d5821b11ce23ac25186c10c6a129c7cc80ad012a1014215511b853a055c5a1511796f21c0488b51199cbe088288bcb5316ee397c56f82770f263dbc1669100a22b055c0468198a22702341c750e58b164392888c2d71f21443e53d910da1f62d82885c5cf0aba087430d510995be09dc3c98f6f1a822da43c88f6705b2128c36091078c6a398c20080b716de441625a811aa2070b6c08d5101a0462d8240ac81516f543ee16687dd0fda20dc15990f18e3a0be240acc4317d21bec40a90f10f2643f286fc55d21bd43c62b98be9059a3dbc87886c2a1e70a5c154481597d2205487d855d21fa1e4c7b790f304a608ac5d9829d1dc643fe77786991dbd43f616690eaa1e718d416690f2a1f72fa4166829705521e4c7b78d4118561e447b38c1b09461b0431a82a31cc62ecc20082d7186e43e607a84b5023143de09f821f1ea742cc12a4815a1ee31045f482cd1ea6152460d858107d220548114f5398823d4c2c08c1a9ea73b9c7a9869f1e9543de6208be9059a0a5c15490f58f263dbc60d90238b02408a879c6c121e3128c60d50ef8b5207ba876c14709e943ae16d82f8a1d3093c873c1310389439605381c6a1c701dc06850e18b86172427a50df843e023486ec13f0335436e25c83d6a1b3086c0a590d78356076a85fc33508a540ae2e285cb09e90cbe172832e90270b9c4094f3985c63ce2212c6ad084909ce1a5827289f3149427c500f80a601fa801c499201d1cbe02c872e864714641914fa185ce3e827edc21b217d3e1e2568f869d97015480146b185da40aa357c36d1d9504de01c81368c4b011c7ed45678d62159a114c6af0c49049e0938228835304940d44397860a0e5a2edc2190bb5433e25b90ce8ce30b8c3384427807a109a320c4a10c813fbe1b18feea00f0b4c8034f81859a3e026b3cf911acd369e6d3868d0d2a1a4c76d509b8a2e426a400c4a90d9d01ce03988009c37012470d50d585d23d9c7b184b7219e046432d80eb08a1176e17785db02b63e92869c49b07ca131a80dd01b0381434641b871d04ed433e17486d8a19b193412950cb82ae38e2338c4b30ce1432616582f2a18f12dc7b38f630232098436c50c5895e1312861d0bf09ea1adc1178f82a18308b404a50bf82b6172c7d250bd849e180c85950bb8e02397a3a0c741023142e608d8275019d42de26290b587821b627c3c4591f0d133617584cc9f8f11c423782dd0cca3f1c36c50b3858236b609f81da812b083c10980951b5942c61668d40a15f0f7406650ad87d20332693c0cd0e621ccc7b387bd1a4e046a855cd690e7542a60358de6a14f429c5df509fa13e0f5a853ca1721420b541778af7142e02dc258811b0e961cd406680a11ece1f9426390a5892e044a851c71f023542861f38bbaa13f37d403683d0a13b0bbc2e786eea13701140eb814ca133144c8414273806a13ec291807f0e461c847d98d69063a1174198427184e60ac41384ed180a63b423d3c5090f4d1d8e02f87628f4f00f43d347ef80be1fba6ebc0211bad1e9e18d87a70271425e01d8f339e661d5a3b1c5310ec500ee284803aa12b1d4c0044fc99f921b0a073c5070482039a849c509007a361e6c38138a12312dc08d44f989f21542847cf6905ed42363b587968f5f0d5c3d744338866023a209c5310825422e18583d0a11317441075087854e06426bec4b71af94216080810e80f71c8c03d4007805e001a198c0550661420e2b48d94a10312c482f507f85b60bda3e3c4a50f8d41f60ab82a5033141ee153810e93c7279c23289e2a0f30c3c185844ea0ef0bdc83ac7830f2941ce096812b041941c62008428a0df16542c784f4a0db191432584f4a0d712bc3fd83c1098941a625684af17c5419e27284d90cad1fee17187faa0cb132406690638e721fc2830c48f0916114282fc11b03933f3426241c583920ab40e25051843a414282ecf631ece0ba4814811b0b52416e05883daa0b312e439e83daa0af100425c83351d22113c82ac65b01d63a72829ceff1a2e0d3478d505182ae0842827c15d052141362a48194a09712a47da50498596402a823c51b029908560ac81908423085415e8210a08b055c14850438b9e40ea815c67d20552cee14f829d167541062d38eb89c13055c704820e9bab0a7c6ea503f8e3a11fa81ec5490d4140ee17786f2a0730bd417d86d8a06f084c0b98216823b089408e50358ee207b2819c49d0f3940c60cf87eca05f102406d502d8b6640a2815c101051d40a617484b70db5409e73b86c71cf5027e1cd809ea04b144c05ec0bd0b41408e25186c28f1b1ab433382250f1a1b62810c62d081533b63528ced0db13f5e0588fd6a03f019c3b381c28eeb07c43a68774a03b0ebc23c84c0a0370adc1215019844a0a6c12150178932119c26050118a36145c36947fb895e1fea807c467083d402e0cf81c6a00f162c25186c48fbb128c3ee4ffd8ed21dec0e382b704893fee0a7865b05213fe60b18e389fef1c343c54fe58b2e164427a4eb38966) (ReplayFast.packedGroup 6 0x4540cf9185206942be14e8e7ea14b1ad4857822b05da0b6c16682f90f263dbc12982c7049e18d40e790a4a15f1b848b790aea31702dc596516fa2520b3417c87931ede44d605b9127965a408c58a50afa2520b3417c87910f263d9c7b7911d0d8218d48ba46e18b9a1b8489a916f05b608ac129824f0a360bb416686bb097a1bd433a865105f2129c3c9879702263dbc39a80a1215e449a8c4c4bd0de544d67e286e18dc244d48b7c0b722e544d635d82390daa07cc3709129059a44d454482f915de067c3c9876921ca2e6a89ad129059a44d417c4f939f261d2a89ad1350f2e1cd414e916f0226028406683dd097a1bd484f82bb0736093c02280aea26b44a416682f90f2e1cd414e916f0226028406680cb07ba01dc25e909f073644d40578011028a011c6f3809d20e21fe40cb518584c6019a370c6e122520b348c2918305e612f43c986f51ede0aec12986350d82128c8c3c0b71629461616686e1230a44a417c5185a2520b343c887931ece3dbc88e86c10c6a1e447b3825305761bd4255811aa287093c12b90b30c6a15cc35f50f785e63da408c47f7827e064a370c6e121ee2bbc14e821f1cfd1b8689482cd0dc20be43c887931ece3dbc87b8aef21622c748a1811901d603d45928401094e043c2278e630fee10a28a1c7931ede11bc25a86c1164a18d4883c4011cc543de05b9129059a0be43c98f6f0f223d9c88e86c30d8215cc31a90f69bfb087c85941e7856e079c136481583e6441c8988815228637f28bfc2e5023537f685d8dfd22a145e6169876921ca2f2a6fed0bb1bf93b260608ec8a29308b47c14dfd897a45242e985d91bfa04fc38091790de137f66fe917d82d245ee046810ea29312f438086f322830aec7dd4dfd925a24c4046813f032e156c27a822f0c4e37f2898c1f3228645ec898911522a144c60f9917b2286441c40a84bd07ea17348a8880d0aba0874046910b22d206640ad85a509d645247b049a9816e0b9488241f3a286441c40a81f3135244c425e83f50b9a45f48a0918322520b348bf82f8a3070a748c0c0b715dd45fe3c88f67011a44a408780eb022945068b78113213e123c1cd9141226945f60f9917ba20e450c86f51798576093a8bbcdf5002237ca8b7c4a7226945b632884a71f15455e0e7824ea27f165c0a581dea2630b3416d83f50b9a0be43c98f6f224f0bb425e908b0dea08ac35a82531f36093c31a851b0d82445c24b8399213e044a81ac2d904ee067c81a8790980f194412949a983e6450c883881513520b6c166880d0cb6173c86f82f90f2a1c5c3c98f6f097a44c487d8c0717360a7425383f5224d44c616d82cd05f21e5438b87931ede0fd4544829d2262129c893d13f043a39cc6788e750ae6449a884c21b22ad3e9e160820e935307cc40a85cf2286441c7d383f5101a26a487d91089353203433e84bd059a2afc16d84b505f21e443c98f671ede046c05883d7091e12144d451679ed20be288ac55d043a4452884c22b04a6093c28d896f22713e9e1158ab785de1ad47c149a9914642c455b842b0c9e44ea0f9c2cd2286441c40a916d0e0207cc16d84bd05f21bcc3c982bb05da3dbc4d48fa71f7608827d3c2cd04a6093c31a86bf0ae604fc8b349a9859a0b6c17c87911ece2cb405b8115011a1ba6075810e83e71c0435a81f30dd61ba429d8fa71352442411085a322cd442609f82cd22520be43c98f6f0f223d9c04682570c6a1b04087846f184f03ac08c4c07a162301a4d4c2cd22520be43c98f6f0f221dfc4d489ad175e42c414e8c271cfe44241104fa783e614ec37486eb0b521c0435a822b0cea3e9c8b782210b463ad42c18a6b05b209dc3c88f67011a41ec07580b7022945be115853b059a3e6c16381af1bfa45bc41b871d21d545be31a90230d82125c2508f8b09ea193c6034fa7965a0b6413b87910ee23e9c563819f016e07c27d3c2c7035e45840a5824e83e716a438082cd22de44a417c87911ece1dc425e86f1057607cc7dd822122ce3e9c289825283e744a45968baf053a02dc08a8ef104d207ca8bac13f04ad45ce53590fb162945c60d782c6a2df0bb425e86f0a2db42ec40a44419512110455f516b8582394a8b4c147011a066a8b3ceb51cfe160c14e8a888c6708bc319516585ae0be28b1c89f114613d28b0c9a9135a13d28afcc1721f62b1a8aec6c321e343c441b515b894e044c0eb8256a2b30e642b85157835636b28aac22d0055454e7c18f9b045e13d28a8ca9915fe40c45e5514f83da098c08a514d8c4e20328a5c0a10225452619a8686a28f18d412a51178cf6445a8a2c1b10055450e1539106a28310a419080aea27f15243518635085a10ac1bb913d891e0f4289dc22b227118b62a08686888303d408c42878d6a0a1c24a85410c5a1104343513985de1ad433d86751ca73e6c72982c6a26f088c160826d029e085a894c2d9225144d689890fb0552301c899c7931ede42c2898c2cd15122adc16b8f91216118761fa855d0c3944be0ce81dea25b0ca41c7512b9aba37d47c7512985ae2bba893c6990d7d3f2e1778fcaa24b08bc1635123816e046a890c0f50229447e26e84d90d0d429685286c0a23b11bc08d511b894e044a845c30d2115443e0238328a213196c25381131fbe02ac0568223045e08b41378687005603ac19e8dda848f076c12382c6a20f)) (q (ReplayFast.packedGroup 6 0x439c247844ea1cf045408d80f5095630dc19a83d087b312a408985e303c606e40d5821b0b3202b486c81db0da618d4326824d065239e48138e6d074e1584280880907b21632693d1a118862ec417785cf05ae0a7415487910f261e5c7b3877f0ed21cd46938ac90596203425e865b1832029c87380b1226e4426163819d038204c4153824ea1cf045406680eb01ea0f741f18c3518020cd481ad13d089d349e2e782ef136a26c410d8f8322123e941178fe50a8620324d7c3e9093e349a0f8c9af206a07c4873822123620a9c85751b1935e12a4089903503e2439c1109177237d439e4d7903503e2200482584a9022602ac056859303aa075c737829723060a74127890712062ecc15d822d1aea41b4015806102c139be1538e7e9197105475541f18952044c05091291196088473791a323060a745778a890596067c17c87910f261e5c3b887690e6a07c480585e7019939be89482a90f221e4c3cb8f670ed21cd415384a9022608e46d48e6f165a29ac8558e770b0a2c52855c4a9022602842b986c721cd39be05080b71352358c08a80cd019637d403680d300a200c473780e106a642ac19648cb8dfe12a408980ab015a232c14b829d027e241c481824f04ae0aec160822f045a192c363802b010a46c2465c2a705521e5c39a84a9022602b405580a12382231c4658b2d162a0fa406880772369470615487970e6a1e447b39129016e045406591bd81d646ee03b810ea373196c37a51b5827e093c12b82bb058208bc116864b0d8e00ac8d8c1611bae36e61cc85d30ae1058625e85d902c21bd429a8196935f40d489480e504722ec44d789b3165e30fc380829d05521e443cb8f670e6a36e405b811501da03c460c83e9019a033c01780a5103136e61538db8a06b44a407291b10952044c8dc91bb1002412c322864b0b1e40d48da82a7237946fe05b8d74a37b093c09480451be602bc013809909ea171c25e8e170a820f6a8ddd1290dee40d65d98b3115960a7481a51b9a36212a408980a10b3202b482586d30dee19343258bb31662306c194829d016e0aa43c887971ece1cd44d480cd019630dc1ee83e300ee300c8dbc335070d40d6165819f219240d43c851b58576467a8d8cb2f17620a7489482a90f2246c456482cb033e40d67b380b7206a11ec08d51b197620a741548791188644a48d891b3854e3eea8d8cf67165e26d44d882bb045e02dc4d4811b186a12ac2e686f50cf23f946fe51af896a3db28d6cf8b0da146ae85d8c42a353051412751a78cb62032857d0af15dd469613486a2a3470a745d751a18d6a1acc621519f8b9a46228cecc43165e1ac416c8c3505f21e448cdcf671351466637b8e5ea32f397c621480390061d642db51959fda2bba8c2c79122e73d8c7ac40e5854e0392370c4bd0b9a427a0f9c047085106a68a580d081cb0b340d480e504560bac129863503e60b7417c87910f26055c7b18f6f051a1b0432d846f0db1039637080e5059a07cc16e82f90f221e4c7b187691ede457c8c685830d86447489341f38d7608e40f986e101ca06a416682db05f21e4c3b487bd1ede42ec6018c41159645cc2c19184a323041408740e58352039436a919104560bac129821d02ae432c146919382021ee4083907ca3231b8407282dd059a464c87d82f90f223d8c8c851278d7e449c0e2519385ba0b34544918d053a3dd28c8cf591735463e19a83d4a31b3d64544516d81fe0cf422940e58dc206a435d823903e603941158253049e18d4094851b0ba245b44de8c031596463408980452196414407c8ec8a31b45cc60d87c11066401a8b6c6b5097a203433a916d227145ce2538c1b1856162c053913587c63e1618983ac81cb06a437080e51f09430615d82c12181039616d85e303c608e42e7821d059a0be43c98f6f226a43ec0728b9aa26b2a24072c29d216239e40728da881d31d6439d40e5874e2024640800381d2000c0725127826218d412b50f59d26433a294d0cf0a520462852c79305f11b860d486e105ba0b3417c87931ede08648524fd7a0523f5c84846e183521aec11c81f30dc243d460186fd18820fbc1fb82191d3d43d635d81a90dc242ea875c3e317fd1b86166913521d506a60d482cd0dc20b7417c87931ede449c166916f0dc306a437082cd1662310487a8276a2e30b348b7c2dd229f0be43c891439ece3fb288ec49722953e1656590fb183506a60d4822b0dc2094c31a82cd1f0a0b748b782f90f263dbc36084a3162a02dc88e4f85859a2cc460d827709463e12891c6b922e140d67b38771229e019a0d4c1a922e606a437080b722520b3417c87911ece424416682f90f223d9c3558bb3206a2b2a7f6c4b7224506a689486e1059a450c5988aef035220ac41b8811a18e1e6a0d4c4b722de046c0598b15094606e42f182cd0d561b0c36085770c6a094c17c82230f22019c7b181a92052433c4088feca2df0b348b35143859a09dc89ac7931ede087c852c13f22851b8685286e104560bb435a82cd05b60be43c887931ece1da47b78253058e093c31a819d02621b0424b846f022602840e0811b016e29aa370d1290dc20b3417c87931ede44d48b751858d7e044c31a80a121cf439c12b516fa2521b8416682f90f263dbc852916f20462ab42c186c308de3db28b7d129059a0be43c88f670d562cb45d78ac7206b) (q (ReplayFast.packedGroup 6 0x4fc0c88085027e241a8cbc13f025601947e884e7120f379c4835195890212141ed51838a6a1bd28b9cd5d1bea07728a9c25704a605248aa4d559ac6352412e8d54a257199c6be5109866a12e41e85035897240d201bc2a7006d43a68118bcaa1cf16a48dc50d9a1b22bba871c40b092919c625a82e90ce203d474950d9975e2ecc861c2e51a4d02961738eb2806f000c10f80371f8a2e2201bc00317ca2bfc1728d27016e04fc8578239102a000c5f28bbf07de24bc49590af037208e412b863517960fdc2518581005a1af441588331ece1cd438c8115019a17c407680f1014a00da6f3c0ad1bcd42be0018be6a14b196c36e4ff780d23572613c1ab041a3e9405885a9184e42427dcc6671afa02c42e882129ecb349c61f4eb7900617142e5902b1bfb1adc8a94de7815645541274d2f9a5e33dc0628d6a8b23200c2c890c29b5b066c0c98d7380ca379a693c5b31fda309e7b29028955b15cc2f848038b2e436209ec0ad03b100de09e80371ae51636401858c920f3e3c465c2c1049d059e25c82ed0cfa059a451c2ed233d1dd63ae844e8daf0b0412a456389460f6616686c0855b19f437a41678b9a1bd2072c21d02b615541ec821080070a9c156800301ca059c16e86d50dae0be4165889f114612a408986b30ac6349c32686450c9608ac175824f02aa01140d890cb01fa389a3aac21702d6084a36bc7911ece0ab40b382dd0dae08ac25b8c2721951b5e07281670daa000c15685630c8a1e4c3b487911ec63d9c254811301420b748c682cb0dae1bfc8258573038a071c098819d049e0aec25b90912052046405885a901d6085c1098175021d1b5e3c88f631ece0b7425b9091219e40a408c80b10b5203ac32d8f631d66199c4838903174e416419f906f136d158e254811304a6095c40086d305760b0402286ff0c1617cc6f98212855b059c16e82ad052e0a8c6fe44418b661dd2156c00301ca12a408980a102ce0b7436a82ad0f221e4c2b18f670ed21bfc09b904b088215cc11590e8855b0b7417c8d27055a0b2c5358137016e35f43a5865b0cca1dcc55f858983da04047fb45638bc6000c07284a9022602840b382dd0f221e4c7b38f630ed204dc22082cb0456093c09881c5038204940cf85631192433c81486630cba16e44048b150b124012220c16705ba2ab209bcfed14d5000e07284a90226059c16e86d5015a000c14b82a305521e447b18aad026e1bfc3e388012096192c0ea83291d5636d474484151eb22e8a09bc1ab0b32086c369824d03b5000e07284a9022602b40dc81670daa08e4220864d0c960ca436b8dad0dfe412c0ea81d71b6a39fc7448e0f026e1d547dc88cb000536b60d58599043636b236bc0e502ce1b5c25481130daa1bfc825859303aa075c73f824f0456468c85791830b6635d475b912b0bc214cc6ce46d79f8a1b5a7fbc14f05213cce0698ff68daf039425481130d66059c36a82f103e21b5a6fecaad18331e441544aad9ece45cc8ca46d7a2ae0b1a0f8c5991bf9079e0f386d681cb059c0728aad159207c460c4e6fa1c6043a60ccac905960b7417c87911ec630641518c2b9eb22ec260cc2dd05960be43c88f631d6630d43c987691eb22ec41158101049e04c40e0819f21962cba556c2a701ca059c55682a90f223d8c8678fc50cce2ec2556c29d1f8a2ec22bdc65b0b521b72220c4a904ae044c0eb86d283e3029c60c416781ca46840b3822b0546093c09481f105d60b1c0d8844109524334089804502ae432c14680eb01fa040407c865b0056262c7c5899f08ba0fec25582db0e81110611582eb0546093c129851b188626d489c815705190e9e82482cb0ed242920f8c0e502ce07c416d84a90226028411582a3049e04c48d083a7166204fc56582cb033e0be484681c0874f08ac151824f0952044c02282ed058e455c04b80ae83e30a8c1158fc515920b2c8ce416781ca08e40f883a70af612a408980a105b6059c3e3904b0ae611045d98c4118560a7415487930f2e1da43de8735155a2b2c0e28c1b07d226bc1d680d1016a142401e8313158f3ccc09d4aad83aa39ba220c1671cbe07c20b3c57b05b612a408980a101ca07c41d391a10dfe0bbc7cd81670bbe203425e8f8b1a4e1e443c987971ece1dfc3b48735155a26dc22082a721552ab617786790a86439a220c65b05de0b6c5638aad151211041f4829d0cf219cc06680b1226e394c32586d30a2e0952873c2db0f221e4c7b3876908820b2c87380b1042e0b0488450e78f2e1cd43c88f670236033425a8c331cf30fa46074441957e12d42204d2785520be414e82cb1511059e2548113015a02ac177914903563e6c25485df097a3e2c0158ec9012a085c0ea8167136f1b4c89e906c8af703940f891ab074f0e9c8cb84a91002412c08986450c9615cc2cc80a105b6397c4dc89bd17662b2c60d902b20de0a7416590c90f221e4c3cb8f670efe1da439a81c721ce0adc058821d0422053c2a1854504da09ac33580eb08a630da1eccf2103310e9e69384a90dee044c5d980a105b60a7415487910f261e5c7b387690e6a17441ec8acb1836439c05882a70dee174425489bd137626dc4dc85e303c642ac369913d20da147c10e82111cf239dc2a183a70af6162473e88090cc2401289ec1b322b1439e08a811b019a03ac07a84ab07ba0f8c61b8c03066a) (ReplayFast.packedGroup 6 0x94c54c8b8917ca18d471b824f05a60b842c1859f0262327473b82c7033a45e40e1901f0e8e1dac12d883323aa046269ccd39215d1e163c288249a7344948038137000624c47dc85cf1a7243be09790ee9a7308e436a9131177e04dc1608931006e2a64116822f025e092c8e6911b0ca22f5419185131796029c2c583131a7147362e7820f239a40ec37784bb229b150c3434fb980062fa45c491250582401c7dc8136a24b42bc80391dd0d6a3e6c09b8ff3006e000c12989311c6e45342e79124a3bb04dc2e88253026e401c8ec8ff3006e000c54c893117122fa471b82d3209a20ac6a08bd50c8e44928edcf750db5401e09b82bb05de000c5f380371532094c31a8be917123d6441e8f6f200e2f2a76aced50e8d081636f8204a3b304b4095820ea39f0e643d451cd812a00fc0cd86030ab244f4892c65109ea039488d511d85a61d9c41581c5223a1b0a28bc5170b3d43be12982c1045a084c7548ec8a1cb056c1084ff38d723fca102c205051942ae1158157051a38dc89c45dd8bae177427a504d9ec636ac35682e11ece3d8c84882650162019c0ce821284cb0b8c25b90cf04ca04623d1c6b72249136e02282568137026c26d43f38f460fca7d1c131209904de1538136935f189c7d186508b131f4c21c41ed8812125209bd1cf026e07b42c486f7239a000c5f289af000602dc254864d0da642ac3b6871b1f8746f45e549af800616248e7813703da1bdc8e68be5016e0b945ea89af179516268e791cd033e16223b9c2cb05f11626172800317d202dc7f68d7d0e96196c33386650ee62e242c48bdc935f16144d747ed829e43ba09bc7ed239e04dc00190e517c926be05389ae8fdb04dc0f687ed00063f0a3f6d1cf239a067c3f680031795475e094812f04a146f605390ac9b970f5c1ea83991b9545464b5896f00553d962fe875c9cb30b947b24529896e0ba47b38f630a5107b60f68e5920961f1c7df800317aa2f9457f82e5016e15cc05089af179507b60018e592096163c400864b0c8a12a40f68037126224b427a811322ee171c8cf84bd1c2e0aec2a0824f07b605142224e598006396271bc24f0a36094a1f1c0a70b160f8c1898e3701a1439617280b7006e2a645f3819f0daa08e440a9179177e1ccc3a383ef022a46f40674e5997ce00dc8a841ed9cb204dc00181ec8b23196c22b41ed95fe164457f8037153224b449888010c8a412c2b9906f1796029c0cf82e7016e3fb43a3874b0ed21cd43b981c5019607b40988077029e15540cb4e5980062fa2362c7bd05120eac23e841a85730b4c0e38e590d8904de01b91cf05ca04dc872819f0006094c5f38be904461aac16982b91fd9439631a90e4826f2a645648acb059a47447b48136a1cb00dc0018be715fe2a640cf90e5179543b61298257045e43b2220c0b708823fb215cc74d0571475623786c480cb064c0cd80651fa1474e05b8d7c84eb09d406551d185ba0be20f3c2df1ec61dfc0f380668383067c0e051cf80062bfa8e6c03700062a628e5c145007e065a213c3a5084d47262a785f0a1cb0b4c8038e5921c9471e2a08682887b19ac1fd845d01ea10f28dfc22b0d611c1e383807e9ecb3d9462146178a26143430b4f41890210a26cec491090e10a201bc2a7006e45d20b0c0ab03aa36740154037854e00dc09f816123821b1c2c985990d661eac325864500060864498892d17962f945c484f507d2176c0ad8be90326199c2ab853507ee3d028c1c5332305058601b864d095204fc00182a7126224b45ea8aff049e044c5e580b705ca0aec16081f10142379c5f28085135e15cc82586ff02c242648df505b8f7a1cd41d780cd0722416a8e2c3af08fa107a8e1c66b07f61d0625a8740a38306ac10c81daa133174c84c51bfa2b241b28dcc3dd070944ae05b912b17d13fe607e8ff8a3630b0412581daa357075c0895197865215bc02381d88293052409e51538952412c8a0c1d5022543d625e86f30de2174c88b50998bb241b275bc4b705d208ac146806f1bfb196c07590f4806f0a9c8a080369b5716a481447498cca35f22c8d0c317c914fe19b83d484e33f948ac84f4848f041c2294037800600dc8a991971b56091c35a85df0f562e24498892d0b220a5c0a781ab0426468c5ee82e1016212d407a811b0e921e0c8d38270848f36ac151800317d224b4498803721323adc8a9800317d2426429f8b891b56465c498803703561bf41238dfd09ba1a0c3338ebaa133000c5c482e3232e46ac01b4dab806e426435a87ab006e42642ef8003215e00dc8a99197213236ac8cb8037000624b449885909b5706ac1098b8905c22f948d18bdd096a36aa84cd153006e055c001892d126200dc84c8eb7006e465c0018b8923622fa28dac3fb0e8146c617491ab896e06ac10980b102361d344208f58a133000c5f484b705d2465c8a98931006e06ac8578be51b56084c29f85d71bfa13740a581db2132095a6d5c92d126202c403580bf023636ac3a351a389761c0481d5153800600dc8a99197843200da8a9cfa50bbe241c5f44e9385d212dc74990289b573dbc8a98bcb0c6a128c6d542478d7215a41234591835604fc2c881da9bfb37f46ca4c2786963432483c2e9184d01be115828a806f0a9c09f8e61006e241c09f9197033614e47e8806f021d46760838190920f000c4968931006e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c1128be705a218f441f866705c63dbc13640a997122fa45a9822505c61ab457f81e7209615cc2cc8bcb15320b3c053819f0151079e5c48be924222d4c5f382d10c7a079c415883e83cf0b440f34d77894e1ea269cc40901b60b0c24a47678a8235da2cfc455054a1d9c1758157043a2fa42cf8dfd1cee0b043a6820f108236aa66fc65b0d491d9e57f82e517d2000c5a98cdf209615cc2cc8bcb1532029c167819f0ecd337e57f82e500062d4c5f48be705a218f47f687471ede20fe36084a317951d9e0e391430ecd1e361fd87818626106a136c4b7107a1d1c3c086dd1cee34e4136478385c20ba45d947638c7a1afa22ac00319be2004825851317d22d4c498892d17ca0ba48618aff0ec608649068b89242208943338d7d219e02c441f878304da3aec0a7862708aa08423b1cbe521860ba425b892f1256000c5a9863515320b3c7e18b89242208943338f390ce21e346be90cf24562f740d080b5107a20fc5df877b0f06023419a8245048609bc136803901da1d8c3838d129f87430c57f892d12620a940ab82eb1bfa0b0411991e70bba1cc410b80b11f853e5e2b481b31f2d3e563d483990b41092e25c824b21b511060018a7b08822b7a66fc00317d22d4c5f28be7218612dc57f8f95241a2e2466f82d121d13e565f28be700062d4c1688a990b0648d45c4863d1f2a3d6291acbe717ca2a642c190c315fe0ba425b800316a60b440ab863d0d7e20ac7b38f631cee04648679029105f02c44174dfd85d6055c17484b7219637f414650ef800643bc56f4441833e1102919d1af174d41d60a79007844a0b5c803907504d948c67b4900682a30a640a8522f8a32195a892c14303253e8e14f82f90f2a1c5c8928fa30d4548b60868194a25f04c4897522b8a9e2f92914c025003e030a913c2ed097a48642e986f48b6316c42a585eea44b19ac22e86a4a447196c3358fbd181d48862c9859b222d487e31f8c28a43b0b7c3fa521b8c56194a90cc4bd09ea445c2ec86f4a42f19f47de46318c62102411b521581d641da909c299200d48469088b53053a2d0a908c29f05362e22907c2330519483610c815705d6241a905c2250485374e2408dd2a41308640ab82eb1f49476e16e91daa40f1adc11a82c6a40b0c4c1b74fd79ece3d8c7eb520397362ebc8118bb0a4030b248f941e7844a079a8ffc3350719187e30f83c30c310f2e35984a508020f2c22751fd854a39fa892c225053244928fdc65b08a547e6044819aa3ef04a40958192a3eb08c414741e78d5a199c0f351f385ba0a7c17b51f18f223d8c75951ef800647a45bd51e79ece3d8c73b90290162479a8f6c7370551167e058859e8083064c0208198a3d70a7c5f451e985ba12dc7b682f901621e447b38f630232433c814882f81d6196c2d4882ea3cf16a410b51e58c4e1a0a156c2ed055911061728440a3c71a542f851e1896e0ba47b38f6302323acc867866701ed477e29b84f4a3bb11bc7d0513b8c6a44ea8eac45d1ba9473631390670d0546d67b490f8a347055c417420582ae133410882c10409464e8c984cc9f4f045c075904521961b7c7d351938582432a823c2312195081e16b90c88137081c04d40418082411a13ec27d041945e62ef8fcaa28b3d9c7b1852905823f5a89dc13104851d163a2879ca263040483bc4b91f79054683b8150a24f10048934fd785d23f5a893c65b08a143e617090f89e9303d425a826f1e920462892c2f31f1a090a88ec50d0ca543be0018b7b21862dda857c0b7165d42ae022824e83870b2c0e14cef8cce33ba125c3db026f0cd41fb40378596071a001c137000624c4153803717120bac8558157049500de0018037215e0a9c0fa8fbf125a24c4254813721de094c754825705760b04117822d1d92051c2ee90c102d6085a877c2e1125a24c432686450c961b1c37f8bd50bba26dc40686790cb62f7407a84b508ba46d201bd0af054e000c496893103ea3efc2548137006e174407289b70d8e41bc1178252a15f0a9c001892d126207d47df86b3026e00dc3e3904b1002191432590af21de2e2411582eb219605548d480fd01f24512877c037125a24c409b8e5f0bba2fa433386711afa2f7405884b91b960fdc2d083350ad60f6a857d02b01ca41ba00dc01b002202ba848c4b705d20462826c64d094a1b4a75bc2e9218d39de174909084973adc5f441f5826e39dc175822b04960a8c0018931125a38dc0fa828d1d6e44ec5f441f584560bac7f9816503ea1e8c27a501f86760e32803c2d705e506f60de86be9f73144428682569cef04dc01b800315322f9c5c48e770e022f942c182a71f723d6472f8be89f7300dc0018a9905a620f47b187691ede45e488e81bb224d39de09b821d0495374619a877589721dd2125c2a7049534e60a78c9d8b5202c4108459f8ba20842271c4eb09c61a1a125c003049604dc49882eb0456055c14690cb04a642ac8c9424b849642ba12dc6fd1cfd092e12d8d39200e04dc01b800315322e2412582570262167c2ef893121dd167e5f2858305a62fa4826911c849700dc0018a9917ca160c1698b89045a0b0411186ab026e08e431a824b0b3e1b5440a8bbf07de177c5c482e12346084c1078bdd016201ac07a8115020a37443a3874b0e121cd40dd80cc8b3f2fa435f904d1055096e09b90071fe61aac69c80370006) (ReplayFast.packedGroup 6 0x2f20e6ce6b1a563d3c6e78e331eaa00cc84a86ae82ef169c72180d9894e41c2064c22103ea03248c58f97215e3d24168863d02a23bbc2d38e4301b2189c32984a709b241c434340d99dde02a425e81b905da19d437985a90ba626b43e891170286447406c4151853e04ce05b8afe81b33b8c7778e150a9e390c3d38ec2819302a40648d832422353433a80d9030244746a98d9f047a2de45a98b6f059a46ba06ccd97019302a435a84bd052616a44d685d3079a0f0c3759229044205440bb8181031a04cc90880d91dae34cc0648d00826702a435a8259222e3e04287855b058e035c09181cd02663964782802d1a363c746e3834d006a425a0e6ced71d9a34041a98d2882a302a414985d30a761bac00e82210d6a05446a68673215231046eb82c702863e520a8c0a90526174c1e683c30dd616a425e801d0442196c35a85072422310406c8d251dae34cc1638151019207346c685ea8a0f02a435a89ad2452096433a91170286002c7c08d9b032e023404480611bee37d40ef881d0a0e396409945079d9a3b8c694834b1d85002e005827e852702a425e86f305da484477590a91c9214ac11081b9052606040c685351c2a340402980330ea61a1c217911d1dde141c09c87511ad20ccc766844b021d1d4e019853509ba189c2af8eef068a141c03f875302710a4e05484bd0de60bb490890a9057a088477182930ce643fc6cdcfa30ca50a4e05484bd0de60bb49088ee31dd642a415d82210cb634940a885e51dce074c14981969b2f365c6cd869f1b05375e9148dd709e934a672488231d990a4e25e86b51b1a0a4c37582c682a334a40a84fa38286144c0cb81df010a37d27cbc0b7118d3e566c6819685270214046829307ee0272694c0f5186534965c48bb1059a48ca09ec141027930fe2538428935b25bc4da89ad1f8624c20a8cbaf17ca30fc166815081b30f240888fdf092a036462040d78502035a0a8cbe516ee0b5c0a845eb9a4a346c2f58d28803b008c00e80c29baf375c01380c29f030b047fb828a9e9302dc56f4f3383260644046855e994712ec81d40d781ae3102099c13317c9310631782369857089440cc2e11e911d8e11d8e0e8d7f03e4823445581d6196c05885a908834184125425b894e02b4089424585ce3fb20f3c2eb228902f631d8b688153000c22a80a916f647ac62082c905521e443c98f671ede02f40f382191cfe0b6c1528109021a2ecc60d90f907d2408c61b8e9f18860fdc40083350c6a114c32d8daa83cf115400180a916f647ac62082a90f2e1cd43c98f6f05922cc405b8f6d08de1e7462184a91836044c05090ac817b115400180a916f647ac62082a90f263dbc3c88f6705922b2c12291a1188612a4400904b0a26079c5d990f9186e3e5405e41e788aa000c0548b7b23d6310416482a90f263dbc565824518862004825851303ce1e5c39a82eb02ae2b2c6208c1b0b423e5c8de42458b061d8a0f3c0a9159611540018b7b23d60aa43c982c9166208840cf82e51cfe328c3848225054a2eca054c455000602a490881e7241a115400180a902660a7c8618ade83cf000c90881e702ae000c908824514f60b2c8f742458006484416491e883cf000c099829f088104ce14f8b76815302a416e800303ce12a482585730266091410c825b10320aa473f87910f263d8c3de810d02121afc6da811319fa3aac6f1842f01423d646154dab859241d47d14c2b9736018c1f48363075920665bb8baf0b5f0b248c291f284b708648fe424583ce04cc82584a901520aa43c88f63048a3d6486c4245a28247f20d0c2c9048904ce0f3904b0ae6200431a84a90152000c15487910f263d8c3b4825b0b5e39fc152810d021246346da811319fa378c16580a301a602840188051038e049409981a111d22062099c2a90f223d8c8c68133088116be12d80a905521e447b18f6703ce0b740018221034212dc73b9029219e046405885a90cb6199c07591a31685068615487911ec6412c2b988010c6a12a40d0918d229604ce15487930ed20b24051877b0f223d8c7b382dd20363ff40e38121026604d40d18f59120a12dc73b9029219e046405a85af0cba3cca35fceb31eb22e9a0d0c2c902ae47a2051c1a10146071a12dc0a905521e447b1825b1cfe433c1528667175d096e15487911ec63d9c16e8221096e39dc81490cf023202c42d4865b0cce03ac8d18bae83cf02a435f81e70552096c3c887931ec63dbc1528c2b059a3d6490141e7843243bc15487911ec636ac3c98f6f04320b240f39023162a47743ce4dab843236aa35fc0a9000629f415487910f263d8c7b78f8104b643a4152918d18563aac2c186bf0d8611bc3478fe2a1d3457c61f4f8181520aa43c98f6f000629f491a8f8122022de27c0c0a9246a0aa43c88f6305ba43a48c68f81185543a605490e904413e062c18f80a46b088415487931ede1e447b1800316ee30fc3ce846f10762ebc874c2a521d148ae058824aa3cf0fa41d6514f897243528a1c2c9059629ea874c157000639fc10c8a7d23d13f0e16687d09cb30fa41f78bf49b570b740018b77165a0b248a7483f85920be22cfc2cd0d85079e72c8b2e8153000c22a859f0152087400180a903ce412c2cc85d103ce20042548b8917d2199c75d868523ca150c833821120e2044c136c0471be5079e5c48be92422)) (q (ReplayFast.packedGroup 6 0x4fc76e82a704ad0f2e16083cc80db1bdc3a980b1001601b41ee83f507c60f0e4f1908080db169426e86e305aa1bdc3a980b10016173425e806d07a20274247806900c2043c1e583c280db169406784dd0dc60b5437b87530162002c25e83c700da1b848b981130c06120c258811b1ece1e4418c83c3852e042415484510785169626e82d50dee1d4c2d24aa1827e421a4f1c5eb05ca0b8457344dd897a1734067908b0dea137404e881d80d2018483d45a58162420226ed2290a8201b46ae91730f463f920e6d0b1059a3e42067c0cf0dc60bbc16a82bb01621bdc2e684bd0ea645dc08984dd039a1844153824f0ade05fc840838f021e207467544dd8ea60f741fa908107c706dc67541cd890a120c3a980b107a201b40e684dd09ca13ac2d283e3068642046758451103b03ac3a981b7022a3d9c3c882f90ee60b3413583e715610f8e2ae861a87971e4416fcf670962046a0e6c2a7079506de25882db2145033e2e684bd0dea06dc10e86150162002c37b85cd097a0a9c8bb8753079a044c111822f090a30641e887f3021e01dc06787531a36073416f89e114c62c0c57c8afb07c62bda25fd08f023508261729080836f173425e86f50d6a3e6c058800b0dee207411182c1045a08bc10482a7036e083c764875309be422c32883dd04ae05bc38986e90fca3d9c2588116836f02c437b85cd097a42a48bb87530226121460c8d33036e01dc067cceb097e278c58380cf0e6a1fac38944bf85b212fc3e884b121720fb41f38aa0897f0b643a98d25097e3dac3b941b78dee1d4c0588d1b039a12c40db42df85be42026a2ce3b04ba377a699c5cd097a043c0cc80690fe6183c04e4d2985b61dca692c2d9033e0b2c3b98c970f2211ec0334d1b8ea617aa583c3ed07ce2c1a675c46b08ce2ef260cc3f5221218b41e84c07951a42c454249ad8962325a104c5cd097a1bd400980190022030c1078543054e05140448209033520762e684bd0dea1bdc15383cc902b1fc43f0c71d05511f4623389d08f4f0aa43cc87c30e251d4e24e849b0932302a389c4b1098d1b7616d811b0daf3d9c60c43c389620f0c170811b1ece1f942638461143a0f9c5e443c388c22e1a0dbc2e120bd002e2e684bd0d6a08ac17682c71f361bd433a867b0dba446c2538f8b001606dc89183c2836f446c0db801b0dad06de35a82ed04560b1c88d80970b9a0e6482881b6801708ac16380971f36002c151828b215601a471346dd8b9a12f417686f50dee08ac15183cc8daf173425e82ed0dea19ec0b383db07ae0fd41a145eb89620b6c82f44d1891e0f6a1e6c2530c4e0f2e71b8c068787446c25381cf1f16095432784f4876f1f0c264426b85960b344ec42098dee17342ac860309ea19441cc86d70ae107d6256843883df01140cd41e594c60b4c58141cd95ce2e345038b8320622a02054c2e5015105de1f091c882a30b747ba8eb2826713c426f8656823b12dc7b38f630ee2046436e81ef01d63fea05ec4a51a961b3a054cf670efe019c08a81e504d5026e3478eb880bf03f40b18290803b000c05e8151003a200482585130c6a02a425e86b509523e2c72f921100be1bc437682bd05aa174c2ec809b1aea3e5c8c0918b1e9204cc6a584f5044a0b2417a8d610f260f141db877b1d2a3a7c2d08243023a0fa40dc91970f4e3a2204dc3c91ac2375a02fd2110a2618d4254865b0c4e195c20681132136017c084810d013605dc8c08f4902660b6c6d541779a8a35246a88d6b19d6034c01c805101c63204391807f068a0d8c3e48d64813742a41e590150329017e6d685350abe45f4799401d817a054400e81f5015212f43768ebb1cbe484473f805f1aea42bc8c08f490cd618f475c85a702123ef405b8b2480bf08241e183cd1c7e3a7c74a811d0fc204246f1401d817a05440548e5f003a35d40fa90af1e9218f40bb8eb8803b02f40a880a9097a397c00e86eb03ea05dc75c82931cc63aac21684a7091e1a64089909f09a23ac200ec0bd0152397c0a890a91c7e007425e86b50de60f0c1e68e9f1d2a047402f8da10e4207d462082c70136363467e807f006236d20a8c0a9097a1ad417686f10de619ec2e9815109523e6c8d64151815212f417686f30b52397c05e89ad054a39fc0e68d751f2e054487a8f490a5708ac71b41cd817a02a425e82ed0de61bc412c86b507860f3474f8e95023a208c0058e3e823b0d3c75540bd817a02a48a9911881af035c08740bd83ea02a472f80bd015214ac0b9817d0316062415285eb044202a425e81b9052e042408e85a70526073208ec0a90dda16a436a8fbd1a4a1c4c08e87530a9e207440a82d1044a1f449118819181d20765fa8b5b05a21f423a9cf571cce09a46fd411d96ee0474619452b817a02a429585eba31642bc7a484bd05a21bb42d487d1230d14ae05e80a9097a1bb437882ed2422360c778820907860f347248ed71d9a017c2958ee30302063470a8d0100660d4c7f0452b8d263b7a283ced11b1e1aba0bbc1770a5502f605e8e5f0151032628d8652817b0324152817302fa062c0c482a7044206e405e90af1e9218f40e685070a5502f611081b9052e02a436a85071a4a14ac0e6911f0e2602f412d85ea8e272de408e8c348bd718f405e8815064e10b2295c6270ca61364389450782ee07348838293817a487c5bc40bd8c7a) (q (ReplayFast.packedGroup 6 0x183c30a810480e312e4227406980e601a400580e90bfe182c10d83d51ba60c2c08981cb03a20924087833900e2379a19cc129025e093a074c0e9020b01cc15390dc81d301cc034800b0bf20f546e9830b0a6e184430183cf0bf203a413884eb1b061bea039c00b00e63b9c082428389121342082c073001601a408285f31da104166e98e290856193437d407380e6002c2e185c90be61bec25486d31b16044c3258645015e009401390e080e70a9c03986090c2a1fe4034800b020907be1e184c6820b1a2437d810f09521b4c089864b0c8a006c00a8283020a12e41dc83db03de1112141c22b235206640578283012e0552039c3390ff20a9c034800b00e60f54714810f0fe61bec305830b0b2a163c36391d70c6606642a2c54509e901ce03483390ff20a9c0878dd302260f543f9800b0df61b4c32586451aba01cc4f18df70f4935761ea830b0972436c6e5839b002e02ba039c3d500e21fcc0758dd3022600540058073020a1cfc16a81c9093612646028c0d1f8e2f1a19cc7f900d20fd4153800b071e374c08984db071a0cd419c810f1aba365c37d47f9854e01a4005855d0bf2183c1ea8dd30c061bec087811300e23ac425c87f8836b06d42b8427189ea06bc1384f759cce3a8a7b5c7fb172d3a8e6838ea31a39306660c88409eaf42d42634f299e521f927a9c4af1fc53d2625782dd0596325a78ec4af05ba325a011c815099100560118015015d3ac630783d707aa0e641cd85371b1602ba1e7c1291d610f2625486d280d301a41e785c30b920f242e885f300161bec9148d5309520c3c6c1424984921bea775c2dd08493b9e3048ed1a09a1bea1bdc22f06f539a61b28efc81cb1664826406981ca39a410d800b0df616642548113039637d4034810f04930a8c17882489cd3039400586fb0952044c2cc86d323620a9c8ab8e689ccf399c783834d1e3d3ac609681da9d4b399c6838ea38696343a733c35906ca3bd272cc49b09322f1a724c49b09322c42713c49d09322652712c2cd23a1385651f83df146538462f58a169acb03ac22940e581ca359267bc40919ed26de16c877281cb0a9c25481131be645dc0728019002e3aa436389b69b1f39dc6c74dfb8936126451a42498d6612a416382490da501be080806e9bef0fb41f3846717e136b624c906a9b57127424c8bd89b4338440cb4d9b893612644b04d978da6192c1944c2588c2119c6124d8f8bd628926c5c0170032360e83686d29ad712bc85b4d5d802a35726b2c00b0df5358611682c3045e438a6aec0491cc204126a9c6fb0d12362a0b4c1690899145609485149a670c9c00b84f48573162c0cf82b89a3708ac176828a99ef08b47f34bd38c9e09421bdc64706f5268e24e849b1479004e00980110185252e2358467129518b68588b108a2b04ac0c844db8a2a443a202c2ed0cea483a1e1cfcd02310e267088194839312c40e4811884db1ad41158e2483e702341c440e9829614347a9406d88c2119c5e9400b8dee1734005806d2236136c305861501d2096c10d81cb03a21b848ac848f080a0f5425e86b5094e3e2c73184290c6a193c32383270a7e0cd427a862d025e0b54127829703e609b41e1846112490f0e15484dd0f22221c467919b134509b625883c3098a1fc438e82a910be02dc45a41f3893a126c4bb40e9a236129c2e684bd01d207cc1eb40e9a236129c2e6826d01d1229e16582cd114d136e2e6840500da002c1538cf707ea183c68d84db091e34ca6a8d0f915cd353e24e83d89a9343e45034d33894e446c692ce630852193c80644db897a1ad425387a907b601cc26d4d1b801601b420282a719ee183c88d8d1b088a00fc0f74d1b8b9a002c0368405097a0a9c67b83f50c1e446c00d84a70d6a1ea41ed83430a820c620f9c48f03e6111267bc4bd0b9a446c1eb83d5073633dc0578fcb1c22136c09f90bc99ef129c88d8047215641c415d82c10c59101625e86b500da129c7c5911b00160a9c69287a9092a1014699825b19ee0bbc68d4d33880a3c8400d91909a4b446c25e86b5094e3e2c136825b19ee0bbc8a48d1b9f363b2267bc3e31be90a1e24e849b179d03a625e80e907a109b6247826d085103a625e83c7050e427a036c5cd097a01b4074861507ae0e6c24283d50c22002c10f821d1c220a9c08991cb015d18b637a87a30c59208625884c4901320843f447f7855216de41087948b2f3e6c8aa82c689b70a9c3fb43cb8e3a43ca074c06d0dee173425e80e9054e0f2c26d813f0b2d136e3a984db07ba0fd467584b105b606dc26388090fce02dc7b785b687970bbc40683cb0425202626387f10e3a325c3b9880898331f0c2634a2988ce11ac51449e388c2119c52044db87ae12141cd811309b602ba2dbc467146a27443ee8a4681d31bdc074813f054e165e12b824f2166165c76e40e993c6183c30486f70b9a1b542f180e90b6e39ca404c2cd14dd16de6d78ea51d463a8429085610b6e20246a78d5f1c160c6434d8147079a3b7475340e9847204240868ddf1b5e33dc7528ea31d42034c01885210ac2038407485b693c712f42e6806d0dee0f5c242839b022602bc15384da90070aec37a44dba156136c76e85130a1a186a2d2c1eb1d49033e27284d90ca101b6067821f00d9137616690f107b10f8e0348061021d01b606786f70d6a01b41778f831006) (ReplayFast.packedGroup 6 0x1a7c641402f86b2109c0248081006200bc63181d10a5a37cc6348c590a761fbc633408186b24022017c02f0062315a02ec05303061a7c628404d8a3a0c240c180530d72124c24684870252013462787670d2a3152026c1830a92066402e804d1992048c3058cce809b017402981830a92066428e83090d72124c246848702521d9c02681230c163f1a026c69500990176029805d091a14740948309090e1ae424987670d2a34ec66b405d80a6060c2a4819900ba31fc04087fd1e4a33143578c608103020427c405d884e178c091805d19921794665853b0d2a333202ec4270a3a0c2435c8493091a121c09487670a7a1a5467185e50099014e0c18c4b18f60174652842700a6329c29b853d033232ac6578525084e14dc655825d0ffa3c9465486af18bd097621385371956145c299405380a60974655405380ba32942138183189631ec029854906b206642978e010a6713e465681230c1632d2297c5e3024632b42f28caf0a7634dc659405d80ba329c12e8cab0306312c1398ca884bb0604648405d8d721adc094830b00ba32ac28891de80bb31ec028818318960174659852f061615241b2819904ba14f46578c47104e14962f185e5024632b212ec6b90d6e04a427a81470a65017635b86b508961504340405183060afc161828b00ba06040288c4b18f632ac63880530a4a1c84659875f0f5e32943ef86b70d6a209c2f18123102e09746564c4780a61f7e3fe8f250a3d1ebe0c18c4b091a04a418484870d72124c28e8767194e317c018843319511d7e1b28359194a329c2a084268e43060c0288c4b18f6014c638805d030232ac7a687611e4a145c7e98c5e8a671adc359868d019232c228bc36d195109762f28cae80a30174028825d030210c634b8cd284bb1a5402841238d721acc0e9851680a301740c082c3057e0a2c0c186b70d6a048c02891c718a9014618586b909261234243812904ba32146368c8b00a215043b384270a3631f4644851f190610c4391425d80a609742a08cdd18ee388c3b08f250a660db466b451f86ca3dc212ec05306161ae435b86b50252109c27a851b04ba1c8428f868a8e431a6c673451f8d6e123435a84910d06114212ec25d197e336c01a807f0e46334c218cfb31fdd097612e8cbf06c6334a12ec36d06ca32f2091c05d03020b0c15f828b030610c42138c4d02461adc35a825d0d06315212ec72104ba147a390c6b70d6a1a0c63b425d84ba1c843ef8e23198d1c8635b86b50ebe1d847578f251f5a01fc21780350d16330228fc6b70d6a1a0c64544318306048c02e81810a3e10c46428c4718da31fc1ac8c5d0f5e1c8262ec35900fe00c462e47af9ad2388464144318306048c02e8181086214ec66e8c5518ee33341ac8e230ec23c94299c07f006231a2218c05d03020b0c15f828b0a8e1234248844f0d6a1a12040c36d1989017616182bf0516060c2468491025206642888fc90862147c2aa85330a6e115c02e8c551966322c63b8ccd0f5e335a02ec123057e0b0c1458c91192a0b1415f820f0d6a01746368c8704c210dc6398bad0b662ea202ec0810ec21ecc02e8c6e98e72bb43328af4886304a416182bf0516060c0cc85111f921ae435b8427086213d2480c90f0cca2402218c30b05860afc1458431189631ec6388ca9194e3f2c6524431891a1244185845718e631b463f8c83191610c4130890098e70c2c626848d0922115c7e68c7718ea14b46394fcd86161ad412e890f1202199462a8ccd1982335c7e5c035086531366268c51198a0d3465e4c4d9f9631341ab8cb89f970d241b18c4e9f931ae435b848d0d6a14d4345907909e93f1e65a869519d134ee349869f196534de34a86931951060e0c1817f030e326c648869f1931109e35c86b702520c2428e84f487e7331c65f834d18a50e9621383a507e534d669a834b06aa34da69acd3506c234ea7e1c3e50b02170a52ccfc314b2162c51d4fc38b0a160c51e405d80ba10dc1994fa385b60b2411282f301521e4213ec2c104f93e5e16e849d1f2d3b36233849921893b0e2d98424899f0fc405b84ce935b0b6c4d64d1385a6160c2e144cf89621274851413b8962170a025c0d30072038439d804b1ef21d5c267813a9a17342c6898efb06c63c8a685cd0b1a420d347874d0b86920d5c6854da58a62369272ececd06923b0a20ccf4f0832372260cc4af18323f8a728ce5d069239427abc4b1098e0f048674bf797ee28bc1ef8a3a97ef0fb41f38bf6944f12bc7ab43eb87d60fc45134d678592160c6b34f97859a43146b587e70fe23dbc38e83d90d220bda7cac22b0546094a7c1c4670c76128c35583fb095a405c3f287e705123dbc20d86bd07461dda7c0c22f0bba4302794c5ed1dcf1c643f54ed1853e374a1dbc3b70f311bbe17786ee9d63155430d4e2b89920ecc8f94de78bb212f41e8415185920a7c0a84dd3902a35fa6cbc2e91d65362e2568461098935761738d6a887b12d421e495d854a4452139c05504e51fe617091208d7f0a9435f45d78bae44f23d2c03300591b5e8398e2a812b476404a45c9896e41722e1c49d1f9116962578f2909891346683835d1a3912262d28e3a88bf0b4c3604445893612644ae43b988be11944c24249953e41ac54042098dae39da0e5c0b70411041625882e9216d03a63ee89ca80e702dc8bf406980d2)))) (q (q (ReplayFast.packedGroup 6 0x54e0a984a9127d05d61e084c082a7054c4988309061e119c00c415382a624e435d84ed09be246c2ce85810e023d2a0a9c9311236218c1f389310012244c24b848106160c3413c83f507a225142d4810b8ba2109417388b8819326043ee88aa80b302dc46a403b807625d42c588a4807716042c1889c803330fc4904009801201641a78175003200ec1848185031a3a0a00cc00900b20d540ba81530612006427d86151d0d006600c815280b30c240ba830b02fe3af4004818502160324235846900b105fe1848175061605fc77b869f001105fe0ba818506160c240c68e8082eb00241a4835b063a05d40a9800906c20d240c2834509ce0c2c184830f020e3a3c3078443085a01c41dc417580120d6c1b0834902a606141a2830b031a3c6c30a83f682a7061408680090192054c004818506160c240ba8efb020e370c20a846b00b105d6185830906920d54788810702f637bc6df84131ca1054e18583091cb90326004842f06120c3c61f83b880b30c2c184898b0192267a01dc30b061200ec77b83671de500ee1aa834f1dfd00260c2830908b600241a8818d068d00260c28009031e05ec0c6845b1ce638ec01d87511ef21cac0838d4480770c240c28009031a3a140c38e0b031e39cc01d8dae80330d1427384df0c1e157a004c45b030a0c240ba834b001205fc70c4009801206e4249830908b605d41a58f090616006401381bf015e34d2004c45b0612109c0ba834b1b0a016429181891c3213e400487511ad20ccc22d83090696061421781531e1a10dc0838dec89f30c2401c8dbc8313116c1a58185061205fe0bf8e8482a70c240a984f91c9d054e3a88f7900b2148c27384f10612054c39581eb04b23c2c34586df1e1d05d6184849308b606147838f430a023a840c4817f02ea3b647168e65007a14c428881390ea23de47fa81071bf1144600c8027037206fc0578d3c884f109c27dc34507ed13e60ba8e84884f116c213861509f20d2c750442789260614184851109f6145c0bf8f0f08b60d2c69e8e2d1e8606fc21345178926187a27dc49309f514460c28f2109f7087c30f4493868a124c1fb86091e8e0c2422d834b1e1d124e30283f688b70614185845b1caa05d4746445b8616116c70e8185021a3b1c746818d1e3e041c6f88dc11c463dec6af420585da081222dc30b030a05fc74643479d2e0d1c7424427875222721a8c3511dfa0d2c795435186a20d1c7834185830a0c2418584270862124c184830b084e116c21844f986123a12249c60f1a1510c6733835706da0d8c77b4427830a10c427c860f084e124a27cc3090616342a267c4bb0929109e1858309084e0d4e1a483551a1106160c2835289270c2c1848ea288b7137c27383450abd10c626f84e7068a10c4184830b1d4a157c68e443189be139c1a2830b08620d241b0855f1a210ee61dc899f08b6262a246c30b061e3eba218c309068a137c2738d070616340c1aa855f1a11109e68183f386c234421a9c30b06120d4c6838d0f068e34521a9c30b06120fcc1a9835f1de90fce18583091dfa0d3478c41ef89620b840f7431d830a0c2c1848ef306c23c6c0c68e8a830b0614185830906390cc61b28c26863b0c74681834f1a090c761ad83491a1906161b1818480df0a8c03742bf85ca133a13cc30b061a0fd40cc427390fe000c475425d88c22612126c467133106662e683d0830b0c2c184836906ae3bca0c1c5350abd060602a80331b0d05f627e8550819310047a08dda811f19347ca408385a6160c24e86c2810300f418e405d80aa3f4a028c54304f21a0a017c051010200bc0b6816b02e204a402e851b1936324434d8c9e810300bc0b58c9480bb1ae435b830b0a890146017816b03063124017816b02e2326c0178051084e150c02e869f0d2a335a02ec02f02da05ac648405180ba00bc0b58081193e015435b86b30a36147c3918fb30ca210340284081805e05ac649405d805e05b402e869b19490176017816d04e60172029c6b70d6a014a02ec69b1951014e2a1868080a313ec1b28ffe805f00bc0be805100a6017464f40538d6e1acc029405d8d323262029c24d01910146017818502fa326a017c05d005e014c02886b90d6e1ad4094808101060c2c27a851b19b6023c2258680811f1a4466e408380ba00bc0408427190a060c66383f301061adc35a86810d0610bc12c819881030204017805d190a1ad40418541198e023c342825910460d5c669408f885e334c047803118c9020e017805d00a610c466e405d8102014c24682bf0586124409481810a22017404185550a6a155c146825d089a1ad40918331172a2e443328ce886631ad414e8bc50cce33a212fcb3b17020a6c5a5425d8252144402e8c9506ae3364091c6b30d6a1be2041c1290a2201740c0808100a601440c186b90d6e109c27a8123197200d462686b70d6a097463f8ccd01061d84792900e8247048c1a6833119420b0c15f828d0d6a097c34b8c8284bf097c487866503310cc635b86b504bb1a0408086828333207c6d241238d6e1ad463e8531024633043408683085e0964626872b1fba0cc2091cc7d01061d843d98e1f19790206017818318a60604624405d8d721adc18591de805f00bc02986b70d661a7c34d8cd50a363674328404d86161d9a024c80b1ffd00be0c185490332014c026805d005e) (ReplayFast.packedGroup 6 0x121e004916a88b7002488b4437801244e204ac00901290f460049082877f00247f243a9801240aa1c2c00920dd0de6004906c869f002436b434980123652187c0091a950c3600486d08617002427a402b801200aa184c55f0c26064217fc04306f20c9a0eec0331fe105fe35b84870d66124432985a70a3210a2099c5a71c8610a2085c113085210ac0238f3c80b30fc464b4021867e416200cc4db245e1b4a004c0210266002400c82db096214c426487e51ece046c05883850011009e16d81c8804304cc010845b03b900860998019061e0c2c00484bb089e03ac2658f670fca12c418480d90692389c29884c6801304cc184802702160084004846701b22532010c10b02fe01646be80b1004109e61648e2a83530a8c7f5410b80b2042c6be80b103520084230813280430164099801909623f8c42087c300420c2c26483dd07a906a602c8133003212c47f188410f86009c4a7846b09920fb443b410b89ce13c4340802700320164099802106160c341df810b129e11ac43b83ed09921f942e48f67099639dc12280eb0162468c276410b8cca0162013c02707ea042a013c1a902660c241878026835304cc00c80590962187c1ee84c70fca3d8c7a9865b091a04cc184830f035230fc0ee41a98032016416e81330962187c1ee84c70fca3d9c7b18f53023602c42658eeb0a4e1bfc1a2802106160bfc7918807086e1eb442289a1232a19742d5896910ee40142be81a8849b0b246ab405982660064184830f00b2270c24e8c3f049a140c7d883d080b30d3c00c82db02661acc448845b1332126413c89a708b207242f583d101ea01643f8890f0e3a34a417c88ab05921eac479427982660064010830b061a12e4884852507b505e63328fe282a71f2c3df401986120c3c0a989450d2200620a9c153094e05e20a9c1330a6209e435a84df09e20c2449081530fce3dbc25e83491f1624fc32887011236044431d8d6f1e2e0ea46a1469185d204cc24c80210616119c84081c91ad602c4075865b0cca416449445f787e2008a2fac65b1f0d154624e855089571f1c07286fe87a30084185830d098a132425583dd07a1170e1f884c88a07266485889c289db12e4462438580420c2c18684bd07b50d2e1738ec2868f119c835425d895e06220bac1750ff507ce31d845e83bb119c12e4199893a1e74230883482170c2c18480c98aba07ca01dc2c5068d00860998309061e30fc01080c90b52366c1748424804f126c24c81dc80430324257810b007616a41858021061a009c0cc886b0936174442782e70db621043e180c307a612e46c5887683330324257803b0b520f9c2e888bf05ce1b6c420874d0489032601d810b0332260406485f90bfe06641858309070a0c2c18483df1d323a0c1a58e8a819300ec0cc898101920f9c44840c982163a7c258803b0332260424d84c70fce3dbc2fb821f0191042e01d819902160fd41a7c00912b50326064904b1385042e01d85fd0bea0d3c1ee85a91dd6042a1a7d04b069d0e161c2895a88333ca426443bf9202199c33589a6868f00bc0ed41dd987e25820a9c467099100ee3488347077e140c7c584a702660d242d484ed069e137c2ce83dd06121bf420c8153059a077401d8f4b1b9a3c5420a8999095e170a0eec691068e0efc1a484ed09ce17842818f8b0222137c2ce81ab04320772281c1330d220d1c1df83490b52002427684e70bc20d3c26f859d07ba0c2c18482c5005e1bf46708cd91986333c63c8503083200ec0ed81fd191a3ea46354419927e3bac4e1434782661ad434884df09e20c2434c83bf0bbe3e2c1a484a70ca21abc7878419068d1abe3578467131e230c15f89948d5f119c43746998dca0d2438046918b52002430f891312aa0b6c34887e5026612c486989488c3f0c2c184861e8d233d8c7b3813300120c2c18683090962046c81480b107a612f430f895a8d173e4c08d461f811a0e1a302c2cd204515461668d568a8b0a64164923121f1150624e82cd135914c61ee85308a7b1274299c2cd0ca914c625e830b00420c340138d7907a10fae5fb83e507d514be1ac8d048a5b130c280c7c10fd50666280834f03310d1e1a3899489f70bbc27d419984f20c2c18684bd0b9a0f6c0cc852581620f740db451d87660bda28bc00b233d144637b88a2884f0a741544279897a09e4004891286a34674145434f893a126c4bd419986160c3425e81988563200430586d284e718fc7c44133856209cc11c81330562144437b89bd126209cc158834905ba109a099c801069e04ca0bcc6b502f10ac613989b512620d4415884a312dd0ac614f863d059a1e7441c883705621e6a288c87f003a1c042098501897a0d2227dc5cf042513e62cc90d689273dfc83f445b86120c3c61f4427897212f44cf89bd059247c48f944138dfe00721dcc22505360d56335881886a324c41878309187e262c1a889b510fe09cc06e80df05920d2425582db108e0bfc14f907f0f223d9c08d80b50166003c25e8eaf23c226f21a8c2cd216220dc38e907f053e09ca1a7c309061e129421443498d6612a47c5434792c221bc461892107ce0edc13b41178162045a199c2dd1ad506a61f8830b0612131c3f587350e3217c42a4838b00ee06a218ec3f1098d06fe3f38f6f0c81063e1f38c9683130f9c263418581d6132a0bfc65b0919)) (q (ReplayFast.packedGroup 6 0x4582462c8b91f7d230e05b81b6917321940508737104a22ec46688af0962126c416c2c900b11cde1518338802f122435980172096166439b8698902f123c1e2844c8e6f04b409782c705de0bb427784e1102e00a60508846802f04b4359812f058e0bbc17686f71f7e028400b801f854e0ce200bc4ef09d2138400b801f005213cc012884722a2239c49688c722c248441f482c9016e1cdc4164489802e009424448b1896222a616587be913f0b5447a82eb05da2202158c4a90561227647383e711bd0cbe258832e91370b248b7489785ba0b64469489591f625f433889648b6724d445a85b31281220645a885f126a349c4a0484d85921eca423c84709622194426885e90cb0f9c1f88970908f211c45a882510bd211e258884d104a233445d884711612136440885910ce211e14e881521a5209639187ef816e3e4a3afc459039106160c284508e7f0a8439f46e78f223d9c7b180c28d930a64343c2cd22221b0228ac49d09270b3414f84930f3909a624e8d4f04c73ec46c541bb81ea1fba061ce77193a40a2031c1bb054e098c134806303760a5c0958129054e04340ca82db0186200443b84a910961b4c08985730c06028437f83a705de21321dbc4670d21030e06182f70f26214c43d88871ede40ca1a8c49d098909a6031885e81870b24165889480c706ec15380628137127426e406383760d4414b812b025a018c44c8897112a227c16b84b105920bdc3df879111263d9c7b1811b0ff602c445482ef0419018e0dd829701860d44084810d025604a40ca809b05521e5438b87911ece0b2c2a48515076e018c134868f08ce1a1c70686c91b651a1e27484f30d0e1a0c371910710ee228a364c0390482039c46b80ed099509a60958129104a377c6d78e0b1c7609a412088d680c738f46f08db11d4e33ec3518269086a11ac03143b789c2005c27980250ca61b241db451589c213cc48188e721f2266c25c85150c6a195c89386a28a2b04ac88389870c7e38f48d28de08137098c400809b220e228c75c409b89d213cc3438eab01363aea131c4e1002e13cc012851481870d44270801709e6009446c88f5125a0ee449280c304c61456244865284c7441c4008e570ebe2472061c35111ea06ec46c83b9124a04ac094810d032a005c01282630186122625483b7815e044a061c92d11b21384095801f09e6009449d86530df61c0431e91070dce0bbc2ae894b116a030c2448d9284c7236427084f310ee24ec329863d04c50d4615281ba84c704b40978c9f058d06ee27484e1025604bc09491f70a2a3ccc083808d117206ec1a8829121961a04176865b049e098c423801f004a030c17682d50ee61e447b190cf11a623c405b829f1ac5098e425888d10a60b2c86782fb23e506ee0838549025606ec42c884b10ca0b5c14e82cb10f611ac7228de904d2230a0ddc1bb1136225c14e889f08d60fb4767860f1dbd06ee08381bb11f2240c44e82db08d60edc3b941bb859604ac00b8129004a0b5c14e8dd92192323c7028e3504c61e4403381bb015e34b245cc515020e04ac27484e102523ccc279812f118a23d446a88dd05de093c34189411172236246ec12b025a422246ac8f5116a217c095801f004a030c05b8d54918b217c28a8107025604bc09483510522432c176865b116a02dc6be89409187230c17b48258d4e21fc41248c39dca1a9a45fc2d31f8522e6333829b1cf922ae235906a914b1b6c2f384c69147228c476863f1321228e31e863b11c5227647c83ed120520ce473863d13611dae443863d10a500de41988370ed61c7401b82b305e9224614c82a890ff1c7483f44f9843613e243bc6b31f351a06274812b09e604bc145829105da1a02437c8dd0c7a255a435c6ff1f69218e33e880c909f02dc10448478cb604ac09786b1020222a471c91d3112515c62c785710de612047da4571857a3ed4242857080f3116c03c48458cf21aba41cc5cf0de91cfe0ab873e9047295c3338a0e903f29644e789d70b02276240bc11309521672405c3531a05201e07a829b0cd60b847be47ef88ba470a3e0c3ab08fa10723dfc2db22ce01ca088ca110f7e2ed40888fbe8f7f2e2c3df8bae82232ebc5c58a1102222ed43dfc2cd0f7d04465088baf096204445c589090f822a2c0568b9d09360f9c3d984c7036e0b243f880b7168a1c7457882a9052e002482585d70dfe176c30940098b3607540eb8009049d1f7e326915b20991f065088b8b175e0b2c3dfcb9d0f67126c1f389ac8f5f126c16d87ad8b161c823cdc4690626127c21147678eea0f5407585a91d251d862868fb68ebf119c7a74751895a1a42395c6790ce60c2a391c4b100e51c86166915c8df3119c32a46e5895e126438a86408daf0cd4038440388b20fec26180bf8806107a04fc1ab015602fc04f46d188023a42357c4bb0dd9174e2ec85d306151a6600e887a8117022c043802a8a1319347b941dd8a763ed42b4830c810314240ee8d8101011a4624c84c4878712c41e184c28cbb12f41cc85d307ad194602384db06521464369400980123e0230fc0091a6509c600482708c2700246c145978012165a05ec0090179177600492208b57002490c45318012489a292c0090bb9140e004909889eb002487644f18012372a276c00921c10586004816089cf002487a44df80123b22246c0091ca5) (q (ReplayFast.packedGroup 6 0x143c1c6447f860e0c1423f874f0231184e80991088bcf0b3483f45e18d560c1c18287770eca20ac41e83d90d1e433a2eec2cd0d560c1c18287770f2220ac83f869d07b1174e19a876688770c1c18180f508761f543a790f88b6719ac17080f50e81108e27887d31b2d10862108471084516ae0018a1e839f073c057459d800629521acc1ab0462076c44d804500550d361ac8f11069a3c9a1acc36506b23bea298c7ef00e514962cc85038dee412a27ac305060e1d92279c2eb1c1113c6238846f0cca10e2277c49d1ab21fea276c2dd059a3e5c24e82f70d2e1a746798f5289d3126c12e44e18b3201a482544df85763e72243c7990f861e447b182dd095e12744528680804b2ab41e440178b020092004c017001101e600b80788117005c045445b802e174a219c0170e55077600b81dc84e3005c1384417802e184a05ec0170179013600b804c879f005c2ee43cb802e16aa1dfc0170a610ea600b8524870b005c2814379802e13d219cc01709e10c3e00b84ec82c3005c0b0430d802e121a185c01709bd0bc600b845a850b005c1df412f802e0ea2096c017070904ae00b83788253005c3f140e7802e0c3a031c0170619016e00b830a8057005c015401f850a1b3a00bc01f09e604a41e7812d05e204241538017223a3ae46da8e0f1bc63aac20b803901cd005e178810d021204b41e7801f00c613a4270812b0252005c1e5855f068a36d47078e3f1bc63aac67e803900b610cc097875b1d290bc6096833909de005c178885289df007c095812903220ce4046812d09c213cc3298eb91d5620cc235886e879f007c0958129245a47da096c12d0d123e6a096c01f025204b403181d901420f3c09584ef021a0a940ca86030dfe1c041778017108e21ea277c01f09d2138409581290326180c79942f1803e04a473f87631b690b5624d82c91e3904be00f8063037204a467e8e0f21263a2208fc6110c0e412a014c49b03dd00962518720803f007c10e801f004a00a408f8887043224ec45387b312ed047e08f885f025e00a408f849d07e212c426387e71ede1b9c2c08916825f24d408fc029003e078c27484e109e604bc08f86b505de12320f5c3f10a81047e166849d05b6047c44689bf0962016208fc2cd05f21e447b1849d0e42137427f811f095e3c7436d8f530ac2179c293862110921e1a014c699004a1c0200fc899003e212c01284ef09c21c042ce86990052216200fc1eb1f3613bc27488991126178401286fd19ca16cc44988970dfa1a6427784e909c213cc6eb801e83d7224c12c8899004a0b5491486fd05e21a6400fc2a509de13a444985e1003e07ac3b588a3094e22e408941eb89c213cc329812b1dde39ac6cf8f5f03d60a7c45748938d6a224a178c2f1113e1ad47cd4899843e212a449c2ed1f35212e01288c71096224c44c88b5065e245a449c025118e212c45388cf1176236444948cf91b2233a45dc025118e212c87d88bb004a231c425886784ee1e447b387229097221c425885f0f5e219a463c025118d236625887be91af18f426e48c789de13a427084f310f626c44639163206225aa30fcf631ece12dc30f811891ab0fc46894877893a20d4320487399e6365a2c8c0eb0b2121b6166913305f12166096812903bd1a0624e87208c4b3d9c7b190910c3f3d6c8674025804a005c42f887b09620b6c30f886d08ce12646ab82c90672214a30fc01705b604bc8668853053e0b2415490f70f2203ac7b3861f0d0221cc87c88588c3f138420080d9021e0bfc0384025802e217c43d84b105b6009414b82a70c3e0aa442987910f320b241dc8f630f8643dc43987fb076e03ac446886d097610042528fbd085221dc7df86250dc6412a469c143238123360ac80c10421231606980570e052276118902e81cf034c073489b84363e62024c0350091220614f851c902f12ec44d448b859222021aec48b102d0d5e252850883770b840dd4179895e05e21a9c35706a50cc61ae833084fb0aec13e489b8202485a273c55b09cd15c637b857090730bbc41c42e78a1a392a162c2bd05890476173811c82c302b40b04895857644da440c299200d13c625c84f0874f0b641d3427189da09c22d5c2ed0b55139e1539168890f0bb427342c5858a121a432c4010dad0f066bf83c11b2d204e3e48fbe8a3b147426247378d660b1a373c12f02521b0c35e82d10c6a095446c461f854a2162244c6e720fd0d0e1a183d4888b3da426544419eee40b20d0c299044a06821e5c599079d0bc644082e51169005e00b8876840312bc409401785aa005c24484ef09d204ac09482f109f20bac1e5800311ce24b44dc8903003a0b2414c84b70ce23db4154899b01621e4425c8f671ec64354061848f0402092a1e5c017091204a427c88650796245c4a084b111ea24d424d90d30ce207bc7ab84250fca2494075865b0b523d9c08d80b108810f2e244812909f2219400b84b1088a131c39b87f107960ce2222c01709de13a427084f30936111444a80d90c3e100400b84e909e61a0c74847378962131c3f8871d0fca325c15482c911e2431c46b42f189120b5400b812d02520bc4462859903be028439b889b118e22d445d884d115d226e44d889d122e0f9c412489d896220943df82c91139226e473892d113626e2462c01709de13a427084f31102231446389b91a4e) (ReplayFast.packedGroup 6 0x1acc419865102e6123c2218335088e28a421d8df70dda1bdc91581b688770c0418383050b9a0eec1f58cbb0875110e180830706060c1465b87650e8e046c058828303ba359423f41dd8dbe07720b9c4430ca2162425e84a90d6612541cd839902e60cd4748808b076b10cc1c5835d8a1a142c1e441738b12110c35984bd095212541cd8fbf0ca20c040b9880d08a211341ae80ff076a1bb401586f7015a0fac1108e8282e7162422186b3097a12a424a8fbf073219e403186f702e5141e1a0807082e71acc254849507360fdc328858906020c0c1f58ef30fe60d040158dbb015a00fc0878d051d0608840b981e3031639342838efe888719442c484bd09521acc180840901f6125403884511f7e0e6419a833f076a0f140318433145237dc78180150dee166c1e48f0108863bfc2f2872b13191ac623389928a1314b41d8850910be1ac4235905712b11ac61d8852d10be0d5c284846b1f7e02843589057128d1ac625786ad060e0c1424d88690eee218435888548a13142442fc85f1f7e028423088750962259c434c301060a126c1f383ab0a02131a42fc4611349142642f80d90642219407580ff01f60404015886912fe243424d850903dd21a620084a70d6a12ec24a80990225217e23580d9220e14644ac8763a01a3efa2f3c63d0d0d14b624e86ab060e0c1425887770fca179c29684c68bcf12c4355849d060a0c1c3bb879121f9162623084671305130e233891e88771ddc7ea43b18876179c26183b08a5b21841f3891889873e5c26143b1876210ec2f384c38d5a130c24d89188763179c21d86ad076214b42c484c28a5b1ab43b1852d09851d8e434835710be12bc3b1849b08022384164907f229e1e42434c6ad108e130a42fc6ad0986126c4238357053e23822f3c43b0762179a42dc34120b1179e4ce85e70eb61f3614f892e8ecf0d5c3b3892e8eb7214c47445e78d5a12dc497875b1366179c4b6475b8eb6129c49782e9096e1b54359835711d20b243e690f720fe476c07587910b523d9c7b18e771fc61ea4058865b0732008437f80bc8f9b24bc3ad87cd0f2212dc7b18fe30cce24143f1c65b22611f3683f9201059623a407288a08eb721f4497800311d20b2425b86ad060e0c1483f8791108e1dda278c4db079110ee1d8843b09e226cc4ce89bb0eb61f344d5892f1096211c1ab885b059223a23adc92f0f9a26ac4258301060e1d6c42988e90592216c3f1898890b70b6c17b87950e2e100442c86350d4a1aa432d854f1d22254242cc4a91ee51f4e33e87d30559214e001887c90970a5c14e829f120a46fc47447cd925e0c0418386f70faa211c4008d4d131218d4482841b053a1d6e3f087cc8dfb1bdc825858f0b2a1bf2284c3e7111d13c627888330eb613c424b849b087614b448c897f0faa25cc284886911c21fbe14f85f68fab1bdc82588010b1e039c3b5c5c7108914b624d897889e31d6c21d84f1138224f43b58297053a0a7c48591bf11dd13c63ad8307060a13c44a1852d11b621842588ec5098a0ad43f490810e2e02dc45b8863101a23dc32d829b0d4a18d431f9107123d1f4e1e284568a5b2184183830509623b1415a9081016e22dc1778517126e0fc429689188f7718d43fb44f1860e0c1425884f11d891d6e1d8843b134a249c2c4876b053e1d6c472476b89621d8a3adc301060e0a5c14e88ff0456023c12989830c6a12c43b545898936259a21dc43b0b111d3e37886f50b9a1c022c4c849125e0b3416d887d000623a414f8f910f3913c6157865489870c1c18284b11d8910ee25887d48763130c21d887d076224bc16d84f10f22000c41f88e889e311bc43e830706063d9c3e789a90872232432d880d09e226ea1d8c92f12da0ec47b384b51352162446443b189520c0418287bb22960eac1d883e90ae626ac82586f70fa5162618383030f9e1d3c21c91a7137510ee2618307060a12b43ad87ef1f7e028421d891911fa0b6c2c48825117a214c262884b0fca25cc3bb82af00b1214e16d84ad087623f418383031066023c47082c909921f943f88f670f9e1c7408c81f505ee03ac32d8297208916261f889730b1214444bf484b895a0c1c18184c50fca1f3c3a781f512fe196c37b8e168fdf1d6c25684c307ce14b624d8301060a14b23adc4ad09860c04182886909361d6c296c52d1f7d1d6e24d83e5110612b43ad843b0d5a216c288888e8987130c424884b095a1fba425c4c310fa25b449786ab000612d42f38767853e23a2261c88912f226cc24d84ad07ce0c1c181884b09861f943e781f50cb6044c25387671325212e4d9849b095a0f9c18083050a59212624e84a312d9211e4198989093e25b2419c4990936257a3f7c6ab0eb51f8e31f841a8ecf126425687670d5a270426287e51ece1c8c40688d08ecf12643b347d5860a0c1c355849d0eca1f9c1a847d38b1226ea3b5c72709891d9e256875a8ec70c1c18284c50ec61f94157877684c71274131879c8ec70c1c182851d056a3b12328c4a90ca23efa3adc307060a3b12296c0a10a5a0eaa3a7c307060a1ab4259877682a70eac0a9841c8e8310d4867472b88d2254a37ec4331c2d1b9e25b87768bcf0c1c18284a3207e179a358c791240110fe2598eb30fa610fa2c4c2dd060e0c0c25986650b123aca34cc22b05461ac221fc3070606199421f450fa36e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305487d8ac48a131adc62d44ff81b600aa27ac0a10ae60e9a002c005118913760028706801f001400744d7800a1c4226ac0050e05134e0028788890f00143c5443f800a1c32207c0050e0900ee01d8b86877f0fc41f38c1087430b447e14359800a127416d8e250e4213743c884ff0af23d8c7a990290c42149c3c34351800a0b4c174849d098e10943f287e71ec63dbc867845f0d86188429384ff0af21e1a1a3c2cb0f66304a102c157040a02c47d342fd850a0d62121c47b00ce44bc121429185ba0bf47d042658e2a1e72093cd411f620eda06aca4b096203541328a4b143a049c2928a4d146e126c86983e5135a1fc4164871d13fa0aa414b829d1f8a2832132c2650522292a128c14b04a10a465278351143a0a4406a8515001627f2148c0d505220d1c1a8ca4d143a0b347e18a36868f0b9450e82cd068e046c7b381e8868f035424e8a1d146e173416682e50d5602c413b809b0a821a0432a87930c6a0f741d08e290eca398c2078a40824f09945258a1d05b6274c0938a4d0ee61e643e190d3146d0a4672f89e8824f049c52789d3143a035437b904b0ae6397c4f484f1074d09962588a4a824f049c52541e98f221f9441582f706a21a746a74127943a274c3d78a3681ab294425b83bf13d20354526902d10821f0c21f40d589a6294425b80d5149e16645258a1d079228dc24d812713fa0b2414f86551e3a08248ed846708d60f7405885a9148228ac32486430a7e09c2093c0d5149e134c2cc83c914a2287425b82e9068e121c322864b141a1f943f882711ece3d8c38e90910db20aa4075865b052e057c14840d5800a29441df89e9096e0ba43568871143a389486882cd0f221e4c7b38f63212239dc36c86db0a4e07a42da82650e1203543118a370946167c1ec84ff09ae1e7409344d3949629441df89e913a6067c50e82cb05d21dcc3c882651ece42440758a0d146e126c32a846b054a45ec515426585d21ab47b38f6304ca019a243c0e514960edc520434781ca292c5208dfb068d118e11582a11bf90f46166883b05f6459201dc1ab05d61eac48387a30076059414243bf94a20efc1e88a1c887f28dc8698a4a87a312dc17489fd05920be43c88f630db616a436c865b1ece39dc058909101d6292c3fd91a314190efe5258a51096e0efc52786b307a2293450e843f13a61eac5068a3721a61f943f88eb70fc110fe52883bf149e28741e882e90ee61e643e186ff1d9a1f1c52043d1877e293c35982e9143a0f441548773053a274c3d58a0c87a312dc17487911ece3d8c73b86db0ff602c42d4905114190efe1df8a4d143a121c71243bf800a12740f184b705d221c42f18a1d0e42137471284ff0f223d8c36c86db0c421ec204ac13f238206ac0a48f8f054e095c12782bb045a08bc289890707a202521d8c6f71b210df6176867d00190dd632d8442860f129407386ca860b10048a743038c6a3e52180c4070c6505ce2e0857080331a3c360400582e624bc0b9801913660c144dd83b1000a262422e899d10960b6c0e6401982e60ec4002898908d2254422e899d060a26ec1808303095224bc183884b066a0dd433986511d7a043400c811286eb05cc1d88005131211744ce8305137624bc42583010606114c08486511d79068604c802a800b05cc00281a084171c0400e400582e600144ce892f060a26ec43e84b5000623a4164820b0f7e2034464420b82e60c144dd83b1000a267443e800311d20ee4482892f05920a7c16d84b5077e118c4a884a70d6a077433d87bf21ee23240758f6d01620a0c714837d06ea043c216820b0366039a1dfc173000a2674253830513761ad47318c3f0a3212f41df849507320bc4482843f0c9a0ee4474443f82e624bc18289bb077e398c61f8519094e1ad425e849507320bc4482829d0c6a10fa1dfc173000a26747318c3f0a320c144dd84d30c8619341df88e907722412269c17303430ec4002899d125e26cc42484b50bb9003625e874e800b05cc497830513760c1c47482c910960b6c40b8905220e18d42538401085e10341d8800d000a042c1a282f708da1e4c3ec877b1902038c0d0443f93662124343430582e60ec425b8305136624bc42485e0860b05cc18283b1209610fc4a8846308d226744c4881301b110fe0b98345125e05cc21f875b02e60ec44c4845d133a0c14400904b0a2608e490086570f22101c8a7443f82e612dc18283b109a6135420687c710fa23a400e81510f9a0b242f18508860b05cc182850b13390c16182817305d213d44d9843f01ea2414497808f02a223a2285c173060a103425b84f513661b541d884d309aa10bc200835711d2398c3b380d9125e1bfc7df864910fa011c19382c90bc60d14284c7bf23b611b42dc87590fad0c160b9887d125e000c47492010f22211c182401982e62624474863f076211a44a884a906020c0c00c838b1df20d7432b44f58daa1aec37d430782e6214a182c307060a1ab437344f181423efa261c519071511fe04486bf010a00aa223cf8d034105ce1d885090b12142442383b10a1205cc25786ad09860b7423f84f501d620f43a387e7219e40a473b87130cb616a405883dd0887418486d443b866a1b6c36c85a90cb6184a0b9c509076205cc233899682e70ec4296850902e61ac2191c32309e23efa0b9c589095212f426182db0962) (ReplayFast.packedGroup 6 0x22c458942df89361b2a16ac03b01aa149460a849b07ce149425884c7036e02dc3f880b116561c7410d81ab0ba2084c17584271759080624c849b180907de55582d514f1068e03b84e080bf00d401d80d51792017c54b81a317c613a43f28f671ec60cbc73b9029219e2bf405885a90cce41445c341a38dee0cbc358405f8a4a2f8c27487e51ece3d8c3fd8b871cee42441229029219e02c40758afd0b52196c8d14035806a035402f841282ab02b4015405f807600d406a8c3317ba1b5402f8b2505de20342ef8155157e000c5b7829f05521e5c38c87350f261ef43b482c9181e14b405385850d1e034406685f10bda0eb40d1804f0a9616fc0fb851e82ab00ec35981ab0e6e098410c8fa480bf02dc0018b6f053e0aa43cb8735181e00f627890ac806b00f406a805f006a2f7c61d8ac105ba1dcc3cc87c309d2304201ac03b007a1bfc400904b0a2615cc06a820100be00d41f882df0b420b74275856d02aa126424d8aab180a0b2c3b987c70f221e5c5af8f630e3238ac7a986930be105563598f491e3a3d5c1ac82c905d629e43e3815485bf2b1434e8c14806b2f8c8348a97006a2f2209ac57f026a071201ac92307e2126c053858521a61f943f387eb1ece1ef414487350e320ebc1d680cd01a217c423e83951f820d9401a80b505d23d5c08c86930092137434680d3083d017e100803d00761acc06a805f1876304427487e51ec6433c16f87ab0a150b7e3108bde80bf00ec100803d05be1bfc825859300be126424d8c15180a1f1c05e8fbf16be0754147c2c9053e056c244405f81aa00ec01e820105be0efc37f904b0962131c02f87f10e3a3efc15480ad052e002202fc0d505b612c401d8059098e0b243f287f116ea3d9c38e809f1eae0464154865b01d60a5c1a3805f05d63efc14780ad046200aa16fc03d040203541df8be31792126c7ab8be30cce48345c3420181aa00ec1df82010afa2c9a100c0d500760efc01e82df0962080424d90d30fd61fc40db86ff0e321c7405b904b05522cac2b991e31ead0b7e60a90c3162500f606a83bf007903de29a838a807b035407b803d05be2b0416587b318210b7e16f80f7007a035401d84b105b6177c17786ed15560b2c69489ad1eda1e443cb847501623d9c39a811901d63efc05080d100ee043c83d9037054a2d7c0ce87f517311bb625882db0f661a7486982c90fca1fc453c8f670e3a046415480eb052e0a7454386e782ae346a16fc0f7007a035416f8ac111622c9a16fc0d509620b7c36146cb836e26b405b82cb14d11b0e55588a916250b7e24d869d036e02dc53440f7807603dc17786b303560b1c01e80d5101a177c1308fbf042e028416d80b1019a0b7c39840f7807a00ec06a80f718222c9c24d88c281ef03dc589857d89e2209207bc4b109361ecc86981b705921fc405b871d15ba0aa414b829d15da09b409f88ca807b00ec5ef80d501ee2a5c2be81e301aa1b545e484b10936029c2c290d30fce1fac3b487bd0e6a1c640e283af075a033406885ed0be205dc01e8393016a152c03f81f70b7d1ac672f8afc81ef00ec2588bdf0d6603542be81ab05de0b1c5e490d30fca3d9c35882e1170e08c4361400f81ee3abc00746c385de1acc0d582c7101a177c130821706161ade0568fbe8d630bbc163811b016220342ef8261042d15f6278857c8d3b0b2c1f8849b014e161435890d308f20ebc3e2871d0ede1a72358c2cb0fce1fc43b4871d0d3b1a3c159877284032f7c5f183f115fa08042b986ff20951a3e0538585038d1a0614b8fea8c4330444268b708bbb166c2c9805a8afb209457e454d8a9a15f42f8457985c2046a294cbe30cce2e1a285cc3b0cce2ea21acc5dd15890d1e5a08eb716e9098613f862f229906262c285ec807700ec61a8be100760624561834701a906261ac803b186a03545f0850b0356086c0c48c3d04c213a4609426189621f943f88f671ec63f5c38e84cb1fc60bac15482611755062601d8c3506b22f8428584b105b6086c0d584fb0162046c7b387e5096203540c48c128a1700ec06a8c351652304c243c7231ece1f942588189893606221acc03b01aa304c61a849b18720fc45f087b3096206dc16490d3016202dc5b987e50fe22ca438e82a9052e0d645d582eb217608ac2948c3c86b33adc61e821922f100ee06a803b06b2000c5b782db11ae128c6074359893a15e40f180d500760b3431084b105b6325c34083dd07ce15cc2438687059a127416d84b100b2142c555896306b11a1e16d82f90f223d8c7b381ab0436076c60a80c302e233c2310c03b0af203543108e5f00160b343d986238a2a2d7a310d0bb0af1184e2ac821d08fe41f22bcc03b0af22c9406a800316de0b6416687bf0bcb11bc46b45798076035416682db05f21e447b387b30e462c4a243c49d059a0efc4d6443f901a12f48108494812b10fc243403b8af203545ee809517920f9c01d8a970962178201dc3e7093a086c25884c70fca1f9c7b18f6f0f3a2d4409d8be3107600ea09dc2ef0a2d02563808bdd01aa2f7c1f88bc90b0212c409d88d505a22a5c5a88e5f17c6086404a45e1893a131c7d887dc8bbb199c54345c1843e4492169c2d3024d16d6595866718e5162660a8667173115e606a8bdd15fa2f2424e857187ce14fe258871f0e4514b61f88e7889a716e43a184d28a17)) (q (ReplayFast.packedGroup 6 0x14b41ab8c2080cb031467b80650802129c12d911b1a4a02ac067c08b0a0241ea032c0c519ee052403284b117a20f9c26387e51ece1c8c06d8b0480cb1884062814919ee0b6c153813f1f7645d4465822b0c6a05840678edd1f72144c03281df043e028404d8c45166e0fc44124161854e3eec16182bb027e232c8ba8fbf03e202ac05686ff0b2e412c042859303aa0584095853915411a1e2338c0c83470a0c0384149818a052424b8113015602b428081a304eb100436b8d24834703140a484970226028424d84990ea6188458890c304ea068c6044149818a052420084a704b6446c1e88d248ba708ac1518fba8293031431081490e2643141ee86871bee120c2e983350226004c2f680ab0a0105263f281490226120c24090d4829302ac67b80ad005614040a487e48c43031467b80da82933d9c7b18e77219e40a4058865b0b52216a06dc1ab04323e3c06d81490c411c1e08081a889d333dc7df80ab015a140401582158682114a06dc2a7043204fc0428214818b031406d849709d214b206dc697018a036a382c0a11cdd1c0e41b871d21f913fe16d84b1059201643d98c1e81b712c406d8b5917b6119c31f83b70fca1f9c3f48f671ede1c5c3918641160a2fbc2c486c3171e473414d86a909fe1bfc5f6904b0a9e166c5e2865703cf101c74840db85b612c438180db16da2b9423381e68e0712c416d80db16da119c1db87e71ede42c45bf84ff0d862df45a486e5853a17da06dc2c9053e20fc28e879908ce1f0c60683e70e250316062849701b613a620084e901b1036e06280db093612642578b5d0ea60b2490087bf0f222c447b186c31ed5031606286978802036425384e984b6441c28c8113064e0f46055825d8a021b5a062c0db04ba13a41e88467018a17ac31a80b70b123e5c57143d195b60f445ae40c585ba12bc23383b70bd60ccc2d281c90fce1fac05880b70cb616a407587bd05121edc56c905907ce0cac19a80c515ad0f461f388c284bb036c0d584e90d2e086416e84af04ba0b341e881e9024e3f5c1758b3e84bb2d945b5825d08ce1f948358fd705d62d1a34bc4e905ba12bc36184ff0dfe200482591cd0ae6166c32b84070d0e17ac26285a5039241ac05887eb0b5203ac5a28b3d20b21c640bb85f7066a2cea27fc09f09fd13a616e84af05920a7c900851d21ee1e64233846b01d61f0c2f684e9066a2fc227fc4f90d1a01142808fbf015a027c2e8859904361a5c1e484070c56233427f450181fe1402365c3f116c515fe166805881b7036c06c825b220e14642bed057064d036e72c80da8a3f0cd42f640db85d21c0c84080b701b615fc9068ad481b712bc38184c50fce3dbc1749081016e35ac06d8afb0cce1e745c286c317b1036e17487031ad6420405b84af098a1f9c0e480eb0cb616942d480b120b20cd41a0832b0fd61edc14487bd0dca147c2be809f1f7e02b406d457d95ee2be4583863f018b0c4c1b8841b018a1b2a28fc57d241a147a381cceb066a1a1c2f68483081203fc376c11302ab02ac0aa46cb88fa0eaa361c1ab05d6142434b86ff1002412c358c59b0cad1a5e2cc84f90792146c32b468d8b32226a06dc02b0812036c15d8fce8a5b1264296468789721a0486a83350fca37dc389423184621cda340c4b900e241542264621815600aa2f6c4b908a601c432d848f1afa172405887e50eea0f7438945d7893a126c61045bf95e62244571451f8ea62c0c56a8afb0a3e2be22dacbcf178e19045a6458990020f242cc86fe8aff2d3c6d68b388afb1d4c2a5d06b171907660d5821b03b114b624d8c0c8a3f19047d8825c8a1712ec41c86730cf20a14281c8d304e1140607d802a81ef03dc34144ef9492291c4fd84ef141513ae19a838a8913022c1c5409d813a03fc81a44758536337a21dc3f50875107e2338bd887af119c84043bf919638c412b435985e2427213ac723016e09d21a3c54f05bf11a431f86a885ab15ac1eb405f853e432201ac05f181e2f7406a800316de00d401d82d5157e029c16f8b252332174461b84b7053e4804104879101623d8c7f1866720a22e9a16fc2d5157e0b6c0018b6f016e0a7c86487910f263d9c3b48e77209230dc2b9850285ab000c5b782c90a4a30dc25b92010f7e1e445928f63219e199c9068ba6851f14041d641f788ce2ad20f3c0b70bd5017e02f803505aa079c16e84af0daa035414785d103ee126c55587730f223d9c7b1811b1ea602c4828858883ef0b7436a81f707ce0fb45558bf30ee61e447b18f5312ba16220fbc4af0daa131c7a487e50fe207dc7b38f630e3a132c7a982a901d6196c3408358851f12bc361849b07ce1b2a0f3c03500be0b5401d80d505be00ec06a85990792175c14786d5068e079a147c21b0936080407280e7051e2d7a1a3c5990bae174410d83c907ba0f9c1f686870c362fcc164855302562d7a0f3c5991136028410d84af1e3a131c16487e50fd61fc439a871d01a20aa403b82971d6e13840f38b4085bf12bc16f849b04022c4c07287bf05922d7a16fc4af05be0f9c58980b71afa17ac34b86dc85bf16641e482dd095e1b5478e84c705921f943f88f671ec61c747a982a9052e091456e85b50c96191430f815f04e10b5602f803505aa00ec06a82df23323054562818f89620b6c24d82cb031d0b7e16f83e7068d0b7e16f83479556) (q (ReplayFast.packedGroup 6 0x1c041fb83eb1e69008e00884bb00460d3402e840104b6113c19a80ce809f00b4090804f0f4a137202ec023069a004425d8fbf0912130c008802303fe0cb47df80ab014219441a68525095212ec0dc867d0ce619e40ee84330bba13dc1ae83c9070a146c19a8ceb07ee37dc03f87050e6a1e5c02e82a880ff00b414b82a90f2e1cd406680d1009e1e9409c87571e4a11ac03f44c38022008c0ff832d1f7e02ac328834d09760eec244c45108a610241a0815487770d3429284a90d7612ec36a81b90ce619e40ee84330bba13dc1ae8385066a0fdc1f58f2f1e5a3cac70385610a4216321c2d035089e0fdc2048488846b101c22b8341005608d4817434d81fe03ec0aa8fbe83ff004401184a90e8603fc12f8341103a07fa19ec4bb0fa50cb62c9807d07910c062338c0884bf12a41c285d9079217740ee830083ff12ec82c83db0ce619e41cc85dd082d008e00884bb0046129c12d80d9220e033c18f8113015614047de8ddb1c960cf43a14023802212ec01181ff0ea6142c19685cd02ce02746758df708d6097c3d3409d87ea0cd404e432d802233dc0ff8753004612ec2e6851700160aec15e8e17108a19cc138814b227e095405580ad02aa185c280834107ba0fd42278ceb050602c40db41ff8046004485d875309de0cb40ff81b70a8226b405b82c915c507fe0118701002242ec3a984ef065a147c14b834d0776371c14b813f22ea3eec0168edd0a1a146479d8f0506c207fa1ddc29707ee0eec261434d89761abc1a686f28a3f008c00890bb0ea613bc19687530f4d13be02884b1098e1f947b3872302c3119c57d405d88d6097a011c01100460a5c02e850b0ea613bc0b383d1096217ac26280b70fce1fc47b7871d0b7e05841ec44ef8ea60a5c0b383d103962b9c14d8ad487a3002c28b8e17069b0aec1e6405d80220d3485d805d065b0fc41f383d080bb1c042178f3507ee0cd47918345011a348402a832d0f6a1ca402e8dc8869b1c041a680230e02014414b8f3507ee0cd4261d1751f76023476e850d09850d362d380651e9d008e01188150ea62082011c0230b4e01947a78701043e3a9a011c011069a008c00585cd0a2e385c42282bb0cb619cc138814b0f760952011c5f721760f441f3802287a330744338b16869b33dc00883d10016173428b8e17108a0aec15e867304e2052c89f8255014205543b086170a320d041ee83f503c20d3485343d18e020a9c76f41618f3a0b3431d9165167d019672b8b570c762d3a028c3f107ce2f32008c06500222894028816104b6100451f84ef08d628cc1e88fbe89df0d5c502829f0592126c25884e985b614720b0c06500221d3c0b0432787ca26b20b0c06500222924512805109621a4416d87f10e3a20fc5028cf702c10046028801104b6100425486b30b121ea41cc839b01ce0cfc28080708023014432880651bf616241938a29002213a4080851e89d328a48e68421066a1a04229840701d6195c0f7835d237110862338a0a86e3119c51a4011895219143a1801101fe45b419e8087021e14d41518682864f01946fd8327218a1fc438e842109d20dc40808dfb218a1fc438e87eb0f6e0b742d285a90666196c90089fb13f2420405882a920b21a5419583350b2e0f7c90244e98cce0cca210c32700ca37ec199865b09d201421b8d20113e50c9e032832706e211ac82b8a1686e3019419382e91432126c8358d6b0fc6281a193c06505d20c9c4fa8a1b1432126c42e84af00a2162431a846720d60edc84081c90b4a35ac50387e70fd602c402b80eb0b52196c36182890f6e278482c80b906560cd450b83df062610841b880df000a2012193c06505d2286c50c849b095e014435985890c8a192c233906b076e42040e48d6b0b4a281c3f280b101d6196c2d487ab1ec627840108271205a288207bc2dd0fca20443f840759436288c32089f480a301443108074819f15bc06c407580a21bec03289a3145212c426287e70fe23dbc38e832701ee174c3864051819e13bc253825b01b2441c28c8113015614040288e43243645b4817815480a3096c2538113015614048838cf70e86191c045833d22da01d4028810e89df0194390874f0e8e13bc19a85ec8eb3119c50d8a470a2a27ea2f6c74f23f617b23a7c46714911d1e19a80650bda196c8b687a10e8517b64d18e9d01d617b2390c06509621bec4d184c50fca1f9c7b38f631ede0c9c86790910cb603ac8b687210e1a1d0e67b86ec8e43120c7f44327944a29748588a4881ef41ac50384ed1425033e06780f701b2096c8838519066a0c9a07bc0b100ca268c39080f68e5741c472191068e430cd4067c0b100ca268c06780f70c43036412d856f9e7a441a07bca29096213143f28f671b1d033e05880cf01ee0364253825b220e044c72180ab0a02114a07bc06501ee15bc32d845309df040423384ee8adf35f45128a5d0a2a281207bc5a70df61882067c0f7015602b467b80ce8a6b136429a8329071503de88d811309061204227844d0202041c08489af079a095c117856f01ed1c7e11582948e23127424c8a468e1b169c310cd891e9d165e50b89f7240228ca297c467163d0cc682983310a5e3bca0f8c3ed07ce2fe20f0c4c920c603420eac3dd071d05261f690a0827b06ac10c813c828317741e440c5815a05040f04065818a0524032849d0936) (ReplayFast.packedGroup 6 0x1c3c3fc45758ef61c240ce875a8acf433c43f8842890305cc84e90430902018a183c1730dee0c1c07385950d4604b2241c6f70ed6120a287c1730dee1d8432c867b0a1d12fe37f84be85e312943544251845619ec178812b04a1133e2e381af835e36e21b7c293208101ee1b7805500f5103e1f08f8480f7103c03d44bfa09640944004393853e12fa15ec2bb057a094c36384ce834f0e4c2d68575034e159a3b7c81905561212396d1b51a511aa62e386d28d470bc472d455fa3061e2c2af44358d5210d435147298c7a0b4443946bd8b16128c31d91350e5a1af22d0c391075514e629c81d88ad312dc356872921a902ee05280ba85ab128c3b740d38d9e3ed428985a10ad20b5205dd0911cee433c06980bb0cce003a3c5c59b0a1a1b4a1b1ceff1e560d8c68b47898b36234a118c1ab05d608c23c3cf750862202a3baccf91d0e0d8c750476f85b21eb2140c281086d1db60dd8bc68ecf28241f88b9c8c5b18b458c4765878a27922cfc49d0b3d1d8637b81730ade01e626c80788ebb0bb437a87ed0529171e32186490795143e33a82f1025a143a03cc5c700f10e7e415839f10610d660b986f706b216547da475b83b644ec369475985da145a3abc3c90b36164c1e78e5b079515060d886cc899b055c26682110b9606cc2a047519ac20e4476247478c6a353a276c2c104a512be714842a85bb147c53141e985661a3a00cc2cd05ba12bc7cb84ed03d21e4c7b18f6f00323d4a39fc2cb059229da17dc2fb22c91cf62c28bea8e530fe43bb4721859a3f0a386c5df04951c161f385e08b9708742e590e48de7174430e46eb82ae065a13ec391016216a4125411782ae411414680eb022e09f2074c0e914451b361758d988d87055c41484cc846700bc11946b985962b420ffc6f703fd1ac62c283e50d621db480546b189361f0c3c7901c8d2f33bc3fd468387ca0f9c4f6468187be0f9c4e6463387be0f9c51846318b520ebc1c8824a8a3f126c28f45c9866a123a19fc4a505fa0cfc07388588b230cac1b7416982d201c2247cf631ece12e42e49091219e123c2c8462185960b3455841f183e2385209cc4010271100e25684028217123c085433d891e0cf230dc2a722e9185e22c8750809708ec0254601801a00d22f9c2eb0e7d17b614c8fa2806f0b2c01b44038932100a242c2db21ed042e242810a8b83166436945bf859619522cbc0eb10c90bee17d87fa8b1b00344e7451d893a1472241c6f702e6120a28ec2cd0a39120e2b7812b09061b342ca812d086618ca22bc2e9066a12e47b38f630236046405880eb231e1d742d490a508ad15be09586ce8ac3126c24c8c08862b16042cf4095862e0c5404a4541817a039c2f983c88a771c744db4535971a1f74540451f8bc21f742c584790c01143e32586cc8a17153c189837282eb12bc0ba439d8fce416c3f541b5983e020c610414d873a06d2022c14d008a3efa01fc03f1f7d13de25c84911ad913be8c181d8899f45640954233835608ca204c4090911095624d825485fb1ae48e741d986ba157a0b6ca5b07ca28fa0accfdb035605b40ac81d9238205549038284803f1acc82584a9003e1772119c163058e08cc0b282fc8987114474844918d6612943d444898d6a133a156c4bb0559116e0838dd08087010c21443bf89720ab433e81e708b50eee09f83be85170eec145823304e10f561c3838d008e156c1944103820622721e9c4b907aa0f4c80983990a763772228c1330855113e163840918821142204c4910c620b1a1e8c49d09362c621e2c3f107ce2c5a1ddc5590b810e161b683611a090cc63918b0084bf119c5eb425587ca0d2a11ac0a120c908562338bda83ff12ec82141dd88d628ca0dcc335206906b629b84528303119c28e414b85361a9209cc483080e1b3c3588fb48243086c8bc407f8b9a12e441c86730cf209c4142807e810f11ac50b407f843e156430d4023894a0e64073842a80230b6441f400d8d2e0044011810105da19f400684a9027208543764061854e437a02ec2db107d008e008802309760174292850b0b9a01fc030800b0a2e0f4470b884505760a5c32d867304e2052c12a86350c2e0f7440484c880c31c442588061098901fe04e8a2880c31c443f387f11ede1c7403a82db00c220fc50140619b120f6202ec05d00c201fc36b84830e86021c83d407f804637ec075807f08420dc40f783e508ce2912030c05d066a004425d80610dae114c24181210ca20cb40ee8fbf086602ac1ae83848243008c02e801100c21b5c204833508a631040908dfb07ba101c24783450d6a06e438084b1098e1f9c7b78075036e02c412586eb08b60b1c27b81ad0116050c3ac8f231a42060471741218dae101c19a84530d6a374481a86eb08b60b1c6c6850e80c3008c1a6875900fd01760088023097628a403f806107ee0484339867900ba12a412f85dd0e86105c1a08f60824300441fb84bb101a0174254825f1f7e1d0c84f83410e7901760118a2900b901861fb8023145201fc00883eb00c20484328832d1f7e02ac1dd4061802220340118a29097637ec1f58121095219441968fbf015602b411a813900560d0422b848f0eba379c0588dd700c20d741988e10827312ec2048d3908ae40bc1e2880282431c042d38d891e7d01fe008802301d60d3438890bb03920b6c17289e080bb)))) (q (q (ReplayFast.packedGroup 6 0x119c55d431588ce2af216ec49d093230b2114c8bf1445089e1f8853e831318dc1fe8661044e08a2069c15d006a003411080d30b461c0475a881f016e35d40098df322361d4c18a853e81a7003425483571f7e02848bb80d305ca12c400688251bf6131c3f387eb0fe21ef438c871d03120b743b9869913ae0d2c4ed41899442272c50c85850c62062218ac4b100e60fc47b387910fca0c5469483b715710c561db8bd685bb131c64b87f105961c7421389c88517011c0f5c0af013235da069c3dd07d612e419a83d301a505760058ad5001627740f58a5f0c02118425882db05ba2b8c24e82cd024e3e5c28e81c900b22b6c5728297053a03ac57084a7097a2b4c2e6811305da3c4c37a81550cf6057414542dd801627740f58a5f0c02118416d88ad09522b6424d83e70bd607246c5875b016a02cc07780f50fce1fac5728ad30e6a12f429282ed0d522b8416e8adb061b1d5c36384ce85bb149414484a907f613c4068803109ba0d142a7855f07ee3caa018c317006210720f5c00b15aa002c16587b315b10796341876483af12e4187809c836b18d404a841a80430b6c239400b804206d400581d708c20b6c0f28035220e18d404d41e588c212c416681270d7618044f38a670e0643ec31641d7804212c416d849d0032131428e87e7052e0a747b78d4f0c6a094c7cf82bb0a2e2bd2005c021001611840b08af92236278430080a107ce0b72005c021036a12c435d849d098a1f9c7b787e51ec63d9c0eb81e50c6a193c22f8a630c02365c87c8b0515ce002c18641e5a20e3e546a8803a83af1aec0f28afb0c0227843b58af8836b008435d849d03ae11842358467006a18040f58b01163e27b45868a6d00321c0c0d090fb036907ae11086bb0e020c540b081eb13cd0c5635d910701b218d47208eb50b06298c16d809a83af12740eb85331601075e258849d098a1f9c7b781d705463e7c31a8d4f1ade160457c41d78962127426287e71ede020c3f28f670d76075c30090f915ce0c5457441d789621c543c589c482bf0fc41e0402183ae00840af846108d6119c5948b0f1642068482b8b36834312ec35a840119ee129c88d8c3f001a006c24a83210341057e136835702c2120c1ab846716463924233835708d62c24258800d02be299c09fcf490f220f7422b402183ae008409f8b0316520b6c1fc8b3707a21d6a1fcc42b08e216cc1fc442b85b6072407a83f98eb22bca09fc13f093611c401a85b31c92023c574415f9a52299a09fc15f08560b6c0e480350eb603d457a82a3011e398409f83f88857057c16d81c90f0a143c292803501ea14aa0afcafd02be1f946c5849b15f1057e7b38f6321f2365c573850f160900860eb8021160600344f78a6f05961ecc58c402180420b6c241835719ee12a47df800d07f210ac295822b05463e5485586451c92053625884c50b4a1f942d4861f02ba057c015812d029a105a295ca610f1e2baa215ce4920d50fe6538878f16450086241835709622bec5828499076e0ba48358d6b0b4a42040e487e515ce196c2d480eb0546187c1519001045602c41298e610c8a008415e817102d604b430c41d78a5e075c136c4610069075e29781d70e022ca45998b0313de0fc42fb83c1052e0a7459b8af30a560c320ebc4b1006a075c58082db04da13140e487f101ea1c740888d29045646cc536426d88e212642d98b1f011e04420ebc26d006a12a434e81d70ea219343ef82970bee10ac4ef83f90b651d4616d80351c921d6c3a841d79f7e12a41518e61039e075c4354751806a009c07a82db0962277c57a8aeb00b20fec8d982af097a1d4234ec69d011e1e2c4f289df09361e8e1f2879c8f1717dc2e1829d0fe21c743c5469d85b6392434e86550eb606ec1658a61039e29c23d0c5c307670ecc694426d806a27841f883c11afe2c143f28f6721f22b9c0e7c2a304563efc136824f2156025c0e7452f885e12c42978b331632434c3f8871d0c021e8a297c3570a5e1e8437f800d04423aaa3d0c3570f4214be297800d08ce1a7657d89e716221a7453347a186ae1a642588e49098a1fc438e800d0f160b8484081c900ae03b43d08b010ee629b23d0c7f10e3a109c3f587350fce1ef43b488b315f627845318af900a2029c0598585081e0714068803309b91c56581849d0e2a1e823d1cb031a5229ba3d0cb010106298a3c5c78b15cd1e7607a81ee83cb12c40f2478f8596126432a478b9a5229820f2cafb1606079409346cb89b23f421ddc3e70d95074e3e382a703a60eea3c2c6f70f8d1de60a38bd28a531994294475b88c21d6a0e9c64d209a074c12b45358a6a2e0a3b5c3e71f051a5e14e869683830b2c0e0476188c2355a3adc6651ad51c3e235846717f91ae616686b88e13116460644d1906a0c52033c225059e1e4c033877b241506f640387852449019e35587910f26019c7b781bc81f303e48fa438589a20d6e1ad838506c50d6e1ad836706d23422268c4d11a291c1e1498eee8cb3166c32483c88a870b24333920b0ef23f8a240c4a50c861702183c271061e3ac2108c4810a86084203cc6f702e601e4183457b85d23d9c7b18e77212202c407590510af61962361c65b0e0d1aa63678fb50a260c320e1c19f136e42340e146a3808a066a155c2ab1031196617586c2808b12a480880448b5b0c4c75f443d887a) (ReplayFast.packedGroup 6 0xe1c5cb829d011a1ba4242415f859612c402c8a29011a043c0758485053a108202cc2cb05b612c402c87b30601053615381cf029a16340468651021e03ac199814d02be07da0d4c04d09620fcc0d4804d004e073c0368ceb0a660a9c046810f0ca23964075815f83de0f748db404d804e145c02682dd02be009c0e780350b7e12643968a0b0f420442026c2dd05b6057c01384b1009a193c26281c90fce3dbc0758035054e03d43738c06809b0b740af80270952073c01a804d0932156c542404d85b612c426285eb03921f9405880f5150a272408883fb00b20abc2ef84bd101a1ddc88f84e3072201341ed42dd85ba0d2c0af80271f7e028401a81cf073a12642f9439d896213143f28f6721f21f3c5038111170a0fc41fd85df097a203432d81f506562e0c2c2839c8697057c01383398a2e085601a855b039e2a020afc027042a057c34c85bf0932126c2b08dfb0dca2e5a0afc215004e12ec34c82ef0962057c3278701098a328c37887e70fd2175432d8f6f0e2e10cc19c8635054e051c12b433987b22a3414e86a482bf0854013815f0667126424d8aa882bf3efc05084a90d3212c426285eb0fce02c43de83330222272454183f102bd0cce25884c50fe21c742134215842a0b7628b8026842b08540138699096212a47df80a11cb20a9c26287e70f7a0b740888a07170601442c29065075e09f613e841885bb12c472c84c50fce1ef4170908101620b745108bcd00a2057e2ef815f10190b7672c82e1210202c425884c50fce1ef416e831594320f942c283af07221c3216ec2e1039203ac02891bb03c108560138517004e1a6425884a91f7e02844e58a81152a3964549805105c2405c84087e70162177c40687bd02bf092c33c839107320ebc2b98416804f009c09b803308c6057c16582150932126c17d8b96842b0ba425882fb02220164210415f804e04dc231815e8353097c20f88d505a5057e1538ceb0a66023408780eb0cce3a7209bc0330e1e0a9c046810f042a020e07584451a5100ce0fb814d054e023408783f301d60404265858d0e9a21043fd8314804f04dc0138033010606a42df849d09320f44231834a8067009c09b84a91f7e21ac05080350ae600cc19c85bf08c619c424c811102be282a019c035047200cc23186710209009e09b8621006a0b6c01384630ce22a1424c85fc826f0ccc09b80830b7e13f416e41a98b7e127424c8c30810712c46d584c50fca1f9c7b38f631ede18dc1748d6b2122196c07581a90a96020c41d81108c6f2fb40418bee826f0ccc09b82cb0672118c2df84fd05f6044227ecd290f321f0c2e18dfa867316fc24c8a490f4230ba09bc2390dfe200432284a910d6144c2b98fbf014200cc72c82e9096213142d28137210100ce2588bdb144a2fb434883f10fce1fac83281e10ed21c6405a81c50be213f4019854f158d0cce25883390c5a18c432783330d8618da327c49d09322aea31bc4b10c6214f41354631957a2b4435c81268c5b2a7c6d582e904921b0c6b54339895221ac37f88010c6a144c3228621004e118c19c84990d2e2a1219cc2db096213142f585a5026f1f9405885a9091e04dc19c4027854e2af456789db093217dc013829d01d62a3c11590ca8c432a7c54a8463093209220fbc46103ed17f63ad8a8e8beb2a7c54b821185d21d6a0d9c5cf0dee0844377412b9ec63d9c7eb80c30366056c09584ec80df0bac03745f38ab62e121e6c2a30456072407583cd1fd501be0ab806e869308ac2f98349219517161ee81ee8b23118401d414d88ce05322c6c4671509160e25882d28abf12c424e84c50fca1f9c7b18f6f08be14a628b8a811eb22a7a082cb85171e126429481048ab70b8407a85b308e20722299c467170914be07a84848a570364023851d90ca033a28bc13b2175015602a8d7b1d950b4e1698a2289a3087427d44cf8932185c1fd872688e71b3c30486d28863119c5e343f388ce2a521bcc5a51ad6420441781c883e72a7c0f98bda86a7059438f434981d617d2109cf750f0e10c41a983f2841b172c22b820d042617141a4864f06f1116e30485fd082e06cc109445785821de416242a18542464a215c5570ab6016a20ec3e509a10d2e618867117490b565da83f114250ae624d875a84d70d2c8358a8c83af119c523414d88d62a8a069c67303cd006601a814d02ba034c00c8601057209ac2009107094e446c327864703ae3492135c49b0ae209ac32a87d108ce0b5452342b9893615c4258848306ae19447df9177057228a426287e50fd61fc43db871d136e274434089db139a3064247881506261a542c84019829a057400c80d2870f119c2358bf0803312c4300838708020d5c253911b0c4234943df81a1134628f400c8a3e870f12c41c386210f7e0ff651e812714690e1e25886511f7e02848bb82b907fa0e1c24c8dfb11522aa21feca291bee20921c3c1cb0b7e163215cc33507ea116c1c3414d829a05741ab82870802441c2538601223618d40508d2503420fe42b88a230572272a1fcd05717a105360ae80d31cb205341fc85710c0212c4169c9cb05a6286a0a6ce5907f205345ec8467065f072c511414d99ee120c006814d08ce286c1978a94829b3efc25482e5039628948358a0704560a8c7cf90ab0c8a05321fcce59178e119c0e58a1887a3127424c8c228697)) (q (ReplayFast.packedGroup 6 0x27e214aca3f04eb126c6c5426d88c22202135cba103822d9a12bc467180908be1a2854f09de0b7c11d8e2c845315942dc8397101d085615286ea837f06fc30b420d96a2041459c41f796b22d2c4558b3883e72d3c5ac82e907ad078e17482e5160907760ee888083030a7c0c04021859200820eacf671ec61d0484841c1853214ba0dcc2ed0529039e2528321085a10a407383370505008e200802309210666256819917dd06ce53f817914e9068623087ee82eb2d5c2da87dd14e9057e33e82a52089051e1fa81b8828b2f140ba8b80826f405c77385f0804f08e4013801908c2051411c8137004e00640058147093a126c88d80a11562057c1518e61026205bc143415f895a10bc04182cb020a1efc5094147828a08e4013800b05ca006425681cb098a07243f387f101ea3dbc38e8147136e288c503830308bd051e4e489cb13b21d1c7ca4145826e41342b98239011e009c00c800b223602840a3849b08c205120a3c1372236028482685730472009c00c800b028e0e9c082808f1705051e09b8239004e0064082808f1505051617284ad039613140e487e701ea1da45039049139104de0a28239004e0064256842f0016051c2c88136828f193c6d588a90e2104de11c80270016006409b82a30456051425684c503961fc4169871d04a626dc31a826913b1051611c8027003212b4217800b028a07dc4f188a900d9051611c80270032002c09b82a3028a12640a38fbf1cc20284098816f1436057c41283f10a1e2f5a0b7c9b7211a07020afca1b17b6053605b8748828f0ccc0a2c239004e002c00c813705ca12b426281cb0fe21c740a289b70eb6073c51241458472009c00c800b039e051209bc4ad026e12640a38105141622a45c24147820a2a1209bc2e5095a072426281cb026e03d43f8853b140d0516172842f03ee072c3ad89da826f0b9421781f70396072407a89c881ef1184609408397c204145c6406f9502041454b402780de01a40418035004e362c24e849b009b11842ad8b9e804f04dc16d8083006a009c034804d043a0a9c03784b10fca1f9c3f88f671ede1c7487c811b0162172c07b84d10d0a0dec10682bb04a618d46a78d29151904de041803500d201bc09b814508e212745c6826d0b6505166c58034826f020c01a806900de1f943f38f671ede43e429a4083804e446c03484a7009a087420080d9220e011c0578df31a4a06c42e584fb23ca3a42026c06f004e01a40a3804d026e020c01a8d8b093a1cb416a8d7e8107020c0a24137804e01bc0348147009a12c409b882b029a00d46c5849d020a2a320a6d1070c6a353c56690d315610136258814d009a00d46c58461093a156c5c6414d953a272c54d849d0639051e3f287f10e3a04dc69487e5026e009c037804d006a145c0af404da236129c20082871a4a068402641379ec63d9c013806900de12c409b82db099603ac0a2803521f2044454689c9093a15fa0a2d11b094e09d209bc06900de14a2034c2a700d204ae0178e60820b11842ad40f788ae191c276406f804e19341538ea9219a095c27682bb045e08b40a383a906161d52034c2a704561afc2a08ff9235200aa019cb8f05c219c407a875f17b5009e0348035004e00cc24d8499092e1d4c230855b172e0d642318c0c806700cc034806f01870b2c136865480df009c0348035096201b426287e51ece1f3c87c813b00da0a9c082846306922f6a034c0330186009c07b8499093a01bc1658069174a0bec28b8c3080d30a9c16d84b11a521e447b384cb00d2046a07bc027043a0a9c01980c305960b6c258814501ee04dc51481d707fa1574273808d0bc204ac19481d4826f0a9c1658c9707ba37dc2ae84e7011a04ac89640f7828a01bc01980c30596009c0ff8651026e05342108a2901ee157404681d50e2505367a483dd1bee15748894145806616fc061412b828a47e2061c033004e12c406182d3027601bc6d5802702561bec013821d0de633aa095c6fb043a178c25881e3098a1f9c7b785d10c3a04ac2a587dd0962052448a8350825707cc5f740c3804e01bc72c81ff054e04ac2998b8f05d2030a095c2a7025633ac2ae808d0ca2043c1c780eb0b8904ae17082a701870724840806981d602c42e5816f095208742e888cd00d20af401f845b069d00ce01980350186193c25881f7098a1f943f38f671ede43e409582db079a301a095c03303ee00d419c814c8067030c09585170c9e12c40198631098a118c3f3826b1ede0b3407b8c068257030c54a8a9d07e618b431d86990abd030e01380c3006a07dc095833305b608742f581c9016203ac07a81b3054217f2095c2150299030e199802703fe00cc310806f096213142f587e50162172c0b780c3043a0a9c547812b0ba20af2061c4b1004e07fc01984c50fca3d8c06187fb1565030e01381ff018505be254904b0b1e15ba061c651004e00cc31082db039203ac25884c50fca0874153810f011a030c1148abc81873d8c7b382a70256030c15d816f049d08a6553829d0b5906a654d8a8115261e8c54b415f89621f943f38f671ede43e431b8463171a281c46a8110829b2a7c338846315010136258804d143208a4510404d8962014426387e50fce3d9c7b18f6f0c6e0ba484886db144e115473b4027804e145c0d4804d004e073c153814d059612c40af84990936) (q (ReplayFast.packedGroup 6 0x114027812521f2365c0db857103ae0776254829483af00cc4ae8b04836f281c2888a24824b009c0108149008a013c1a28e59096213143f587190e6a1f9c3de812514362f5c05383e70b0a0eb42a680d1019a04de05a8048824b009c0108e590292011402783450d6612fc25484b1098a1fa438b87e705121ef43f287cf1ece00d41fd81b7014e0f9c09b82cf0c7e09cc26780df01ba3efc00a80a3066224cc09283a31d8a0ad488280b3016a203426b865b0f6a07563508fd903e904961d78391087d028e1f380a7098a1fac39a87e70ed2161434780d1019a028c09280b509b904de2b883e7014e13143f5873516aa08340ae858501a204dc03b8070836f12a43598e59004e27d451082cf0b0a0f9427883af0d623efc1c889e1002a10fa027c6510952396425884c50fce0a243f28f631ece00d487c804f1b2e075c0ea8a1b170a2f6c2b881b683af285c5c08bc50ae20d6457b41d5830a0c4c5ac86f71e1d013e3288e59098a1fac38c83eb07ee334477e804f177a2f5c2c291c8809f13143f587350fce0a241fd83131d8a285c5a5839509e209cc06880cd01ba013a0a4c0211cb2009c50c8bc7037a12c40e583b715f21f947b181d50292075c0ff815317a1075e0108027037a075450c814909622f1c1db87eb0e6a39640e58af90ca212fc02884f114320344066807701620cd42ef880d04960e2c3398399085505262588bc7076e1fa438b87eb0e321f947b38e5903962be40138bbb0292075c2f181ff17a20ba42128a271cee198c05984b9045215a20ebcbc7169a18fc5e684bf0a9e12ec17786a121ce17ba0eac4b1178e0edc3f487170fd61cd43f382890ed21f947b18e591432072c57c8027008a12a45a6863f122a00d43b682731b2e133c5c180df01ba2f441768fbf06b202845e68051019a04d405980b509aa12f43cf822f063506f61438b4d179e12c4132409b81362f045a5858507ca18fc8e241b786b22bea0d9c65b2079049e2d18701024e3d2a0c7c63f053606f20c2c63f0f19054e174843a824f162c39e40c387ca0a3c86940718a920852019c03317c5016604682148043009c02c802100e2049a010c4b100b2126c0618185006a054c01084c7098a0f9c34087d11392040443241538592054a0c2c2c90303126c0b9c2db0341030e24d82db0962016401389c707ce15c426381b702ba1f943f880b11ece3d8c38e84cb01d6030c01a842714e6218c15281570c3e29fa061c059004e04140d98a730bbe0a940ab84df219501c616d84b100b2009c4e7873f14ee030c3df829f107e2994242879901d61f0c0b9803508020cfc038417382a2118455985c323322aba0a9c49b05b612c414c8891090a1e443cc80eb1ece1f0c08d84c701620f746e88680827f07540fd412794ee145455840c3804e1cfc53b8aa9093205ca02cc0c300b2126c258818f024e16fc69487910f261e647b38f6f0f86132c3ee84c701d6075c4328632824f01640c7849b05960c9c0618027024e16fc09f86fd0962016424d80c3031e009c09382cb0b7e34a43cc87c3098e0f7416d87911ece046c05884cb01d63d8c14f815323b63d4c2d4837482a70774432874e827f12c414f817308d612145228597145d049e0c7849b05960c9c2588a01024e1e443cc8f670f86132c26383b701d60f7c4fd886513ed049e16d82cb136e45940ae89f303fe25740ab8a0513ee11ac1bc409b89360f7c189846501361f9c260847908ee054a04dc7bd05121f0202cc0c3004e016425882db024e441c06c86351c86026c1658b65053e48542424127804e016425882cb0ea6049c2df8467027d05ce16d84b1030104fe28a8c0a824f2d940938b5c80b3030c359805901b20a2c7df405985b612c406182cb004e0164136813f093237ec41f87bf0f2239240ff852d091e0cd41c38bf107da09e209fc02705b60b2c2df813f0d0e12ec0b986f7209620042ca82f90cae10cc3c886291ece061209fc387096204fc69440598962030c1658027097e09b402c85611bf60a7c3df8f6d0bee121472480b1070e03ac2ef8335034501662df805906e109b61658b5d09321be212bc0af013213da100c44724250686256826c8187068424d80c28343009c0d082af03420b2c01384ad04020b6c12b851504d728f43df8b1884af12b41658b65093a1d82100c1a1040209ac01390bb0b9e095c25684a7053e374c36e83dd01622034714845084af0b2c5b2849d04ad0686100826b0596009c7df8035014212b416e82db22ee0be43c887991ece1f0c87c81a100f20af20d0c4ad05960b540d082e10f7e0f146bf42e193ca3b441d383dd0ae6197417842dd84d64664013826b040200d425382d5059612b40e081a1053e3b4436e83dd016219742ef85c7095d068650481a117390b565b189f908c21e8215ecae90f7e2822100c20100690abe3118c12840308043a982ae840300d4100849b055f0b2c12b429582e61bdc400906700c6385a12bc4610ca9080616d84b104d60b2c013829504022d7c12b8880852b0b6c25882cb004e118414a8d571c921efc6fd429588c212a42df849916ba041414f8b9706b230242fb8dfa84d712c414a803505b634a43c88f631d66009c16d8d290f223d9c08d80b10f321f0c16587b30f7e09ac58d84610b86307c153c5d120a10a56013803507660a5413a82a182a2) (ReplayFast.packedGroup 6 0x496152815721960a3402081010f71045e1de854681d3086c7d240c98a0240bc01540c385b20682051c4b105b60e4a04dc2a305da026c800409d88c214f2032c4a5061a1aa2018c54f062601c4018806481370f3c0d7825081171164267407989461072018c49f006101c6234807880a7014c038408785b6078a041c15d15bd006611c80188103129c395407b8972027203cc3e10a1501c6160826080df0414509406580f60dca02cd07d0366045a016cd971409008611b848c801f009c010800f152629d424d84b100ca272c1f384c70fce1ef47b79033153a016454b8461005901667df80a10936028a016c065001e00840138a7509622a4c4e583e70936131c3f38f6f20662a7402287e90e2e15c453185f500de0bb403c802d101a196c02c86a10d4e08fc11e8da280b3152402c402d95362a441fb854f005a12f440684ef0cb6371412086a080cb008400784b11526126c0138a75152a0fcc032807113960f9c2b8887714c62a740ff8a9f04920ba40ab837880e30194010800f07e62a542588a930936009c53a8a9707f6063c5408071153a12a44e585710bea0d6453140718c7e126c3559033073e21da032c021004e003c53a8a950c7e0fcc2588a9309362a6c1f2901710ee1fa454e8717097e272c2b88a6300ca2034431865b02962a02032c00f00422a4c24d8a950962009c53a83f315360f9443b8a9d202e1f9c14489cb0ae2298c25f804509521acc3f487170c7e2a5c0d4818515223efc00a84bd101a196c81086a1092a15241cd808b0429003e013800f00ca12c4038849b0102029c1f384c70fce1ef4230809b006902060138021001e01940388081094e021c23080350802130c3ea90571449020624d84b108c200d488380d902fe0c4404080a707ce131c3f387bd01050206510858507ca344c06184f1144501c6032800f094e0084013846108d600d45dd910708020364190817f00e22f3426187d507f101c650c84b111aa2f3c0f58fbe80cb003c01380650936020405383e709921f9c3de80710137441c06c817f0622020e1d583911aed01c60388065093602042b884b107ce13243f28f631ece029c28f800f0042009c01a81051b2e026c5818b57010606642e782ef23120bbc152821d0409026e04d80790dee397c573409b808a2e3c5828fbf054a08740ab84cd1e420642038c00f081a0194040809b07ce13243f387bd014e147c24d802117d601c4051c0d9062216842484071801e00840328081014e0f9c28f840d01362fac7df8027008a13243f28f6706623d8c01a81051b2e2e2c03880a3101a0a94046810f042a0d7414040a385da006c25e85df101a13bc33d82151e42013a04dc3e709921fac38c87e70f7a029c2c283ad20ca07842a68177026d01c65f6807116b10206032849b001e008401389f509620b3c26287e50fce3d8c7b780e91f7e02840408a21013600d43ea83051449026e0828d97036d020624d84b1098a1fac38c87e70f7a1da43f287cf1ece16141f286b101860ebc4f0831108fa0e5406c803507822894406865b087205dc20c81c70e5e0acc08d4071893612c426287eb0e321f9c3b482cf07ce029c2c2868f018607142f881e105660d9404081c880cb003c0108027037a3efc0328071006a441c06c87d50c92011c2be8bd080e328640828b8300f22f4417483c10cca1d6c1ee8d7d084602c405b832b1ab62be2032c00f004e00840de8fbf003602840228a19094e0144264906503c21f94058807700ca441c200833f09720bf41828649089a10cc5e840659432014426487e90e2e1f947b180a1104a2be401a81051b2e2e0c5e885df101a196c33d804f00ca18d4731842d1c520a0c18f85ba80cb01c4350404f87ee0d0a007c021004e3964007806d19d60d14258843108ce286c5a783e70ae21c142638161083e1f943f387eb1ec61da439a806504be07fc027406587ce029c0eb400f804239640138149001e160c2d38065024e029c1f3851f0ae22c0c10e8ea6809f054c5ed400f8292009c0108e59009e194404d842f0962003c19a83f50191003e26287e70fca3d9c051800f0ae2077457d8bdb043a41ac2bd8b84801f0f9c053828903ba049431f80dd0d8a0c5c1898911028a2f1412c90911cee02cc05a800e824b15c40fb8b5902ba07cc17485a5016216a482840a393ea286c50b863f07be0c4c27886c48137009c022804f0292008472c84bf096213143f387eb0ed21ef439a809b068a049405383e702ea028c5eb81d78b0a030c06880cd026a04da051c027004212c426287e70f7a1fac39a8175059e0f9c05387e90e2e0a243f28f670c7e1b1418b80dd01460cc4431880d08ea044206ec63f07fe0374801417587ce029c5aa8585075e09f406641259cb212c426287e70f7a1f947b389f514420b3c7df80a10d62278418a8863016215e4503409b9cb212c426287e90e2e1fac38c87e705120fac1fb802d024a026c5de8bd70b0a05da04dc0a7096213143f382890f7a026c01c8175059e18fc06e86c50626028c5e04175814e2d545a58585226904964fa8a1b142e288431f854f0f3608ec16f404f8292008472c8027006a12c426287e705123dbc3ee804f05a601940ba8bd907ce15c4267840301060b3c06e818516060c5c5e180a312ba2faa027c0211cb212c426287e51ec63d9c01a8149004e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c430b83fb08b21f9c7629081039235742d282891ede02442b2805701de19bc336802900aa14f451e8885009a284a02aca19140e2174026c1b51f2900a638880750a7a19541648a02804f052c01d8711004a29244f88a5d037e185c22c82e5140a1f9c0e48f6f01ea28547ca8747144900664fd8a4902a2286a002c14b006a12a40058025001e17040438635000a00640a68e490eb5006601280871bf61d6a002c14b096200942968c25098a1fc438e800503960272002c4b1004a14b40a58c25098a1fc438e8035010e07240779081149228fc512888b13e2022c05f805d01720c5c002873b01c1002e02a800b00320b9401380290e46121c3a688411d6600c60128c1e8053009c02a8019004a296c00582e5057228ea013c0550016009c8618030804f002c00c84b1004e00a433882551f4221043e1804d1346362a026c08f141100a60138019096200940148a5d004a28fc7e182cd009900a6012808f142a28fc0b680f50051009e00c800b0962009c12a8fa110821f0c30b8a34804f00945248025003211642588a3f004e297403c804c804f009400c849900160b9422c81c901ea28541518027004a12a473091ab10d5026e17486ad0962126422c83fb1ad642042d28ec50cde02cc114405580aa026c0f2814b01f204441e08b128223052c08880348237126c17484b10499044624d821081f3009458d8b35093605742588025010e20b4582409d82ba009402e8b048137052c05b84870062430c6be8665182100c6391874b0e6a02dc2438025183e089c1f8852d00620332037c49d004a098c3ad8a0480ab052c06a8025010e0134036849b0eb601544f8406d854228fa02ac14b01aa00946c5875b0fe2281438e8010809b00945128a21143209544f0402580da009409d805502ba027416c806d004e180425684610aa2026c03680270c0201540ae806f01f2121c026406f80da009c300809b00de03e603680250a4a009a04ec09d093a026c02a815d00da009c300846103960414503409d80aa057403680270c0200942928148813701b43ac802480db01b40078025001a014e0298ab680db01540ae800f0c0201b404d809d090e219c5b2409d801e01540ae860100da027404dc05513ea0a1c090406d8a4a009603680250a2e01b401380250d6a0bbc8a48ab7001a1adc18580f680db026c007806d004a052c32c8ab7101a019431784e30bb6016a036c025156e052c01a806d00aa04dc230814b0bd602c407bc80d0bbe049a036c06d013742ec012406d80aa2d54012805513ea0fc40a58b5101f2003a012c05500da009404d409d813a280a04dc00f0c02003404d8d8b093612744d180f70b86307204dc15d001e180404d87e50fe23d9c38e89a921f209dc2e98a128137026c24d849d16c9026e6c5809b0fce089c7b789f90c0a280a04dc121140100960368055001e1804012849b01362d8c2b0808f020a044204dc15d001e180416c809b02361c8c1f88f670fca35fa08dc49b1bf6023c0828a088137126c25889f9026e02dc1f8868b0063028488d402580aa05740078601096201b416c8d8b0fca3d9c4d490f9023203ac0128a0101362842012c05502ba0b6425887e51ece046c05c800f0c02046407790f913521fc438e87eb0e321edc3f38289004a1fc438e82a9052e0b6425887e51ece046c05c8601023203bc87c89a90fd61edc3f38289039e1f7c2108a091416215c1f283fb006205cc31a861a804b0aa402a800f0c0221444fc89f307ca118403289fb07f600c40b986350d360092036c05502ba003c300806d050e05246c581550fca3d9c300805502ba0afc87c89f50ba6281a0a4c2870291048623081ca80db01b402a815d001e180409080511afe466c3f2406d80aa0574007814b0c0239640368055020a072c4fa81cf140d02fe30b83fb08b202fa0aaca211602014429f40fd829600d430b84c714360f9c5e340a38bbe482202ac00f01fa052c01a805501460554230829f0bee12a41d8810500ca04420aac0a301fa01540a5803505920b6c08281a10936019450440fd801e052c01a8461095a015414f82c9014612a41d880590bee1584274405988c212b414f82c91bf613a202ac00f00aa028c02c814b006a12a41d880511afe1f940828f67096201cc07e80f988c203e207ec06515cd015600780a300b212a41d88051029600d4230805501f32adc40685df024e02c411a8fbe80ab396423081cb020a12a41d880511b161fa438b87e705121f943e78af915ce2bec176863f07f6022c0c283171f7e028406e865b0d4207d4291805503c1037615280f902aa03f48274059829600d423084b10952217450c800f020a126c1d88a071b16288417687e50fce1fa47b382890e2e048450d863f01ba061450b82a5011a05cc4f0821900b105ce045831707f6126c6c587e90e2e1f943e78f6707ca118417281a7220a0f0c02b80b909ae1ed40ea81618cbe19a404a414b801a003a090c00f020a0194503405385de173c07480531019028e051800f001a098c01a40a3801e052c164800d006a0a7c230816102e6126c51e80a30bee02c40908c1c82e700340a9803482c30b242568153093609aa0a9c2c902e5052e0a58b0305de003455b880d0bbe42ec02980e882970a1c00680350293118419741458c02003a09bc49b09322d72093c05309bd) (ReplayFast.packedGroup 6 0x9e00282cd004e27fa01ec01f0016017402b804d000a0b645bc8b690a4a446c0508048803f002c01e8055000a27fc00f8b42807b00f4005805d00b2015a02ec00b00ae017400282a31cc204c42ce80031f7e2754030c0a102dd01760028a7b13fe0b2c013403d801600f402880050ba62d4c02cc2d910d9015e0028a1f00062d4a01ec00b007a01460288055800a000c0dd8a0e80a300140dd8b42807b002c002804d007a14945bc403d800a01344ff8b7716f22d8405b89a90e961cd401e404d800a073c2ce4049800a27fc5bb8b61016e0fa425a868a80531904521400b801600a402484b5000a0b4424987bf09462c52024c00b0052001401dc493094628e2018c0051486295c2508872805300140058aff143e2f2c4d484a30e8900960028a1e80170014014802500162cbc00284a902a20ee45988aef0dee1aa2016c2d9211e26a2014c00500160b24014800b005a0b24013402d800a0094005802d02a2295a016c6f7095200142a286a9141d00960028025165e002c01282c9000a00a652a8027896a1efa012c00b004a001416489eb05b612d417c85451eda1e443c987970f2a2bbc05a8f670ed21ef439a87190e2e04642098fbf000a27ac59680a1004e2c740328a6b162a04d42c283e902ee0eb402480d0804f001414f82ed165a08e431f845d1baa10d432d85490a9e037458582a5011a088435140258016009400284b305921efc1488a52804b002c00282c9096a1efc0128545141d009616484b50f7e001452b800514a612d416c82c905f21e443c98795053e0a2438b84850dba03bc07980b9004a275451c82d905920be43c987690b0a13c48244025800a21e40328a391486127c0d383fb23aa18fc22e81610835002e002800b143e053457f401f816e10f200bc005003a287a007c00517962f9457f83e90a61002e0028be717962fa450f8aff016e12a44d4874b0e6a0ee45c486a90dee00f45f240098ed207a2002c145001e002c004849b0932127400b8671000a2e5c5cf8b83003e03940a88b3c803f051400b86710012126c3b383c0800b002c00b8005241a003a00bc0090936003c0a28005004a175c2968659002e04145d040178032003a004c145042200140078145004a009c00480170066007c01480f503de0f9c0f8806116cd00a60128bb917420b343d9401f800a003c0138009006605142568025059207043d98ba0802f0024013814502a60414002800f0d1a02ac27c84a90b82146c00680a1028a00945d08b4907ce1384230807703c100360d582eb0a1204bc0144009804e05142568009001a005c07a81ef07e20f9c0184017804a2ee45d08721176d0036004802705b600140078025001a005c3d582a30255005e5be8b67002e2dfa006c02509fd00260138145001e0014012801f005a00342558008801b00941dd879d169100260a2800505b6007c016800f001a009437f8c252096072407a8bb7169217dc35b829700123efa016c2db095a0094164882d03822eda013c00f000a009c0168033813e1744014402d828a00945e88b8f07ce1e72014c21b03560bac28480e902ca08cc14281da804f009c0a284ad004a01445e88bed17de131c2c083a10fca1f9c5ac8f671ede43e46b78303171d009e2548145001e0014012802709f2170428d8019020a2e3a013c145001e001401280270cb2014400c879d171d009e007800d004d007e00781ab004a0bac00c84d90dfe007a013c00f000a00940198789003312a40d582eb0462142439b86ed0752058c06084de8017002c00c8145004e001400781ab028a00945028a5d144a00a413482c3005e451a00cc00b028a0064013c2e913461d6a005c00b0d660014012800f028a06ac01480270fca00b4255827513f100b62308dfb2189009e00280251ece3d8c01387ab005900a60028025140a1b340828a148017002c0028025029600a400785d10b32120432c821b241209c418386850b9615540ad8116805300640a5803502a2288450c83e5078100660a580350472009451282c9030201b2005c145001600a411c80250032185c3f28f671ec600142e8800f2412009a014c00b0472009437f80290c0212fa014c8010472419c01280190c2e1f947b38f63001e00140d5801f05d6009e0bc8d48801700940a28059144900160058145000a009c391874d1082365c24380251842219c5e8402785ca268c3ad802514ba28940378269020a18d47ca8a14800b0014005c15d004a003c30080870016009c0a88025010e009c57c83e70781009e0ae802516362c1424d82c90341002e4f8815113c1001601380050e461d34420800f014a1802002c0270e463d9c3c88487000a002c012800f01ca2d9c02e8bd0804f00140058027004a003c30080e50052126c0368a188053003c30082e50eb5009e002800b004a003c30080e5147e2894502849b0592030a002c00b000a009c0a5803b009a178c0ae875300520ba402a8b1111822bec59083e70e06167c6a78425144e161c2bb86390a4e134a02ac15d013611640df811b160501360a5803b0ea612c4391848703963d9c22c87910fca302c13b80fc80531d4c012802902ba2cdc0df8b228053009424387090395009e002814b0076009c014815d13ce06fc4f74029829600ec17487110052286c52382cd027e1952014c14b007619c417486ad0e22)) (q (ReplayFast.packedGroup 6 0x8941214011800a0aa43cb87350f263dbc05080ad23da032c28e83250526169c1ec8ec106be3002007c00524222bfc4958b5317ce2f2c5c48bbf0d560b4431e84a3044a3d44360882b10623d9c90e80a90efa1f2c03981a501e203b480c84770072135439d80e308d21e02004c0090952002c0078011000a44a420985992422007c05b82a904121b743c98b7b176611ec1648225043e15d200fc00501062cc42d78aee8023001457f912b1711003e002800f0a4a00249088003006a0d340058011021a3efc05080ad0a3a1944196802d003e2c5460b8bf5016e0fbc8f6401f800a0aa43cb87950e6a1c5c00f8083163a2cb41a38b0a803f02dc00f91ec802300140078525001248440018035069a002c7df80a1000a0aa43cb873500222c5459683e91cdd007e00290ad21d5003e00285250012000c01a834d00162e247df800517962f941f48aff05ca02dc49580a1015a003c856851d08f211bc39887330e721c6c5ea8f67034e1ef440d8189022a0eac2d880ed01e202540d2809280130a9400280090952002c2098d91000600d41a68fbf015a02ac081802b0682141c1f18f650345004605b91bb019500260018035069a12a435988170a4a12ec1568d4d0cfa0bb4196833d0bb212240f684070bba05041e5851b00120b0437681b922da0d0403583f707a5002e00289ff143e002c01d8a548017001450f89ff053e27ac0018035069a28e40058a0f0b5e295c2928a5300221e5438b8fbf015a1474328832d1486007c086802d068e28b2016c335076a114a00fc00513d6287c52980110f2e1edc0028a39000600d4056801f0a3a290a00fc005021e01dc04680711459002e0028a1f13fe0a7c4f582d9059221e400180350016162452b82f70c6a1e443c98f671ec6172418282891cee28b452180b90f36037c05d400b800a000c01a834d095227ac50f82d913fe205c25d82ad0cfa0bb419680110f221dc419e85d90912101c2ee81410796146c004819d05821d72004c0dd03bd000e002800900060024016801f001601a40184037800a082a018c00500c2287a016c0090472002c02b8069000a002435d80590d6600b44ea82cb00b900b600480590472002c3d580510091009e2518492801300240138005168603d425a866b16a648443b74027800a00245a980050012002c01389ff005a29ec69487911ec6365c5bd9199221a2de2016c00b0066009e002800913fe0074005842f16a61c0437f82ef096a009c53d81ab0e6e028c1118b4324220d52013c00505de00740918b77059634a47b6879301621da407b82c7033a1a3c5b0401b85a2019c17a4009801218f40028009003600b49088031004e001416882db008200dc17a8067173501060028a890cd630aa018c0051472283c31e84a30d9100b6004863d0062002435d800b004e00b201bc58b014e00dc3ee402d85d608740ab82a5005a1bec75c8041024a18ac2ac8652804f0014018801b00120b4401382db053e3d742518151183500c600d8009000a1aec380801d14a628e4302882b1ec6001435d800b21760b6c7598a5680370014004801b17d22f2c2518728803700c400486bb003600b4005403d9796162c0538d3e805b173c177821d02ae0a942798405041e19ec0d886130589009e005842f00a5006e38080168013002400d81510061006e0a880050016287c00286d5082619942e88d7d01624142006c2db2071002600291a1001600b4006800917d2104c565829f05b612d41dc90c917661e447b3910301620a9a004c005001201540029211001600c4002919905920bbc21784b5038241fc5448baf0f263db43b480b101ee0b1c0ce868f17350026002800b00122f9c56484b505b60a7c86487911ece440c05885df20a242ea004c0450012002c40684b505920bbc2178f6d016203dc21b82c706ba06c4152847f0dd500260028a99059e002c254835917ca12d4217880d0cf6055c013911b179602841f4801b0162033434580090e65006e00d85df05de03dc10b804f1fe606c407380ae804f203433a84bd09521afc152840b092a0e6c1cc847f07960d74375400d800a00b400580271886104c27c868d0772050c055800d1765009e013803c80ab0ee45d8403d801600149088ab7085e03dc058803105b60aa43c88f67220900c600283b9171100b600291a114aa287c52b802d00620ee45074031800a2754254800b06b2294c00282db00be1e5438b87930ed2002c17782c9053e12d4217880d0cb64754521911b1472028436e8585038e02c40ce80f7058d00b60028a1f059212d401381c1141d009e051800a803f00142ce400b800a002c00f8083000627aa00fc00b003e0144016401f800a002c00f803d004e08ac1518f951cc204c4018804d000646cc02a4031800a18d40058027003e103403282cd000600c2032c00b00ad00f60028057007a08ac1518e6100b204c452a8fbf014205bc8d989d4807b00144ff814d16f5007e005801f007a00b6002802d004e01340018061800a0b3402eca0f096a0a74297402d800a015c016805914aa290c0248fbf209a13d44ea4059800a000a024c00514aa074c521402d800a27fc5a192110cd60aac016403d800a00f400f800b0092009c1518e61026201340018055800a275452180612235013600285aa804f00140138b52809300f400580570ba6) (q (ReplayFast.packedGroup 6 0xae0028003006a0004003801d0032169c17386d0805312ec35a8028803b001476f801d004f169c383401d9dc602043498ef08033441c3834017800a005c00e89ff13aa294c52a82db0c7a359a003c0050002000c01a86890e021bec00380190c2200ac8838026805712ec014c5a701b2042c1014019800e000c01a80010df61c043448009003200140878101220e0a4c76d8cff1dc236dc1b68bbf16b62fec6008b9308221b2200cc10f020212ec2d384a70802036410181331c36404c41c8da0800f000437d8701000600d400386030c1e17e4885807a800f000c00480010e021bec0878035000a040407f83450bc600642d3829319fe3b840038d310052386c023819b032e0ca410e86ca80533b8476d838b08961a4c7764019897603640408e1b1c0620e40cb833b1fa1004e3088e7a800f001c79287fd1b4e1b7c774852102fa209c7098e1b1d8100060028003006a004c400904b0a2600049088101021e00fc0468028800300047df803f002620048258513001212a40018257006900060098001003200ac08f8e7e80572004001803520963efc3e480d920ce043c07d81010bd203fc00480450d6600ec0cb81f91fa10086031906109ed0066009904b0002163c2548003006a00642a9812d00c6079a00cc013209600042c78003006a00ec306901f071e02f43284001800a004c82585730012005c00e803314a60b6c1798edf1a021e5c38c8001145a153c1b485f08003001400e80091dbe20048258003068a000439287db08da10348124013800a000c01a802b06ba004c90881010032351c15686ff0c060f240108023007e033a010c003210a00d200cc35d0aba0efc37f401380560d74001803500261bdc30183c9003200fc08380210053033c011c657080e189c13d40218aa60dfc1c1845301b2479433b8656803300ac1ae80210ec6008401580130c060f2430885f90c1e1bdc1ae8009008a000c01a80d90cae189c01184f30c22180c3078018804700a402440218056004c00180350aa6008401186508043000c01a80130056183c8db401380560d740048003006a1bfc25d80130442063417784ef23060bbc359810f02020102009c003006a1bfc25d802b06ba002402286b30026023401b838106ee155c0c8804f02ae0bbc0878fbf01f60f540108643220d013e1bb819102d21004328401386ba07640c18537048e004a01bc003006a1bfc25d802b06ba002402286b3011a00dc17791830322055c087804181f6034c0104037800600d404680d91cda00146478e73021e36a40758101082a2e8c5b48bd50bda2c72015c005001201143598003006a00dc01f81071f7e01049088103010a00ac6f980970132013c02885ff0c2a436a028c0052422064c13f8318809f1bfc33e815f04420c62020c04f006e00fc001803500a6014437b80371f7e00fc001803501b201042ff86150562041c0018035043a02146fa8055239a110a02acdf5020600ac04c90da801711a43c184b70015007e002801e80a3013c01b803f000600d40288053819e0c8a028c003006a1bfc25d80371f7e041c01f80090d66014411082ef02be0052028c0030081005600a80af012e113a020ce731cea39b41b08040809f023401b4041800a39cc73a8e6d1b52141420a8faa806f002402284a9000600d401b84012236036408780470a02033c04c84891aa61bfc224838d0c2a066a01bc005000600d401b8039a10a484201bc651006e00e437b803b0c2a010410e8049800a2efc5168c03109e2c2a020c38506b63b641b28ebe807700243514039801201143598003006a1bfc25d819b04420bbc0cb81fd03f2035c37a4037800613ac01a4033800a450a014ccf51cda0d7c7384027852639ea00cc0052422178c1e486350031007e4ff8a1f141e208c2454019800a409c7028e711cda33d41af83a48027064429c819a802300146008bbf161645c4601400f800a27fc0148a548013001400780110df600240d58003006a027c0098037043600cc2e8921100320a4c2d38eef027a233406482bb02b2083a00cc40104b609740674013800a003c52a89ff0076287a008c00f0012000c01a8e5f2176203403f86790ce61824281400f801e0014008400f800a004c4ff829f0012003c2c48a570c6a12dc00c84f9006604c42a18a0e80330014004800f14ae12dc2c48635000600d41a686ff14a604e482586d70b3628b400c854f1e72283a009c005143e00460048003006a0d3404f800f0826162410d859909f21744062851b119a147432b862b0191003e0018035001212a40d582ef156e218c40684090c5e19e41cc878900b5002e3338cec801300140058009001e00440098083162a009c5974013800a002c004800f00220b6c37d8037000600d405b801f043e35d400980312422040428e4031800a0dba00fc00504121b745bd85e5188500460028aff16a62f9c5e58be905a218f42518ed50489003e002800b001200dc001803502ce173403d800f2422007c15487931ede0b6c05b80110dba0424237821f0062446c14985a707b23a9c6008469185100c60028003006a173405080ad23da14741ee82930b4e1b8481a83c71ae1007e0028083162a2bbc59784a30bcd004600280b705521b743c8879308de3d9c3bd8f6f022a03ac008911b0526169c1ec8eef1cf62de45d8860b0592) (ReplayFast.packedGroup 5 0x5416d80191d5a33ec1b68ea6801f001414985a70026005453e82db05ee1e4c7b7800f0032084c1de8d2f0eea0db467d4015800a2a6450f803d17cd004e050800507ba0a4c0098a7d05b60bdc3c987971ede1cd40078015003300145528b5b1802006c5c94013800a2a6450f8bd5177e2f9c35e8bca8017000c01a80010212001c38086fb0b9a051a003c003006a3efc00380d9008e033c0008003006a001c0848864800f001c37f80010212000c01a800b06ba180c01183c88017001400386ff00023efc254810d052e002c1e482b108e6136c014838f177e2d6c5168bfb1806379431f8209018e33ea005c0070dfe00047df80a10012011408682970c6a004c19182a5001600cc16d82f70f2e1cd400c802907ba18540ca814f002a007a00cc00516b62e4c2d78c02801700145ea8bbf17d2002c5c440158eea03441b683651d09004e03e9067000204340018035003a04a4275400780023efc34481090012000c01a84bb000e036440b8fbd008e1b8c00a40078dee00040848003006a009c003835d03b2060c0d64007804e00047df80070792136c37b8003006a02840048045021a042414b82a50026196c1fb801900530e141ad802906c60d7c783402986d639a200cc00516b62fec31f8018804f00047df80070792136c254810d000600d4275835d054a007437184330ada15ac204401d8002000c01a8109217d001e83386f7000204240868fbf000e076419186c70c6a000c01a80a10012011414b82a50026196c36f801907ee0d6c00e803305b616dc17b401d800a287c5f283ef1c0d00660028bbf154a2d6c5168bfb17262ffc01982070fee08043c984150f7a2fd42c291e68027114c40682210711001e03e9067000600d400381290059001e00190bf0069000600180350002001c08380130032022404680cf000a169c1498dcf1e9e37fc34f8f55030e05ec719804b1cd500660098007020e000400180350032441c06c85191c860bfc2294019800a009a009c0050002000c01a86fb00260df49084013800e000c01a80190026129c2008043019d004e00280010e02169c1498013000a001c08380010b4e0a4c6f58edb1b6e006400180350df61c040048ee11b4e19f4770801d043a39ea00ec0051ae639ec72386150ffe3b4c1338367177e2a945ad801b180100660468006802302047de4007800a000c01a8039000a00040018035000e006400280070002002400b8003006a007401580291dbe169c173911d0a1a036477884e5021e386c07f81011046004410e8e7e802334040088fd106d20c2476b4029800a000c01a8029220e0a4c73d85fb0c0e1564357870b0865)))) (q (q (ReplayFast.packedGroup 4 0x5a010c2c3005e093a00ec01d0042000434c80030069007600e8027009900860108023004f007414e80590035008e0008021052e08ac02c800b236601a47308011003204c416589b7033e070c0b784b70f2215cc05082910c4a04747df801702d605c42d486fb0c3100860268000803f0bac33f8352800b0014411401d800a484200dc005141d006600289ea802f00145294015800a28e2009c0051485004600289d4801f001452a400b800a295a004c0051459001e00491b3045a036a000c003006a0004003800f00160044001803500020424007800b0b4e0b9c83b4011a20e062c018400f800a001c000810d052e002400580110026169c14982a5001d004e00580010212000c01a84a70802114413d401180020434001803523fe002c003800100120a5c1fa8016801f3d546958f4f06da004a005c0010212000c01a8fbf0a56001c400904b0a2600042548109000600d4833807d0041001e0028001021a042414b8009000600d400387010df612ec00580110b4e0a4c007860f0bf21844156801319f63a9c1b48e9a801f001400580070002043414b80090b4e0a4c152800f0026005400c8d2306ce346200cc36d06d23cda00acd1f1e8a0dac7984013800a2efc5528b5b18022e4c16d801a801f1c043048615001e16f400282930b4e) (ReplayFast.packedGroup 3 0x1400e86d90882210c00c871d004d001e00080230952006c012801d0006044c1ab80a10026001c00c82a90f261ef401480110e86005401585730b26166c207843322da0022015c003095200043a18341069a1b4c0d7864b0866114a014c025003a0aa43c98769014241242c28014800f0004254811301420b5c35982ef002a009c3c887930efe1da40038011059616140e3819d056e0b1c40685df0cb622541378f2101d641ea013c773000e0042001c00301a9002600480590001008e00b80230dee0014005801d004a3ddc8674023803a009400b8001000612a406a8d910906004400580050596159a00bc00100b2)) (q (ReplayFast.packedGroup 2 0x38dc00e8025003211040b7801700220c3c0e8807b002a194473683130011001e002800100061a6400584b7004a0b6c00e82cd039a00343f18012800b009400d82d7000a003c166801d000e004c17b87931ede000c88386350ac60052003c005001e009400d82d710d9001600d8023000e002c25b802505c6) (q (ReplayFast.packedGroup 1 0x8ac00182a304a604040108e37000e003c322800905d6007c24640098002001c0078fbf01420014047801304560a8c12986451cc204c400186990016) (ReplayFast.packedGroup 0 0x402c8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33247 : (runProg 6 (evenMask 217) (s33247,get4 s33247 0) p33247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h84 h94 h102 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3801,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1183,(R Z4834 u72 72),Z1183,Z1183⟩,⟨(R u109 Z2110 109),(R Z5781 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2876,Z7492,Z2876,Z2876⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4034 u72 72),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1402,(R Z5443 u96 96),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6420,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),(R Z7643 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4492,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5538 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6838 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7743,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4620 u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1856,(R Z5653 u96 96),Z1856,Z1856⟩,⟨Z2748,Z7126,Z2748,Z2748⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4855 u72 72) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2160,(R Z5816 u102 102),Z2160,Z2160⟩,⟨(R u49 Z2895 49),Z7540,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z247,(R Z4351 u112 112),Z247,Z247⟩,⟨(R u84 Z1441 84),(R Z5464 u102 102),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2335 45),(R Z6488 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7667 u24 24) u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4528 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,Z5570,Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,(R Z7780 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1050 29),Z4680,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1927,(R Z5679 u102 102),Z1927,Z1927⟩,⟨(R Z2783 u102 102),(R Z7207 u74 74),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,(R Z4883 u72 72),Z1327,Z1327⟩,⟨Z2229,(R Z5865 u112 112),Z2229,Z2229⟩,⟨Z2965,Z7579,Z2965,Z2965⟩⟩,⟨⟨(R u103 Z345 103),Z4393,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1493 93),Z5495,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2456 u64 64),Z6564,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3181 u64 64),Z7694,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4550 u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1809 103),Z5592,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),Z7029,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3418,(R Z7817 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z1116 u24 24),Z4731,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2012 103),(R Z5713 u96 96),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2815,(R (R Z7258 u74 74) u108 108),Z2815,Z2815⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4007 u72 72) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨(R u60 Z2248 60),(R Z6200 u74 74),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3003 60),Z7606,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4435 u102 102),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5517,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2510 113),(R Z6688 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3243,Z7720,Z3243,Z3243⟩⟩,⟨⟨(R u84 Z972 84),(R Z4596 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1832,(R (R Z5620 u102 102) u112 112),Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z7105,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3505⟩,⟨⟨(R Z1147 u94 94),(R (R Z4815 u72 72) u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2042,(R Z5741 u96 96),Z2042,Z2042⟩,⟨Z2835,(R Z7340 u24 24),Z2835,Z2835⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3820,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1191,(R (R Z4840 u72 72) u102 102),Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R Z5798 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2880,(R Z7504 u24 24),Z2880,Z2880⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4043 u72 72),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1406,(R Z5449 u112 112),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6440,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3050 u124 124),(R (R Z7651 u24 24) u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4498,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5544,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6842,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3323,(R Z7749 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4655 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1867,(R (R Z5658 u96 96) u112 112),Z1867,Z1867⟩,⟨Z2753,(R Z7138 u108 108),Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1278,(R Z4861 u72 72),Z1278,Z1278⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5845 u112 112),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2927 113),Z7544,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4366,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u29 Z1468 29),(R Z5474 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6508 u108 108),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7671 u24 24) u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4532 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1763 u102 102),Z5575,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2587 49),(R Z6877 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩,⟨⟨Z1065,(R Z4694 u112 112),Z1065,Z1065⟩,⟨Z1943,Z5694,Z1943,Z1943⟩,⟨Z2787,(R (R Z7227 u24 24) u74 74),Z2787,Z2787⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1337,(R Z4888 u72 72),Z1337,Z1337⟩,⟨Z2233,(R Z5984 u24 24),Z2233,Z2233⟩,⟨Z2989,(R Z7587 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z366,(R Z4403 u112 112),Z366,Z366⟩,⟨(R u29 Z1501 29),(R Z5501 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6584,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3196,Z7699,Z3196,Z3196⟩⟩,⟨⟨Z926,(R Z4556 u102 102),Z926,Z926⟩,⟨Z1820,Z5597,Z1820,Z1820⟩,⟨Z2628,(R Z7056 u24 24),Z2628,Z2628⟩,⟨Z3463,(R Z7825 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4801 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2019 103),(R (R Z5719 u96 96) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),(R (R (R Z7277 u64 64) u74 74) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4015 u72 72) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,Z5425,Z1380,Z1380⟩,⟨(R u60 Z2256 60),(R Z6228 u74 74),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3007 60),Z7625,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4451 u112 112),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5523 u102 102),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2514 113),(R Z6712 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3254,Z7727,Z3254,Z3254⟩⟩,⟨⟨Z988,(R Z4600 u102 102),Z988,Z988⟩,⟨Z1836,(R Z5633 u112 112),Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z7110 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3528⟩,⟨⟨Z1164,(R Z4820 u72 72),Z1164,Z1164⟩,⟨Z2046,(R (R Z5746 u96 96) u112 112),Z2046,Z2046⟩,⟨Z2846,(R Z7346 u108 108),Z2846,Z2846⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1197,(R Z4845 u72 72),Z1197,Z1197⟩,⟨Z2149,(R Z5803 u102 102),Z2149,Z2149⟩,⟨Z2884,Z7514,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z207 1),(R Z4048 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1410,(R Z5454 u96 96),Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z6452 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3056 60),(R Z7657 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4513 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1712,(R Z5552 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3327,(R Z7758 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u84 Z1036 84),Z4666,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨Z2764,(R Z7152 u108 108),Z2764,Z2764⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1292 93),(R Z4866 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z5852,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z7559,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨(R u29 Z1473 29),(R Z5479 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6524,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7677 u24 24) u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z883,(R (R Z4536 u96 96) u112 112),Z883,Z883⟩,⟨Z1789,(R Z5580 u112 112),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6989,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3392,(R Z7800 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4702 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,(R Z5700 u112 112),Z1949,Z1949⟩,⟨Z2794,(R (R Z7235 u24 24) u74 74),Z2794,Z2794⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3997 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1355 u94 94),(R Z4893 u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2238 u108 108),(R Z6004 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2993 u124 124),(R Z7596 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4415,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),Z5508,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R Z6603 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3208 u94 94),Z7706,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4571 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1824,(R Z5602 u96 96),Z1824,Z1824⟩,⟨(R Z2651 u20 20),(R Z7083 u24 24),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3488,Z7835,Z3488,Z3488⟩⟩,⟨⟨Z1133,(R Z4806 u72 72),Z1133,Z1133⟩,⟨(R u103 Z2024 103),(R (R Z5724 u96 96) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2823 103),(R Z7308 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4025 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1384,Z5430,Z1384,Z1384⟩,⟨(R u45 Z2298 45),Z6252,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3018,(R Z7635 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z529 15),Z4466,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5528,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2518 113),Z6798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3260,(R Z7732 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4606 u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1840,Z5639,Z1840,Z1840⟩,⟨Z2731,(R Z7115 u24 24),Z2731,Z2731⟩,Z3536⟩,⟨⟨(R Z1172 u24 24),(R Z4825 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2050,(R Z5754 u102 102),Z2050,Z2050⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7363 u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1228 84),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2156,(R (R Z5809 u102 102) u112 112),Z2156,Z2156⟩,⟨Z2888,(R Z7524 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z227 65),(R Z4326 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1414,(R (R Z5459 u96 96) u112 112),Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R (R Z6468 u24 24) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3066 60),(R Z7661 u24 24),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4519 u96 96) u102 102),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1734,(R Z5557 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2556 113),Z6860,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,(R Z7769 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1040 84),Z4672,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5674 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,Z7161,Z2775,Z2775⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,(R (R (R Z4871 u72 72) u102 102) u112 112),Z1307,Z1307⟩,⟨Z2210,Z5858,Z2210,Z2210⟩,⟨Z2953,(R Z7570 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u15 Z314 15),(R Z4380 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5490,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6536,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7686 u24 24) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4540 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1798 103),(R Z5587 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),Z6996,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3399,Z7806,Z3399,Z3399⟩⟩,⟨⟨Z1095,(R Z4706 u112 112),Z1095,Z1095⟩,⟨(R u103 Z2008 103),Z5707,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2810 u39 39),(R (R Z7247 u64 64) u74 74),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4002 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,(R Z4899 u72 72),Z1360,Z1360⟩,⟨Z2243,(R Z6104 u74 74),Z2243,Z2243⟩,⟨(R Z2998 u124 124),Z7602,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4426 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1555 29),(R Z5512 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3234 u64 64),(R Z7712 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z968 84),Z4583,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,(R Z5607 u96 96),Z1828,Z1828⟩,⟨(R u84 Z2667 84),Z7098,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3496,Z7844,Z3496,Z3496⟩⟩,⟨⟨(R Z1142 u94 94),(R Z4811 u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u103 Z2028 103),(R Z5736 u96 96),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2830 103),(R Z7332 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3726⟩⟩,⟨⟨⟨Z148,(R (R Z4029 u72 72) u112 112),Z148,Z148⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u45 Z2303 45),(R Z6400 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,(R Z7639 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z541 76),Z4474,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5533 u96 96) u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6823 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7738,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4615 u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1848,(R Z5645 u112 112),Z1848,Z1848⟩,⟨Z2743,Z7119,Z2743,Z2743⟩,Z3563⟩,⟨⟨Z1179,(R (R Z4829 u72 72) u102 102),Z1179,Z1179⟩,⟨Z2083,(R Z5760 u102 102),Z2083,Z2083⟩,⟨Z2871,(R Z7377 u108 108),Z2871,Z2871⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1186,(R Z4836 u72 72),Z1186,Z1186⟩,⟨(R u109 Z2115 109),(R Z5782 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2877,Z7493,Z2877,Z2877⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4035 u72 72),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1403,(R Z5445 u102 102),Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R Z6424 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),(R Z7644 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z554,(R Z4494 u112 112),Z554,Z554⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5540 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6839,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3317,Z7744,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1029 84),Z4651,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1860,(R (R Z5654 u96 96) u102 102),Z1860,Z1860⟩,⟨Z2749,(R Z7127 u64 64),Z2749,Z2749⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R (R Z4857 u72 72) u96 96),Z1254,Z1254⟩,⟨Z2162,Z5841,Z2162,Z2162⟩,⟨(R u49 Z2908 49),Z7541,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z250,(R Z4352 u112 112),Z250,Z250⟩,⟨(R u76 Z1442 76),Z5466,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2337 45),(R (R Z6491 u24 24) u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7668 u24 24) u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4529 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u102 102),Z5571,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2578 49),Z6871,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3352,(R (R Z7781 u64 64) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1051 29),Z4686,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1930,(R Z5688 u112 112),Z1930,Z1930⟩,⟨(R Z2784 u102 102),(R (R Z7208 u74 74) u108 108),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1329,(R (R Z4884 u72 72) u112 112),Z1329,Z1329⟩,⟨Z2230,(R Z5868 u112 112),Z2230,Z2230⟩,⟨Z2978,Z7580,Z2978,Z2978⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4396,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1495 93),Z5497,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2457 u16 16),(R Z6568 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3182 u64 64),(R Z7696 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4551 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1815,(R Z5593 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z7035 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3427,(R Z7818 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z1117 u24 24),Z4732,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2013 103),(R Z5715 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2816 103),(R (R Z7264 u64 64) u74 74),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4008 u72 72) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1374,(R Z5420 u96 96),Z1374,Z1374⟩,⟨(R u60 Z2250 60),(R (R Z6208 u74 74) u108 108),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3004 60),Z7610,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4442,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1566 29),Z5519,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3244,(R Z7722 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z979,(R Z4597 u102 102),Z979,Z979⟩,⟨Z1833,(R Z5621 u102 102),Z1833,Z1833⟩,⟨(R u49 Z2688 49),(R Z7107 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3506⟩,⟨⟨Z1148,(R Z4816 u72 72),Z1148,Z1148⟩,⟨Z2043,(R Z5742 u96 96),Z2043,Z2043⟩,⟨Z2840,(R (R Z7342 u24 24) u64 64),Z2840,Z2840⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3821,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1193,(R Z4842 u72 72),Z1193,Z1193⟩,⟨Z2133,(R Z5800 u102 102),Z2133,Z2133⟩,⟨Z2881,(R (R Z7505 u24 24) u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u76 Z182 76),(R Z4045 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1407,Z5450,Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6444,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3051,(R Z7652 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z599 76),Z4507,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5546 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3324,(R Z7750 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4656 u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1868 u108 108),(R Z5659 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2754,Z7139,Z2754,Z2754⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),(R Z4862 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5846 u112 112),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u113 Z2928 113),(R Z7545 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4368,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1469 29),(R Z5475 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4533 u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6882 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3363,(R Z7797 u108 108),Z3363,Z3363⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4695 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z5696,Z1946,Z1946⟩,⟨Z2789,(R (R Z7229 u24 24) u74 74),Z2789,Z2789⟩,Z3642⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3990 u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1342,(R (R Z4889 u72 72) u112 112),Z1342,Z1342⟩,⟨Z2235,Z5988,Z2235,Z2235⟩,⟨Z2990,Z7588,Z2990,Z2990⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4404 u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),(R Z5502 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6588,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3205,Z7703,Z3205,Z3205⟩⟩,⟨⟨Z927,Z4562,Z927,Z927⟩,⟨Z1821,(R Z5598 u96 96),Z1821,Z1821⟩,⟨(R u60 Z2633 60),Z7057,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3464,(R (R Z7826 u64 64) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z1124,(R (R Z4802 u72 72) u96 96),Z1124,Z1124⟩,⟨(R u103 Z2021 103),(R (R (R Z5720 u96 96) u102 102) u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,(R Z7285 u74 74),Z2820,Z2820⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4016 u72 72) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,(R Z5426 u112 112),Z1381,Z1381⟩,⟨(R u60 Z2259 60),(R (R Z6232 u64 64) u74 74),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3009 60),(R Z7631 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,(R Z4452 u112 112),Z512,Z512⟩,⟨(R u93 Z1590 93),Z5525,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6736 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3255,(R Z7729 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4602 u102 102) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1837,Z5636,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7111 u24 24) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3531⟩,⟨⟨Z1167,(R (R Z4821 u72 72) u112 112),Z1167,Z1167⟩,⟨Z2047,(R Z5748 u96 96),Z2047,Z2047⟩,⟨Z2852,Z7350,Z2852,Z2852⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1198,(R Z4847 u72 72),Z1198,Z1198⟩,⟨Z2150,(R Z5805 u102 102),Z2150,Z2150⟩,⟨Z2885,Z7519,Z2885,Z2885⟩⟩,⟨⟨(R Z218 u13 13),Z4314,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1411,(R (R Z5455 u96 96) u102 102),Z1411,Z1411⟩,⟨(R u109 Z2325 109),(R Z6456 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3060 60),(R Z7658 u24 24),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u78 (R (R Z722 u74 74) u77 77) 78) u94 94),(R Z4516 u96 96),(R (R u78 (R (R Z722 u74 74) u77 77) 78) u94 94),(R (R u78 (R (R Z722 u74 74) u77 77) 78) u94 94)⟩,⟨Z1723,(R Z5553 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R Z6855 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3328,Z7761,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1037 84),Z4667,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u45 Z1879 45),(R Z5667 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2769,(R Z7155 u108 108),Z2769,Z2769⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1293 93),(R Z4867 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R Z5853 u112 112),Z2198,Z2198⟩,⟨Z2942,(R Z7565 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u15 Z302 15),(R Z4377 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u29 Z1474 29),(R Z5480 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z6528,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7680 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z900,(R Z4537 u96 96),Z900,Z900⟩,⟨(R Z1791 u39 39),Z5582,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6991 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3393,(R Z7801 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4703 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,(R Z5701 u112 112),Z1950,Z1950⟩,⟨Z2796,(R (R Z7236 u24 24) u74 74),Z2796,Z2796⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3998 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1356 u74 74) u94 94),(R (R Z4894 u72 72) u112 112),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R Z2239 u108 108),Z6008,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2994 u124 124),Z7597,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4418,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),Z5509,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z6632 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3209 u94 94),Z7709,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z959 u20 20),Z4575,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1825,(R (R Z5603 u96 96) u112 112),Z1825,Z1825⟩,⟨Z2660,(R Z7094 u64 64),Z2660,Z2660⟩,⟨Z3489,(R Z7836 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z1134,(R Z4807 u72 72),Z1134,Z1134⟩,⟨(R u103 Z2025 103),(R Z5732 u96 96),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2827 103),Z7312,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4026 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1385,Z5431,Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z6260,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,(R (R Z7636 u24 24) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u15 Z530 15),Z4468,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5530,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2519 113),Z6809,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3261,Z7733,Z3261,Z3261⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4607 u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1844,Z5641,Z1844,Z1844⟩,⟨Z2734,(R Z7116 u24 24),Z2734,Z2734⟩,Z3540⟩,⟨⟨(R Z1173 u24 24),(R Z4826 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2051 u39 39),(R Z5755 u102 102),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2868,Z7364,Z2868,Z2868⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1231,(R (R Z4852 u72 72) u96 96),Z1231,Z1231⟩,⟨Z2157,(R (R Z5810 u102 102) u112 112),Z2157,Z2157⟩,⟨Z2889,Z7531,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z232 65),Z4330,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1417 60),(R Z5460 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),(R Z6472 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3067 60),(R Z7664 u24 24),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4520 u96 96) u102 102),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1735,(R Z5558 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z6862 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,Z7770,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4674 u112 112),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5675 u102 102) u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,(R Z7162 u64 64),Z2778,Z2778⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,(R (R Z4872 u72 72) u102 102),Z1321,Z1321⟩,⟨Z2211,Z5859,Z2211,Z2211⟩,⟨(R u60 Z2958 60),(R (R Z7571 u24 24) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4386 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1489 93),Z5492,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z6539,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3158,(R (R Z7687 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z907 u20 20),(R Z4546 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1799,Z5588,Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R Z7002 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3412,(R Z7807 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z1101,(R Z4707 u112 112),Z1101,Z1101⟩,⟨(R u103 Z2009 103),(R (R Z5708 u96 96) u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2811 u39 39),(R Z7249 u74 74),(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4003 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1363,(R Z4900 u72 72),Z1363,Z1363⟩,⟨Z2244,Z6132,Z2244,Z2244⟩,⟨Z2999,Z7603,Z2999,Z2999⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4427 u96 96),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5514,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2507 113),Z6664,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3235 u64 64),(R Z7715 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z969 84),Z4588,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1829,(R Z5612 u112 112),Z1829,Z1829⟩,⟨(R u84 Z2670 84),Z7099,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3498,Z7846,Z3498,Z3498⟩⟩,⟨⟨(R Z1143 u94 94),(R Z4812 u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u103 Z2029 103),(R Z5737 u96 96),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2831,(R Z7334 u24 24),Z2831,Z2831⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4030 u72 72) u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1396,(R Z5438 u112 112),Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z6408,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3043,(R Z7640 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z542 76),(R Z4478 u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5535 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6826 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7740 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4616 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1850,(R Z5646 u112 112),Z1850,Z1850⟩,⟨Z2744,Z7120,Z2744,Z2744⟩,Z3564⟩,⟨⟨Z1180,(R Z4831 u72 72),Z1180,Z1180⟩,⟨(R u45 Z2084 45),(R Z5769 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2873,(R Z7387 u64 64),Z2873,Z2873⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3811,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1187,(R Z4837 u72 72),Z1187,Z1187⟩,⟨(R u109 Z2116 109),(R Z5796 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2878,(R Z7501 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4041 u72 72),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1404,Z5447,Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z6428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),(R (R Z7645 u24 24) u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4495 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5541 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6840,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,(R Z7747 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1030 84),Z4652,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1865 u108 108),(R Z5656 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2750,(R Z7130 u108 108),Z2750,Z2750⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1255 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z5842,Z2170,Z2170⟩,⟨Z2916,Z7542,Z2916,Z2916⟩⟩,⟨⟨Z251,Z4356,Z251,Z251⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5468 u112 112),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2361 109),Z6496,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7669 u24 24) u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4530 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u102 102),(R Z5572 u112 112),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6873 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3355,Z7785,Z3355,Z3355⟩⟩,⟨⟨(R u29 Z1056 29),Z4687,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1936,Z5691,Z1936,Z1936⟩,⟨(R Z2785 u102 102),(R Z7218 u74 74),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,(R Z4885 u72 72),Z1330,Z1330⟩,⟨Z2231,Z5871,Z2231,Z2231⟩,⟨Z2979,(R Z7581 u108 108),Z2979,Z2979⟩⟩,⟨⟨Z354,Z4400,Z354,Z354⟩,⟨(R u93 Z1497 93),Z5498,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6576 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3183,Z7697,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z923 84),(R Z4552 u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1818,Z5594,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z7041 u24 24) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3460,(R Z7820 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4799 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2015 103),(R Z5716 u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2817,(R Z7266 u74 74),Z2817,Z2817⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4010 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1376,(R Z5422 u102 102),Z1376,Z1376⟩,⟨Z2253,(R Z6212 u74 74),Z2253,Z2253⟩,⟨(R u60 Z3005 60),(R Z7612 u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4447,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5520,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),(R Z6700 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3245,Z7725,Z3245,Z3245⟩⟩,⟨⟨Z980,(R Z4598 u102 102),Z980,Z980⟩,⟨Z1834,(R Z5623 u102 102),Z1834,Z1834⟩,⟨(R u49 Z2693 49),(R Z7108 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3525⟩,⟨⟨Z1160,(R (R Z4817 u72 72) u102 102),Z1160,Z1160⟩,⟨Z2044,(R (R Z5743 u96 96) u112 112),Z2044,Z2044⟩,⟨Z2841,Z7344,Z2841,Z2841⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1195,(R Z4843 u72 72),Z1195,Z1195⟩,⟨Z2136,(R Z5801 u102 102),Z2136,Z2136⟩,⟨Z2882,(R Z7510 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4046 u72 72),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1408,Z5452,Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R Z6448 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3054 60),(R (R Z7653 u24 24) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4511,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6848,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,(R Z7752 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1034 84),Z4659,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1869 u108 108),(R Z5661 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2756,(R Z7145 u108 108),Z2756,Z2756⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u93 Z1286 93),(R (R Z4863 u72 72) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5848,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u113 Z2933 113),(R Z7546 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4369,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1470 29),(R (R Z5476 u102 102) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6516,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7675 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4534 u96 96) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),(R Z5577 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6971 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3373,(R Z7798 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4696 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z5697,Z1947,Z1947⟩,⟨Z2791,(R (R Z7230 u24 24) u74 74),Z2791,Z2791⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R Z3994 u72 72),Z88,Z88⟩,⟨Z1348,(R Z4890 u72 72),Z1348,Z1348⟩,⟨(R Z2236 u108 108),Z5992,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2991,Z7589,Z2991,Z2991⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4406,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1504 29),Z5504,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z6596,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3206 u94 94),(R Z7704 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z934,Z4564,Z934,Z934⟩,⟨Z1822,(R (R Z5599 u96 96) u102 102),Z1822,Z1822⟩,⟨(R u60 Z2639 60),(R Z7061 u108 108),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3465,(R Z7830 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z1125,(R Z4803 u72 72),Z1125,Z1125⟩,⟨(R u103 Z2022 103),(R (R Z5721 u96 96) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2821 103),(R (R Z7286 u64 64) u74 74),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4022 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,Z5427,Z1382,Z1382⟩,⟨(R Z2264 u12 12),Z6244,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3011,(R Z7633 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R u15 Z524 15),Z4462,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1592 93),Z5526,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z6766,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3258,Z7730,Z3258,Z3258⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4603 u102 102) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1838,Z5637,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R Z7112 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3533⟩,⟨⟨(R Z1169 u24 24),(R Z4822 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,(R Z5749 u96 96),Z2048,Z2048⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7355 u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1199,(R Z4848 u72 72),Z1199,Z1199⟩,⟨Z2151,(R Z5806 u102 102),Z2151,Z2151⟩,⟨Z2886,(R Z7521 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z5457 u96 96),Z1412,Z1412⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6460 u24 24),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u60 Z3061 60),(R (R Z7659 u24 24) u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4517 u96 96) u102 102),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1729,(R (R Z5554 u102 102) u112 112),Z1729,Z1729⟩,⟨(R u113 Z2554 113),(R Z6856 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3331,(R Z7762 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u84 Z1038 84),Z4668,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z1880 45),Z5671,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2771,(R Z7156 u108 108),Z2771,Z2771⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1299 93),(R (R Z4869 u72 72) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z5855 u112 112),Z2199,Z2199⟩,⟨Z2946,(R Z7567 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z305 15),(R Z4378 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u29 Z1476 29),Z5488,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6532 u64 64),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7681 u24 24) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z901,(R Z4538 u96 96),Z901,Z901⟩,⟨(R u103 Z1796 103),Z5583,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),Z6992,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3395,(R (R Z7802 u64 64) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4704 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2004 103),Z5703,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2802,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2802,Z2802⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3999 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1358 u74 74) u94 94),(R (R Z4896 u72 72) u112 112),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R Z2240 u108 108),Z6024,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2995 u124 124),(R Z7598 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4420,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1553,(R Z5510 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2500 49),(R Z6644 u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3211,Z7710,Z3211,Z3211⟩⟩,⟨⟨(R Z960 u20 20),Z4576,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1826,(R Z5604 u96 96),Z1826,Z1826⟩,⟨(R u84 Z2661 84),(R Z7095 u24 24),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3493,(R Z7841 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z1137,(R (R Z4808 u72 72) u112 112),Z1137,Z1137⟩,⟨(R u103 Z2026 103),(R (R Z5733 u96 96) u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2828,Z7323,Z2828,Z2828⟩,Z3724⟩⟩,⟨⟨⟨Z139,(R Z4027 u72 72),Z139,Z139⟩,⟨Z1388,(R Z5432 u96 96),Z1388,Z1388⟩,⟨(R u45 Z2300 45),(R Z6268 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3038,(R Z7637 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R u15 Z531 15),(R Z4470 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5531,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6818 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3263,(R Z7734 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4608 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1845,Z5642,Z1845,Z1845⟩,⟨Z2737,(R (R Z7117 u24 24) u64 64),Z2737,Z2737⟩,Z3542⟩,⟨⟨Z1175,(R (R Z4827 u72 72) u96 96),Z1175,Z1175⟩,⟨(R u103 Z2062 103),(R (R Z5756 u102 102) u112 112),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2869,(R Z7370 u108 108),Z2869,Z2869⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1234 84),(R (R Z4853 u72 72) u96 96),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2158,(R Z5812 u102 102),Z2158,Z2158⟩,⟨Z2891,(R Z7532 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z233 65),(R Z4336 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 Z1420 60),(R Z5462 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),(R Z6476 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3068 60),(R Z7665 u24 24),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4526 u96 96),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1736,(R Z5567 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z6863 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R Z7775 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1042,(R Z4675 u112 112),Z1042,Z1042⟩,⟨(R u109 Z1917 109),(R Z5676 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2781 u102 102),Z7165,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,(R (R Z4874 u72 72) u102 102),Z1322,Z1322⟩,⟨Z2212,Z5862,Z2212,Z2212⟩,⟨(R u60 Z2959 60),(R Z7575 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4387 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1490 93),Z5493,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6544 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3179 u64 64),Z7688,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z908,(R Z4547 u96 96),Z908,Z908⟩,⟨Z1800,(R Z5589 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R Z7016 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3413,Z7810,Z3413,Z3413⟩⟩,⟨⟨Z1102,(R Z4708 u112 112),Z1102,Z1102⟩,⟨(R u103 Z2010 103),(R Z5710 u96 96),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2812 u39 39),(R (R Z7250 u74 74) u108 108),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4005 u72 72) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1368,(R Z4903 u72 72),Z1368,Z1368⟩,⟨(R u60 Z2245 60),(R Z6184 u74 74),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3000 60),(R Z7604 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z469,Z4430,Z469,Z469⟩,⟨(R u29 Z1557 29),Z5515,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6668,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,(R Z7716 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z970 84),(R Z4594 u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,(R Z5618 u102 102),Z1830,Z1830⟩,⟨(R u84 Z2673 84),(R Z7100 u108 108),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3501,(R Z7848 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z1145 u94 94),(R Z4813 u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2030,(R (R Z5738 u96 96) u112 112),Z2030,Z2030⟩,⟨(R u103 Z2832 103),(R Z7335 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3733⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4031 u72 72) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1400,Z5441,Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z6412,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3044,(R Z7641 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z546 76),(R Z4479 u102 102),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5536 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7741 u108 108),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4618 u102 102),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1851,Z5649,Z1851,Z1851⟩,⟨Z2746,(R Z7121 u108 108),Z2746,Z2746⟩,Z3566⟩,⟨⟨Z1181,(R Z4832 u72 72),Z1181,Z1181⟩,⟨(R u45 Z2089 45),Z5773,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2874,Z7390,Z2874,Z2874⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1190,(R (R Z4838 u72 72) u96 96),Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R (R Z5797 u102 102) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2879,(R Z7503 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u76 Z176 76),(R Z4042 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1405,Z5448,Z1405,Z1405⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),(R Z7646 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4496 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5542 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6841 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3320,(R Z7748 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4654 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1866 u108 108),(R Z5657 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2751,Z7131,Z2751,Z2751⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1267 29),(R (R Z4859 u72 72) u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2179,(R Z5843 u112 112),Z2179,Z2179⟩,⟨(R u113 Z2921 113),Z7543,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z263,Z4362,Z263,Z263⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5472,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6500,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7670 u24 24) u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4531 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1761 u102 102),Z5573,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2586 49),Z6876,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3357,(R Z7786 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u29 Z1057 29),Z4692,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1937,(R Z5693 u112 112),Z1937,Z1937⟩,⟨(R Z2786 u102 102),(R Z7219 u74 74),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3954 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1335,(R Z4887 u72 72),Z1335,Z1335⟩,⟨Z2232,Z5980,Z2232,Z2232⟩,⟨Z2982,Z7585,Z2982,Z2982⟩⟩,⟨⟨Z360,(R Z4402 u112 112),Z360,Z360⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z5499 u112 112),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6580,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3195,(R Z7698 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z924 84),(R Z4555 u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1819,Z5596,Z1819,Z1819⟩,⟨Z2626,Z7055,Z2626,Z2626⟩,⟨Z3462,(R (R Z7822 u64 64) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4800 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2016 103),(R (R Z5718 u96 96) u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2818,(R (R Z7271 u64 64) u74 74),Z2818,Z2818⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u72 72) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1377,Z5424,Z1377,Z1377⟩,⟨(R u60 Z2254 60),(R Z6220 u74 74),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3006 60),(R Z7622 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4450 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1568 29),(R Z5521 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z6704,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3246,(R Z7726 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z981,(R Z4599 u102 102),Z981,Z981⟩,⟨Z1835,(R Z5624 u102 102),Z1835,Z1835⟩,⟨Z2705,(R Z7109 u24 24),Z2705,Z2705⟩,Z3527⟩,⟨⟨Z1161,(R Z4819 u72 72),Z1161,Z1161⟩,⟨Z2045,(R (R Z5745 u96 96) u112 112),Z2045,Z2045⟩,⟨Z2843,Z7345,Z2843,Z2843⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1196,(R (R Z4844 u72 72) u112 112),Z1196,Z1196⟩,⟨Z2139,(R (R Z5802 u102 102) u112 112),Z2139,Z2139⟩,⟨Z2883,(R (R Z7511 u24 24) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z195 1),(R Z4047 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,Z5453,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z6451 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3055 60),(R Z7654 u24 24),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4512,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5549,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6849 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3326,(R (R Z7753 u64 64) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z1035 84),Z4660,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1870 u108 108),(R Z5662 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2762,Z7146,Z2762,Z2762⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),(R Z4864 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z5849,Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4370,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u29 Z1472 29),(R Z5477 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z6520,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7676 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4535 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5579 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),(R (R Z6975 u24 24) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3385,(R Z7799 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4701 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,(R Z5698 u112 112),Z1948,Z1948⟩,⟨Z2792,(R (R (R Z7231 u24 24) u74 74) u108 108),Z2792,Z2792⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3996 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z4892 u72 72),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R Z2237 u108 108),Z5996,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2992,(R Z7590 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4414,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),Z5505,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z6600 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3207 u94 94),(R Z7705 u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z936,Z4568,Z936,Z936⟩,⟨Z1823,(R Z5601 u96 96),Z1823,Z1823⟩,⟨(R u60 Z2645 60),Z7062,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3467,(R (R Z7831 u64 64) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1127,(R (R Z4804 u72 72) u102 102),Z1127,Z1127⟩,⟨(R u103 Z2023 103),(R (R Z5723 u96 96) u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2822,(R (R Z7291 u64 64) u74 74),Z2822,Z2822⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4024 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1383,Z5429,Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z6248 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3016,(R Z7634 u24 24),Z3016,Z3016⟩⟩,⟨⟨(R u15 Z525 15),Z4463,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1594 93),(R Z5527 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z6770,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3259,(R Z7731 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4604 u102 102) u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1839,(R Z5638 u112 112),Z1839,Z1839⟩,⟨(R u113 Z2720 113),(R Z7113 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3534⟩,⟨⟨(R Z1170 u24 24),(R Z4824 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2049,(R Z5752 u96 96),Z2049,Z2049⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7361 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,(R (R Z4849 u72 72) u96 96),Z1200,Z1200⟩,⟨Z2152,(R (R Z5807 u102 102) u112 112),Z2152,Z2152⟩,⟨Z2887,Z7523,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z226 65),Z4322,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R Z5458 u96 96),Z1413,Z1413⟩,⟨Z2329,(R Z6464 u24 24),Z2329,Z2329⟩,⟨(R u60 Z3062 60),(R (R Z7660 u24 24) u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4518 u96 96) u102 102),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1730,(R Z5555 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z6857,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3333,(R Z7767 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1039 84),Z4671,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1894 u39 39),(R Z5673 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2773,(R (R Z7157 u64 64) u108 108),Z2773,Z2773⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,(R (R Z4870 u72 72) u102 102),Z1304,Z1304⟩,⟨Z2209,(R Z5856 u112 112),Z2209,Z2209⟩,⟨(R u60 Z2949 60),(R Z7569 u24 24),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4379 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u29 Z1477 29),(R Z5489 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6535,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7684 u24 24) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4539 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1797 103),Z5586,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2604 113),(R Z6994 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3397,Z7805,Z3397,Z3397⟩⟩,⟨⟨Z1091,(R Z4705 u112 112),Z1091,Z1091⟩,⟨(R u103 Z2006 103),Z5704,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2808 u39 39),(R Z7245 u74 74),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4001 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1359 u74 74) u94 94),(R (R Z4897 u72 72) u112 112),(R (R Z1359 u74 74) u94 94),(R (R Z1359 u74 74) u94 94)⟩,⟨Z2241,(R Z6036 u74 74),Z2241,Z2241⟩,⟨(R Z2996 u124 124),Z7599,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1554 29),Z5511,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R Z6648 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3233 u64 64),(R Z7711 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4582,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1827,(R Z5606 u96 96),Z1827,Z1827⟩,⟨(R u84 Z2664 84),Z7096,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3495,(R Z7842 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1140,(R Z4809 u72 72),Z1140,Z1140⟩,⟨(R u103 Z2027 103),(R Z5734 u96 96),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2829 103),Z7324,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R Z4028 u72 72),Z141,Z141⟩,⟨Z1394,(R Z5434 u102 102),Z1394,Z1394⟩,⟨(R u45 Z2302 45),Z6288,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3041,(R Z7638 u24 24),Z3041,Z3041⟩⟩,⟨⟨(R Z536 u12 12),(R Z4471 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5532 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,(R (R Z6822 u24 24) u108 108),Z2522,Z2522⟩,⟨Z3292,Z7735,Z3292,Z3292⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4614 u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1847,(R Z5643 u112 112),Z1847,Z1847⟩,⟨Z2742,Z7118,Z2742,Z2742⟩,Z3561⟩,⟨⟨Z1177,(R Z4828 u72 72),Z1177,Z1177⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5757 u102 102),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2870,Z7371,Z2870,Z2870⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1240 84),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2159,(R Z5813 u102 102),Z2159,Z2159⟩,⟨Z2892,(R Z7539 u108 108),Z2892,Z2892⟩⟩,⟨⟨(R Z244 u77 77),(R Z4350 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u60 Z1426 60),(R Z5463 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2334 45),(R Z6484 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3072 60),(R (R Z7666 u24 24) u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z830,(R Z4527 u96 96),Z830,Z830⟩,⟨Z1752,Z5568,Z1752,Z1752⟩,⟨Z2575,(R Z6866 u108 108),Z2575,Z2575⟩,⟨Z3341,(R Z7776 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4676 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1925,(R Z5678 u102 102),Z1925,Z1925⟩,⟨Z2782,(R Z7171 u64 64),Z2782,Z2782⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,(R (R Z4875 u72 72) u102 102),Z1323,Z1323⟩,⟨Z2215,(R Z5864 u112 112),Z2215,Z2215⟩,⟨(R u60 Z2962 60),(R (R Z7577 u24 24) u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4388 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1492 93),(R Z5494 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2440,Z6548,Z2440,Z2440⟩,⟨(R Z3180 u64 64),(R Z7690 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4548 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u103 Z1808 103),Z5591,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z7028,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3417,(R Z7816 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1114,Z4718,Z1114,Z1114⟩,⟨(R u103 Z2011 103),(R (R Z5712 u96 96) u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2813 u39 39),(R (R Z7256 u64 64) u74 74),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4006 u72 72) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,Z5418,Z1369,Z1369⟩,⟨Z2247,(R Z6192 u74 74),Z2247,Z2247⟩,⟨(R u60 Z3002 60),(R Z7605 u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z479,(R Z4434 u102 102),Z479,Z479⟩,⟨(R u29 Z1564 29),(R Z5516 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3242,(R (R Z7717 u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u84 Z971 84),(R Z4595 u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1831,(R Z5619 u102 102),Z1831,Z1831⟩,⟨(R Z2675 u124 124),Z7101,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3503,(R Z7850 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z1146 u94 94),(R Z4814 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2041,(R Z5739 u96 96),Z2041,Z2041⟩,⟨(R u103 Z2833 103),(R (R Z7336 u24 24) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4032 u72 72) u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1401,Z5442,Z1401,Z1401⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6416,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3045,(R (R Z7642 u24 24) u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z547 76),Z4491,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1659,(R (R Z5537 u96 96) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2527 49),Z6836,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7742,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4619 u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1854,Z5652,Z1854,Z1854⟩,⟨Z2747,Z7122,Z2747,Z2747⟩,Z3572⟩,⟨⟨Z1182,(R (R Z4833 u72 72) u112 112),Z1182,Z1182⟩,⟨(R u45 Z2090 45),(R Z5779 u112 112),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2875,(R Z7396 u64 64),Z2875,Z2875⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33247 ok33247)
