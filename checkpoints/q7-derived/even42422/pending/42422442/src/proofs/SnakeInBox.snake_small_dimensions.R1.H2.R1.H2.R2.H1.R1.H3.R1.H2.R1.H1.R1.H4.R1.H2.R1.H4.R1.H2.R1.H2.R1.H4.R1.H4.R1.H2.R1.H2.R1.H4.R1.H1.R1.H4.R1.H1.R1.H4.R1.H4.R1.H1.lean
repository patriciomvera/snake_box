import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s40045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 6124994650483552600078) (lf 57349)) (node (lf 57728185999397) (lf 1144052854756982908) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 882790749182656534) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960357789828) (lf 3285391) (lf 882787995705966614) (lf 109960357789828)) (node (lf 61026049810471) (lf 963870381587218448) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 7896125293534955274286) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1130531062167699512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3557007381) (lf 1008892084880957468) (lf 8560172056890246201400) (lf 3557007381)) (node (lf 65424767508503) (lf 7896107269240841109532) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856315822162) (lf 8265060189303468556360) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1144050111280365750) (lf 1108015261108060268) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 15033958556) (lf 1135002774548742190) (lf 15033958556) (lf 15033958556)) (node (lf 1564861) (lf 1144024264971190302) (lf 1564861) (lf 1564861)) (node (lf 1810637) (lf 972862741059141644) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 7969876220142187741192) (lf 3293443) (lf 3293443)))) (node (node (node (lf 729663413244969092) (lf 3424585) (lf 1044913185855504398) (lf 729663413244969092)) (node (lf 128105521160329) (lf 105557411479568) (lf 128105521160329) (lf 128105521160329)) (node (lf 15369543813) (lf 7527091331768779194412) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 1130494776941264932) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3506557) (lf 6789149506826970382372) (lf 42333143932939)) (node (lf 4362461225) (lf 1135019264605519888) (lf 4362461225) (lf 4362461225)) (node (lf 1062970472097415308) (lf 7896071253637961613364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943791) (lf 1130531062973005892) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 109962102112286) (lf 1153049060304551992) (lf 5838921751)) (node (lf 100617327796375) (lf 918826688060915742) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 9371954913417183887446) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 7969624018563054534664) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 88255274414891845003001860) (lf 864791194952532022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548349) (lf 7895981175048344272936) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1130485979371716622) (lf 1827031) (lf 1827031)) (node (lf 3211535) (lf 9076842994153359736840) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 7231871355800711905300) (lf 10000375941)) (node (lf 1417261) (lf 1134999473395925008) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 8265060173910305767468) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 1130537657895387172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046286980775231620) (lf 95668450738192) (lf 1044925280483409956) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 7084306414808068325404) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632368042000) (lf 9372080995515052818484) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577896691) (lf 129752774836304) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155863) (lf 864783498371137576) (lf 1153051260133146692) (lf 5973155863)) (node (lf 4362543159) (lf 819750793317302302) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 882790748243132424) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 7969660047360073564168) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88858040197222780681601030) (lf 918839882200670272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058205) (lf 7896017203845363302440) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 1130533258372415502) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 7969660049559096819724) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122439) (lf 3162467) (lf 1153040261795479572) (lf 1122439)) (node (lf 130304812884109) (lf 918829986595848208) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906181) (lf 9371756733043346669614) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429720636300764741676) (lf 1130533259983028262) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 139648916504592) (lf 828753596270444582) (lf 44531361898505)) (node (lf 99517816152213) (lf 7895990175650529263644) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482329) (lf 9298167919530025418806) (lf 16443482329) (lf 16443482329)) (node (lf 2023543) (lf 1130537661385048152) (lf 2023543) (lf 2023543))) (node (node (lf 10478020865789331144716) (lf 963864884029186092) (lf 8707908156658962727000) (lf 10478020865789331144716)) (node (lf 106115288719529) (lf 864791188308672542) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 140747891343368) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 1153011673687425032) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322024707295297670) (lf 1144024264971190339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 9371810772940340330536) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1130511268542185492) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 9076626823570268815372) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 1153003977508569102) (lf 548875)) (node (lf 7046766601) (lf 774704900767711248) (lf 7046766601) (lf 7046766601)) (node (lf 11953940561512800755778) (lf 7527055302971760164908) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15369543845) (lf 1044920335768289302) (lf 15369543845) (lf 15369543845))) (node (node (lf 109962438189188) (lf 3375481) (lf 972859988790345750) (lf 109962438189188)) (node (lf 131403384971431) (lf 900825483422728208) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 8265105211006091182126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 1130534360702631992) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925139) (lf 92369915805726) (lf 1044936275599687736) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 7896125283639350624284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856315822102) (lf 9298122893429356281928) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 9372058511608756486326) (lf 1130537662861443182) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 319523) (lf 819754099167117364) (lf 319523) (lf 319523)) (node (lf 2056381) (lf 1144026463994478622) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1062934733606715404) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 1153029265873731592) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 8560262105793049591822) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 123151745007632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646727) (lf 7379562415175108132908) (lf 1646727) (lf 1646727)) (node (lf 2023655) (lf 1130511269615927332) (lf 2023655) (lf 2023655))) (node (node (lf 42334217805837) (lf 3408255) (lf 8707610890496253411364) (lf 42334217805837)) (node (lf 3020234769) (lf 1144031961552699408) (lf 3020234769) (lf 3020234769)) (node (lf 1958111) (lf 8265042163909842763828) (lf 1958111) (lf 1958111)) (node (lf 16040960233) (lf 1130534361507938372) (lf 16040960233) (lf 16040960233))) (node (node (lf 118209782145159) (lf 117658683621406) (lf 1153056756886061112) (lf 118209782145159)) (node (lf 135801968320663) (lf 1144006672784883742) (lf 135801968320663) (lf 135801968320663)) (node (lf 729175) (lf 1130480481410842632) (lf 729175) (lf 729175)) (node (lf 1040507) (lf 5460875831733246869512) (lf 1040507) (lf 1040507))) (node (node (lf 125905692598437) (lf 963870381587218467) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389140541) (lf 6641611585233067819048) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 1130494775464869902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 1153052355618258952) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1153022669609173012) (lf 13221666949)) (node (lf 59926403964965) (lf 819749693805658128) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 9298122878036193493036) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 140754334023716) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 105564055535632) (lf 1107975676206120996) (lf 17043571204103)) (node (lf 8929043885775664726162) (lf 6420241642551826022428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 7527172402059630149686) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 134150821412944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5973155849) (lf 1134999476013858856) (lf 1098997064119550032) (lf 5973155849)) (node (lf 466999) (lf 963865983540641822) (lf 466999) (lf 466999)) (node (lf 778267) (lf 972862740790706184) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 675614716265152520) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059377319) (lf 1008911876090257472) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091037) (lf 7084369471799921393704) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 1130537656418992142) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 9076473701182937939980) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 1153055654958497812) (lf 11208417415)) (node (lf 1062952877763674252) (lf 1144009971319816208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 8264961095818015064110) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639757) (lf 1130537658029604902) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435957261) (lf 756694358065217564) (lf 1153029267886997542) (lf 5435957261)) (node (lf 134702591025317) (lf 7084360458003596869660) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449493) (lf 7896107289032050409536) (lf 16443449493) (lf 16443449493)) (node (lf 8523800631) (lf 140754334449752) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537312397) (lf 810743601377476654) (lf 9076861052532334362712) (lf 10537312397)) (node (lf 105565532897448) (lf 1008906378532012062) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956932425629850) (lf 1130484879725854732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 8560036922513145774088) (lf 17249067233) (lf 17249067233))) (node (node (lf 22542605918217) (lf 1135019267223158860) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325175) (lf 9298059825442386935848) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1130531059751780372) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 972854491232206860) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7969741115451901263886) (lf 1204357)) (node (lf 92919941079177) (lf 1008892084880637968) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512599404548) (lf 9371729710346070769708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 1071941933532561430) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3539321) (lf 140747555340310) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1144019866924613648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871693) (lf 9371954891426951331886) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 140749837656120) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 95668450738206) (lf 140749837041720) (lf 12147925125)) (node (lf 101717107957927) (lf 9371909845535072895004) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667287) (lf 9372081006510169096264) (lf 16577667287) (lf 16577667287)) (node (lf 7986815065) (lf 1130538762775740532) (lf 7986815065) (lf 7986815065))) (node (node (lf 1400995) (lf 918833290969448500) (lf 1400995) (lf 1400995)) (node (lf 2056383) (lf 1135030259721961502) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 1098963530625744908) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 1107960283043332104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 6789077440436839301140) (lf 4630618117)) (node (lf 3154485291) (lf 783718697226534928) (lf 3154485291) (lf 3154485291)) (node (lf 1761415) (lf 9298023798844391161900) (lf 1761415) (lf 1761415)) (node (lf 7047258185) (lf 1130522264732368932) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293049477) (lf 89620666875920) (lf 7969822192339821985828) (lf 95118293049477)) (node (lf 1369119578441187344) (lf 774704900767727644) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 53331750395977) (lf 8265060178308352278580) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198504) (lf 1130538759554515012) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 963870385950048390) (lf 138549404860446) (lf 1107993268392165444) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 864785690750451742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729161) (lf 698140414741495816) (lf 729161) (lf 729161)) (node (lf 2056427) (lf 7969633025762309292040) (lf 2056427) (lf 2056427))) (node (node (lf 125906229502117) (lf 1135007172595253302) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 7527055300772736909352) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 1130511268139532302) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 6789041407241773760524) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 8707745989688981749780) (lf 1543577607)) (node (lf 59926403915789) (lf 963864884028997648) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098123517960) (lf 9372080991117006307372) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943787) (lf 1130511269750145062) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879765196806) (lf 112161125400592) (lf 8781623046772594769956) (lf 9961448981879765196806)) (node (lf 64325255864341) (lf 7527046286976412385308) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 9371846809433940754486) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 17181139024) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261056277933621256) (lf 810742495423397932) (lf 1099005860212703312) (lf 1261056277933621256)) (node (lf 3825639465) (lf 819754091852234782) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 1062934733338279944) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 1153003977105915912) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875314855) (lf 1144019866924638272) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 698140415546802196) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 7969732107153134878732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1140924423) (lf 3342697) (lf 1153011674626949142) (lf 1140924423)) (node (lf 3154468903) (lf 918833285130780688) (lf 3154468903) (lf 3154468903)) (node (lf 13758980235) (lf 7896071250339426730030) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 140754334040102) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 140748629082150) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 7084369465202851627036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 7896125303430559924288) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204310421719) (lf 1130534363923857512) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551816850382935736334) (lf 864786790463569966) (lf 9003074085033454960744) (lf 10551816850382935736334)) (node (lf 499739) (lf 918839882200645662) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 7231952413996934955016) (lf 17249050817) (lf 17249050817))) (node (node (lf 7046766631) (lf 1008923970718318659) (lf 7046766631) (lf 7046766631)) (node (lf 1441187619047702584) (lf 9298077839840896450600) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1130534358286712852) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 8707836057283482812428) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 8560117990604973473806) (lf 1335431)) (node (lf 128104447402121) (lf 94560953024528) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369576645) (lf 8264952087519248678956) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 1130538756467507222) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3391869) (lf 9076843001849941131286) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1135017065582231568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 8264961099116549947444) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2089199) (lf 138001863278660) (lf 2089199) (lf 2089199))) (node (node (lf 2080563207) (lf 100066497314846) (lf 9076770962947600744504) (lf 2080563207)) (node (lf 135802505339063) (lf 810740295393411102) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038103) (lf 9298167931624653324364) (lf 14967038103) (lf 14967038103)) (node (lf 7852597305) (lf 5460866824533992112136) (lf 7852597305) (lf 7852597305))) (node (node (lf 55528894341157) (lf 1008905279020490804) (lf 55528894341157) (lf 55528894341157)) (node (lf 1400987) (lf 6641602578033813061672) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 140747891376140) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 9002983960264349253640) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 7231862348601457147924) (lf 9463472261)) (node (lf 11745452171) (lf 900812289282998288) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 8265042159511796252716) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257833) (lf 1130533259848810532) (lf 15638257833) (lf 15638257833))) (node (node (lf 774704907278172292) (lf 92361661374480) (lf 882795692287361060) (lf 774704907278172292)) (node (lf 3691421747) (lf 1008892084880654364) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 9298122882434240004148) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17181819112) (lf 118757658394704) (lf 17181819112) (lf 17181819112))) (node (node (lf 3825393685) (lf 774711505823563816) (lf 1153040265016705092) (lf 3825393685)) (node (lf 35737953558581) (lf 1008900880973791262) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272265) (lf 747682759421771784) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675216444) (lf 6051198663690790535176) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526037914533249156) (lf 900825489529700416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559213) (lf 9371729708147047514152) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1130522263255973902) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473693) (lf 6051198665889813790732) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 1044916484390387732) (lf 2617434119)) (node (lf 130303739125901) (lf 810743593928343568) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 7527082325669036064814) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 1130522264866586662) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 123156241842192) (lf 1153049058962374692) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 9371720694350722990108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443400389) (lf 9371864823832450269238) (lf 16443400389) (lf 16443400389)) (node (lf 139104664461493) (lf 1062968269717995608) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286299) (lf 900814494413422636) (lf 1099008059235991632) (lf 1286299)) (node (lf 532537) (lf 963869282075574302) (lf 532537) (lf 532537)) (node (lf 1827019) (lf 1098963530357309448) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 7969732104954111623176) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6715398561535624495238) (lf 1008916278633300040) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8523341879) (lf 7527136365566029725736) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1130494775867523092) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 7969822179145682452492) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 828744800177422358) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 1144013269854748688) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162635) (lf 7896107279136445759534) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906480301) (lf 138001057972280) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 900805692213452828) (lf 1153049059096592422) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 7379562406379015110684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269451923604) (lf 9371909865326282195008) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140204310323383) (lf 140754334580840) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86441664369572064459407374) (lf 963865983540641827) (lf 9076897092324469669996) (lf 86441664369572064459407374)) (node (lf 1007679) (lf 918844280247222302) (lf 1007679) (lf 1007679)) (node (lf 1843421) (lf 882790748511567884) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 9002839845076273135624) (lf 3162371) (lf 3162371))) (node (node (lf 3825541157) (lf 1135030262339436640) (lf 3825541157) (lf 3825541157)) (node (lf 141300197728441) (lf 9371909852132142661672) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 738675561106538518) (lf 16443580645) (lf 16443580645)) (node (lf 3408183) (lf 9076861010750892507148) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 6789077437138304417806) (lf 90117)) (node (lf 57727112224777) (lf 1144052852273938499) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 6715398563727063498796) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130511268676403222) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3342703) (lf 8560172038198548529174) (lf 900812293645844612)) (node (lf 61026049810447) (lf 1008906378532012048) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 8265060175009817395246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 1062950677531951160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3556941829) (lf 1134996726765027356) (lf 8707746009480191049784) (lf 3556941829)) (node (lf 65424633258007) (lf 8265042150715703230492) (lf 65424633258007) (lf 65424633258007)) (node (lf 12617996333166656897046) (lf 9298077857433082495048) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1144050111280234678) (lf 1130538762238869612) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1835200) (lf 1135002771931029550) (lf 1835200) (lf 1835200)) (node (lf 1548467) (lf 963882476215304222) (lf 1548467) (lf 1548467)) (node (lf 2072797) (lf 1044912086343442444) (lf 2072797) (lf 2072797)) (node (lf 3350935) (lf 8560172030501967134728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3457353) (lf 1062927584633421838) (lf 1089541)) (node (lf 828755251310133384) (lf 109955994861584) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026932878649892996) (lf 7896026213243641315372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577847527) (lf 828752501791981604) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 3539325) (lf 747687703466000420) (lf 24740957921293)) (node (lf 3154452497) (lf 1144026463994478608) (lf 3154452497) (lf 3154452497)) (node (lf 1958091) (lf 9371810779537410097204) (lf 1958091) (lf 1958091)) (node (lf 17114718439) (lf 1062957274601717828) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238650327059) (lf 109955995164702) (lf 9076861034940148318264) (lf 30238650327059)) (node (lf 135801968418983) (lf 963862685005709342) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 9372081014206750490710) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 8559919828922833928200) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 88255274414894044026257412) (lf 864791188510081078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575925) (lf 8264916056523206393896) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 738675560569667598) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 1153049057083326472) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 747678907372978196) (lf 11074117765)) (node (lf 3020251173) (lf 1144006672784883728) (lf 3020251173) (lf 3020251173)) (node (lf 57729259970569) (lf 9298077842039919706156) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1107975678689460260) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707908) (lf 98966985670672) (lf 1062939679261327396) (lf 918828892453707908)) (node (lf 12282388627) (lf 7379454319987958022172) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7379562420672666271798) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 138004547862608) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825377289) (lf 918826693899681832) (lf 1153052359644790852) (lf 3825377289)) (node (lf 4362543159) (lf 864786790262095902) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 1130511267736879112) (lf 1007709) (lf 1007709)) (node (lf 9445872513900345131196) (lf 1153002877594271752) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811120685952419553314) (lf 963875879145439267) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16980091061) (lf 8264952085320225423400) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1071941932995690510) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 8559955859918876213260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 8707908119275567382548) (lf 10134610055)) (node (lf 846771849111306380) (lf 963865983540641808) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 7379517380278345973806) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484331) (lf 1071947981182058534) (lf 16980484331) (lf 16980484331))) (node (node (lf 5435957263) (lf 139646432993296) (lf 8560118003799113007142) (lf 5435957263)) (node (lf 134702322573477) (lf 8264925057125391384604) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832836757) (lf 9371954895824997842998) (lf 14832836757) (lf 14832836757)) (node (lf 8523800691) (lf 1108004265991782488) (lf 8523800691) (lf 8523800691))) (node (node (lf 10478164980977407000588) (lf 1008900885470511148) (lf 9003056061838852423768) (lf 10478164980977407000588)) (node (lf 106115288703145) (lf 900819985864507422) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 140754333794312) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 6789149491433807593480) (lf 17249067261) (lf 17249067261))) (node (node (lf 1384489) (lf 963882481382768716) (lf 1384489) (lf 1384489)) (node (lf 12953575599) (lf 7527172394363048755240) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 85222083919892) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 1153022669072302092) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 738668409583337486) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 900805692213133328) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953832472922519257092) (lf 7895990184446622285868) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041038983332) (lf 1130531059885998102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 3408249) (lf 1044917583902015510) (lf 1138699)) (node (lf 105015105872015) (lf 918839882200645648) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 9298122879135705120814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648378493627318318) (lf 1098979474550980664) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 99516339626117) (lf 92363473354782) (lf 1062950674377605176) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 9298077833243826683932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 9371909869724328706120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913385) (lf 1108016360619688046) (lf 7986913385) (lf 7986913385))) (node (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 1564851) (lf 1008923970718318622) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 1130533258238197772) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 972852292208951304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 8781623034677966864398) (lf 4630585349)) (node (lf 1044936279962468488) (lf 138546786844688) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503909065) (lf 7527136367765052981292) (lf 15503909065) (lf 15503909065)) (node (lf 16577781927) (lf 90170356006948) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 9002758795676143108132) (lf 81000834017446539126980612)) (node (lf 4362444817) (lf 1135030259721961488) (lf 4362444817) (lf 4362444817)) (node (lf 1826959) (lf 9298059832039456702516) (lf 1826959) (lf 1826959)) (node (lf 17248936173) (lf 1098986071620747332) (lf 17248936173) (lf 17248936173))) (node (node (lf 100065692762246) (lf 117653516083230) (lf 972885277557784644) (lf 100065692762246)) (node (lf 7010591510958326464662) (lf 783720896249823262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 698136016694919176) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 5534662808028219293704) (lf 2072827) (lf 2072827))) (node (node (lf 99517145063557) (lf 963870386754863158) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074925) (lf 6715398561528040243240) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 828747553117241358) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 1153055654153191432) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 882786896194338836) (lf 13221798021)) (node (lf 3020201997) (lf 864785690750451728) (lf 3020201997) (lf 3020201997)) (node (lf 57730333745161) (lf 9371909854331165917228) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 828753601303609382) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 105557613084688) (lf 140748494864420) (lf 25840603766799)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 7896107283534492270646) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 138005084799056) (lf 2007157) (lf 2007157))) (node (node (lf 1261038683465875464) (lf 1144006675268616232) (lf 1108004263508508752) (lf 1261038683465875464)) (node (lf 35737953542185) (lf 1008901980485435422) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608356753915930) (lf 1130522262853320712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 7969669054559328321544) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196615) (lf 1135012670153392192) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 7379517376979811090472) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1107970730014720014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 1153003977374351372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3178857) (lf 6789140491931134230550) (lf 1237127)) (node (lf 8707709974640019669132) (lf 819754091852234768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 9297978763947629002798) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 1107976778201088038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957257) (lf 774708756574732316) (lf 1044926379995037734) (lf 5435957257)) (node (lf 134702591025301) (lf 7379508363183486566428) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482309) (lf 8265042170506912530496) (lf 16443482309) (lf 16443482309)) (node (lf 7986798679) (lf 1062977065811017832) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684861581) (lf 810743594935025710) (lf 9076897081329353392216) (lf 12684861581)) (node (lf 105565532881064) (lf 1135007169977434142) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810525) (lf 698140415009931276) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 8707610875103090622472) (lf 17249067201) (lf 17249067201))) (node (node (lf 57727112241189) (lf 1135019264605519939) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1062934734143586324) (lf 7852630117) (lf 7852630117)) (node (lf 3277107) (lf 1062926485121794060) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1153012773601722382) (lf 1335429)) (node (lf 128104447402149) (lf 1134992876326060048) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758963909) (lf 7379508371979579588652) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 1130534358420930582) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3187075) (lf 8560262110191096102934) (lf 13624254603)) (node (lf 1071952929991475342) (lf 918844280247222288) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 9372080992216517935150) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 140749837393976) (lf 17114718439) (lf 17114718439))) (node (node (lf 810733704834072708) (lf 95662008287262) (lf 8560262128882793775160) (lf 810733704834072708)) (node (lf 101717107957911) (lf 9372080982320913285148) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 8265105227498765598796) (lf 14564384919) (lf 14564384919)) (node (lf 7986815033) (lf 140754334679156) (lf 7986815033) (lf 7986815033))) (node (node (lf 1466531) (lf 963869287243235380) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 1144037459110920222) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 1130537656284774412) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 140746615816200) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 675621313334919188) (lf 2483200005)) (node (lf 11745468587) (lf 810740295393411088) (lf 11745468587) (lf 11745468587)) (node (lf 1892487) (lf 9371810775139363586092) (lf 1892487) (lf 1892487)) (node (lf 7047028777) (lf 1044925283906158628) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479093893) (lf 85766403489808) (lf 8560118002699601379364) (lf 112710479093893)) (node (lf 1369129474180055056) (lf 819740897712521244) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 44535388905489) (lf 9298077846437966217268) (lf 44535388905489) (lf 44535388905489)) (node (lf 140753462198504) (lf 140750642962500) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 117659959222406) (lf 138546787147806) (lf 140750642348100) (lf 117659959222406)) (node (lf 9076653869361651826838) (lf 900814488306286622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 1130485978969063432) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 8707502788712033533960) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 1135007169977540662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389107757) (lf 7895990182247599030312) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323098192) (lf 85221681266702) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375389) (lf 639588118269378572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 8781532965983954173972) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 1008900880973791248) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101532535098593320968) (lf 6715425586424339398702) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9224444023324234301610) (lf 91269867634726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 112155286855696) (lf 9076770951952484466724) (lf 11745222795)) (node (lf 64324987297813) (lf 7895981168451274506268) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352197) (lf 7896125297933001785398) (lf 14564352197) (lf 14564352197)) (node (lf 139104664576181) (lf 17181925456) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 819749701120606252) (lf 1108013059601662032) (lf 1269787)) (node (lf 3825639465) (lf 864790088797028382) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 1130533257969762312) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 6125057697579801018376) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100617059360903) (lf 918844280247222339) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523358271) (lf 9297978760649094119464) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 738675560972320788) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 1153011673955860492) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2751602697) (lf 3178861) (lf 9076545764274534137878) (lf 2751602697)) (node (lf 3154468879) (lf 963869282075574288) (lf 3154468879) (lf 3154468879)) (node (lf 1925323) (lf 8265006131814288850990) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 882806692436803640) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 8560262118987189125158) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7379517370382741323804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990910679371776148) (lf 9298077853035035983936) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 140204310421687) (lf 1130537662458789992) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960965571011592206) (lf 900815593925050414) (lf 9076861061328427384936) (lf 10551960965571011592206)) (node (lf 1007677) (lf 963875879145439262) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 1130494775330652172) (lf 8389369933) (lf 8389369933)) (node (lf 141304224555201) (lf 828737103596027912) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31338833174537) (lf 1135024764781297750) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575609) (lf 9371864816135868874792) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 1130537656821645332) (lf 7852564517) (lf 7852564517)) (node (lf 3473717) (lf 9002983962463372509196) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1153022669206519822) (lf 1204363)) (node (lf 101716168319113) (lf 95660598870032) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495621) (lf 9297969755648862617644) (lf 13490495621) (lf 13490495621)) (node (lf 16040927463) (lf 140747891458070) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 1153049058022850582) (lf 7453250302387237781643)) (node (lf 3154485289) (lf 1144024264971190288) (lf 3154485289) (lf 3154485289)) (node (lf 990904631520952460) (lf 9371765743541136310324) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718383) (lf 972885282054144068) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691241495) (lf 100060054863902) (lf 1153040264211398712) (lf 3691241495)) (node (lf 101717107859607) (lf 819747494782369822) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 9371954907919625748556) (lf 16577650839) (lf 16577650839)) (node (lf 7852466233) (lf 6789032397843495747592) (lf 7852466233) (lf 7852466233))) (node (node (lf 88253503491431971867082756) (lf 1135006073083625524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 2056363) (lf 7084324435803647606824) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 140754333827084) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 9076770936559321677832) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 738671708118220820) (lf 10000343173)) (node (lf 15772016811) (lf 918826688060915728) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 9298059827641410191404) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 1071946881670430756) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 92369915805712) (lf 7969876235535350530084) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 1134992876326076444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513254010118275088) (lf 9371909858729212428340) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17181802728) (lf 138003205521488) (lf 17181802728) (lf 17181802728))) (node (node (lf 5972877333) (lf 783718705078321192) (lf 9076843027138708570180) (lf 5972877333)) (node (lf 3825655861) (lf 1135001672419213342) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 1130494775062216712) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050138345532) (lf 6124985639985762959368) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113556504708) (lf 900825483422752832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 7084360464600666636328) (lf 12953559197) (lf 12953559197)) (node (lf 15101305049) (lf 1044920335231418382) (lf 15101305049) (lf 15101305049)) (node (lf 3490077) (lf 6789068428839538032652) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 1062930883168305172) (lf 9597689991)) (node (lf 103915460010125) (lf 819750793317302288) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 7896017207143898185774) (lf 15638143177) (lf 15638143177)) (node (lf 68726792429645) (lf 1044926383417786406) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1140973581) (lf 123151745310736) (lf 9076861023945032040484) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 6641611578635998052380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14161584277) (lf 8265105215404137693238) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 1130533263338471512) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269907) (lf 900814488306475052) (lf 1108015258624950352) (lf 1269907)) (node (lf 466985) (lf 1008905279020367902) (lf 466985) (lf 466985)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 8560027915313891016712) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486322024707362447522) (lf 1008916274136809539) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228243487) (lf 7896071247040891846696) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 828747553519894548) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 8560117989505461846028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111943) (lf 3162479) (lf 7969822184643240591382) (lf 110512261111943)) (node (lf 4228243471) (lf 864791188308672528) (lf 4228243471) (lf 4228243471)) (node (lf 59928820162629) (lf 8265042160611307880494) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 972878684984377400) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 918820090991370268) (lf 9076861025044543668262) (lf 1220629)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 1098999269854576788) (lf 9298167925027583557696) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140204310192311) (lf 1071986464089030764) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15101075613) (lf 1008901980485435427) (lf 1153056760375722092) (lf 15101075613)) (node (lf 417835) (lf 963880277192015902) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 1130511268005314572) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 9076626821371245559816) (lf 3187075) (lf 3187075))) (node (node (lf 2751766537) (lf 1135030259721961539) (lf 2751766537) (lf 2751766537)) (node (lf 17248559293) (lf 9298167911833444024360) (lf 17248559293) (lf 17248559293)) (node (lf 15638241477) (lf 747682760361295894) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 7231790287708884205582) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 675618014800035854) (lf 90119)) (node (lf 3825541129) (lf 85763920461840) (lf 3825541129) (lf 3825541129)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 85222218137622) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812293645844612) (lf 3482023) (lf 9076680872263355498518) (lf 900812293645844612)) (node (lf 61026049777679) (lf 1135007169977434128) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 9298077843139431333934) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 1130533261190987832) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 1134992876326379548) (lf 1153029269094957112) (lf 99516339626131)) (node (lf 65424633159703) (lf 9298059818845317169180) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 9371864833728054919240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 140754334613612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15033958556) (lf 1144009973803499566) (lf 15033958556) (lf 15033958556)) (node (lf 1548459) (lf 1008918473160097822) (lf 1548459) (lf 1548459)) (node (lf 1810589) (lf 1044920335097200652) (lf 1810589) (lf 1810589)) (node (lf 3416479) (lf 8707745983091911983112) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3539273) (lf 1071934784022380558) (lf 872488965)) (node (lf 1044936279962468516) (lf 112155286552592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1761481) (lf 8264961094718503436332) (lf 1761481) (lf 1761481)) (node (lf 1958119) (lf 1130504672546062372) (lf 1958119) (lf 1958119))) (node (node (lf 42333143965709) (lf 3359103) (lf 7969741127546529169444) (lf 42333143965709)) (node (lf 4362461201) (lf 1008923970718318608) (lf 4362461201) (lf 4362461201)) (node (lf 1663119) (lf 7527172400960118521908) (lf 1663119) (lf 1663119)) (node (lf 16040911023) (lf 1130533261996294212) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 112161125400606) (lf 9076897063737167347768) (lf 47832447049751)) (node (lf 105015642742935) (lf 1008898681950502942) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 9372081019704308629600) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 8707493781512778776584) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 99517413531813) (lf 918834384642424867) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575917) (lf 9297933724652820332584) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 1130493675953225742) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 9076861008551869251592) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 828743700665794580) (lf 13221601413)) (node (lf 3020251149) (lf 783720896249823248) (lf 3020251149) (lf 3020251149)) (node (lf 57730333810761) (lf 9371864818334892130348) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1130538757407031332) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 98960543219728) (lf 1071946878650286116) (lf 1171471)) (node (lf 16308953267) (lf 7527028272577902870556) (lf 16308953267) (lf 16308953267)) (node (lf 12470512451469747699730) (lf 7896071254737473241142) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 130852286480464) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972860937) (lf 1008898686447255592) (lf 1044953867785797712) (lf 5972860937)) (node (lf 3825655849) (lf 900815587817930782) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 85221278613512) (lf 761883) (lf 761883)) (node (lf 9445872513900345000124) (lf 6789077433839769534472) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811084653856798556166) (lf 963875884313002048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12684992669) (lf 9297969753449839362088) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 1130534357884059662) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 6789077436038792790028) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 1153049057888632852) (lf 11208351879)) (node (lf 1062952877763674276) (lf 1008901980485435408) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 7527091332868290822190) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 1130534359494672422) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 89620666892316) (lf 9076626837863919976486) (lf 1140957193)) (node (lf 134702322573461) (lf 9297942725255005323292) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443449541) (lf 9372080996614564446262) (lf 16443449541) (lf 16443449541)) (node (lf 8523800679) (lf 1130538760896692312) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164998020038606868) (lf 1135001675037114412) (lf 9076843038133824847960) (lf 10478164998020038606868)) (node (lf 105565532897460) (lf 918834384642424862) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 698136016963354636) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 747672310303211528) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 2751782949) (lf 963882476215304259) (lf 2751782949) (lf 2751782949)) (node (lf 17114341567) (lf 7896107275837910876200) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 972862741596012564) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 7969876222341210996748) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 7969732108252646506510) (lf 1106053)) (node (lf 89464347826474012186542088) (lf 918820090991050768) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 97926681079912863791333380) (lf 8264925065921484406828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1062934734277804054) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3424633) (lf 1062931982679932950) (lf 1006739467)) (node (lf 131403384938639) (lf 963875879145439248) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 9371909855430677545006) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 1130537659237564472) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537312389) (lf 94568939094046) (lf 1098979471933440056) (lf 10537312389)) (node (lf 93696104703966975552176150) (lf 9371864809538799108124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384979) (lf 9298167929425630068808) (lf 14564384979) (lf 14564384979)) (node (lf 7986913369) (lf 1130538762373087342) (lf 7986913369) (lf 7986913369))) (node (node (lf 1351843) (lf 864790088998453300) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 1135024762163740702) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1071941932861472780) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 1044909887320621064) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 8707908115977032499214) (lf 1409392645)) (node (lf 1044936279962452104) (lf 139646432690192) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430052487) (lf 7896071249239915102252) (lf 14430052487) (lf 14430052487)) (node (lf 1892519) (lf 137999715794980) (lf 1892519) (lf 1892519))) (node (node (lf 95118293049483) (lf 3506559) (lf 1153012775078117412) (lf 95118293049483)) (node (lf 4362412049) (lf 1144037459110920208) (lf 4362412049) (lf 4362412049)) (node (lf 1958031) (lf 9371846808334429126708) (lf 1958031) (lf 1958031)) (node (lf 17248936169) (lf 1130537660042870852) (lf 17248936169) (lf 17248936169))) (node (node (lf 117657878806662) (lf 123156241842206) (lf 1044942872669454404) (lf 117657878806662)) (node (lf 9076653869361651925158) (lf 810742494416699422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 1130481580922486792) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 6789041405042750504968) (lf 2089211) (lf 2089211))) (node (node (lf 125906229469349) (lf 1008906383028650038) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074909) (lf 7084333443002902364200) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 1130504671069667342) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424537) (lf 1153056753664835592) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3490139) (lf 7969876226739257507860) (lf 1105927)) (node (lf 7315234853) (lf 900814488306286608) (lf 7315234853) (lf 7315234853)) (node (lf 12101532535098593321028) (lf 9298167914032467279916) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15906726059) (lf 1130504672680280102) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 109955994902544) (lf 8560262117887677497380) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 7084324429206577840156) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 8265042165009354391606) (lf 16309215443) (lf 16309215443)) (node (lf 8389566579) (lf 135250333057104) (lf 8389566579) (lf 8389566579))) (node (node (lf 1261056277933637652) (lf 783720904101576748) (lf 140751984590928) (lf 1261056277933637652)) (node (lf 4362543157) (lf 1135002771930857502) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 1044920334828765192) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 8559964864919107715080) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338443943) (lf 1135012667535679552) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592311) (lf 7527091329569755938856) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1130538755930636302) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 6789140486433576091660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3211625) (lf 738672807629848598) (lf 1368199)) (node (lf 1062952877763625100) (lf 864790088797028368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679563) (lf 9371765740242601426990) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 1130538757541249062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389073414974177288) (lf 783715955829489692) (lf 1062940778772955174) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 7896017197248293535772) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832672917) (lf 9298059838636526469184) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 1130533264412213352) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832345229) (lf 819750800632234030) (lf 1153056759033544792) (lf 14832345229)) (node (lf 516157) (lf 1144014369366392862) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 738675560435449868) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 9002758780282980319240) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3825541159) (lf 1144026466477916236) (lf 3825541159) (lf 3825541159)) (node (lf 1144019871287656622) (lf 7896125290236420390952) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315693637) (lf 1130533258775068692) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 140746884251660) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 828740402130911246) (lf 1138823)) (node (lf 101716168335497) (lf 1144000075715018768) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907840344261) (lf 7527082324569524437036) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1130537656955863062) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3219847) (lf 9076770944255903072278) (lf 11476787339)) (node (lf 1071961176664260750) (lf 963880277192015888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 7084369478396991160372) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958119) (lf 140754334187576) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 98966985670686) (lf 8781623057767711047736) (lf 1237015)) (node (lf 105015777091751) (lf 774711497837576222) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 9298122895628379537484) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 140754334695542) (lf 7986683961) (lf 7986683961))) (node (node (lf 1351717) (lf 963869282075697204) (lf 1351717) (lf 1351717)) (node (lf 1466523) (lf 1144052852273938462) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 1107970729880502284) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 8560262102494514708488) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 7969669061156398088212) (lf 4630683653)) (node (lf 11611234443) (lf 819747494782369808) (lf 11611234443) (lf 11611234443)) (node (lf 126458200129670) (lf 7527172396562072010796) (lf 126458200129670) (lf 126458200129670)) (node (lf 13282128667113555558440) (lf 1130531060825522212) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835717) (lf 10938990608) (lf 8707691955289546227748) (lf 112711552835717)) (node (lf 1369129474045837328) (lf 900805692213149724) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 53331750395921) (lf 9371864822732938641460) (lf 53331750395921) (lf 53331750395921)) (node (lf 15973843176) (lf 140754334285892) (lf 15973843176) (lf 15973843176))) (node (node (lf 963870385950048390) (lf 139648916504606) (lf 8560262135479863541828) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 918828887084204062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 738675560167014408) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347548) (lf 1152999579059339272) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113757855906) (lf 1144014371850010678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389107741) (lf 8264925063722461151272) (lf 8389107741) (lf 8389107741)) (node (lf 15101321433) (lf 137998239399950) (lf 15101321433) (lf 15101321433)) (node (lf 3391773) (lf 7969633027961332547596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1153029266679037972) (lf 1543626759)) (node (lf 95119232770189) (lf 1135001672419213328) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 7084360467899201519662) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 137999850012710) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 117658683621392) (lf 1153040262869221412) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 8264916049926136627228) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449555) (lf 8265060179407863906358) (lf 16443449555) (lf 16443449555)) (node (lf 16443662517) (lf 1044953871208480856) (lf 16443662517) (lf 16443662517))) (node (node (lf 237595) (lf 864785697394393132) (lf 140753058463824) (lf 237595)) (node (lf 466997) (lf 900818886352863262) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 1071941932593037320) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 6789140484234552836104) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875364007) (lf 963880282359513160) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 9371765736944066543656) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1130493676355878932) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 7231952416195958210572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899086345) (lf 3195245) (lf 1153012774138593302) (lf 4899086345)) (node (lf 4228243495) (lf 1008905279020367888) (lf 4228243495) (lf 4228243495)) (node (lf 1663115) (lf 9371810776238875213870) (lf 1663115) (lf 1663115)) (node (lf 16980484301) (lf 1130511270958104632) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 864776894858919964) (lf 8781623047872106397734) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 7896026204447548293148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691476) (lf 9371864829330008408128) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 135805995245751) (lf 1130538761970434152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960982613777399830) (lf 918829986595848227) (lf 9076897090125446414440) (lf 10551960982613777399830)) (node (lf 516147) (lf 1135012667535654942) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 828747552983023628) (lf 6241755165) (lf 6241755165)) (node (lf 17248821441) (lf 7969822176946659196936) (lf 17248821441) (lf 17248821441))) (node (node (lf 57728185999399) (lf 1135024762163740739) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559295) (lf 8265105207707556298792) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 140747891441684) (lf 6778560549) (lf 6778560549)) (node (lf 3506485) (lf 9076770938758344933388) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335435) (lf 3375433) (lf 1153029266276384782) (lf 1335435)) (node (lf 128105521160357) (lf 98959536406544) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369609413) (lf 9371756731943835041836) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 140754333909014) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3441021) (lf 9076861016248450646038) (lf 1155085)) (node (lf 4362461229) (lf 963882476215304208) (lf 4362461229) (lf 4362461229)) (node (lf 1062970472097464460) (lf 7379562419573154644020) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958063) (lf 1130522266879852612) (lf 1958063) (lf 1958063))) (node (node (lf 5838725143) (lf 105564055535646) (lf 9003056044246666379320) (lf 5838725143)) (node (lf 135802102669479) (lf 864783491727163422) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 9372081008709192351820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7047159865) (lf 7231754255613330292744) (lf 7047159865) (lf 7047159865))) (node (node (lf 88255274414894044227608610) (lf 1144013272338382900) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2056347) (lf 7379472340983537303592) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 698139315632504846) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 1153040260990173192) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 8560027921910960783380) (lf 11074084997)) (node (lf 15771984011) (lf 963862685005709328) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 9371846803936382615596) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 1130534359360454692) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891447050372) (lf 94568939094032) (lf 1153029267752779812) (lf 918828891447050372)) (node (lf 12282405043) (lf 1144000075715035164) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791060496) (lf 9298167918430513791028) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1990771) (lf 127553751547984) (lf 1990771) (lf 1990771))) (node (node (lf 3825393673) (lf 810740302842593320) (lf 1153049061109858372) (lf 3825393673)) (node (lf 3825655861) (lf 1144008871808172062) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 828747552714588168) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 6789068426640514777096) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 918839882200645667) (lf 1368103) (lf 1368103)) (node (lf 16980123837) (lf 7379508369780556333096) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 1130531059349127182) (lf 17248821469) (lf 17248821469)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 140747421122580) (lf 10134560903)) (node (lf 130304812884133) (lf 864786790262095888) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270217) (lf 8264952088618760306734) (lf 14564270217) (lf 14564270217)) (node (lf 68726792429613) (lf 1130531060959739942) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44531361898509) (lf 138549404860432) (lf 1153051257985663012) (lf 44531361898509)) (node (lf 101716973740197) (lf 7379481341585722294300) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443400341) (lf 9298122883533751631926) (lf 16443400341) (lf 16443400341)) (node (lf 16443547829) (lf 1071975468972752984) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269899) (lf 918828892922937388) (lf 140753326932048) (lf 1269899)) (node (lf 106115288719541) (lf 1135006070465789982) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 1107970729612066824) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 8707601867903835865096) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486285992611741450374) (lf 1135017068199903304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341871) (lf 8265006128515753967656) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1130504671472320532) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 8707691942095406694412) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261111941) (lf 3211631) (lf 9076626829067826954262) (lf 110512261111941)) (node (lf 7449468943) (lf 900819985864507408) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 9298059828740921819182) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1130522266074546232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1946329107) (lf 963859940924637212) (lf 882806687403638840) (lf 1946329107)) (node (lf 31339772698647) (lf 9371810766343270563868) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 9372081002112122585152) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 1130534364192292972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1573020) (lf 1008901984982138926) (lf 1573020) (lf 1573020)) (node (lf 417819) (lf 1008916274136809502) (lf 417819) (lf 417819)) (node (lf 16980386013) (lf 85221547048972) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 1153022668803866632) (lf 3195139) (lf 3195139))) (node (node (lf 7046766629) (lf 1144037461594194016) (lf 7046766629) (lf 7046766629)) (node (lf 17248559289) (lf 9371954888128416448552) (lf 17248559289) (lf 17248559289)) (node (lf 15638241445) (lf 1130494776001740822) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 666610815545278478) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3408193) (lf 9076473702282449567758) (lf 548871)) (node (lf 7046897705) (lf 756690501989793808) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 7379481350381815316524) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 137998776270870) (lf 16443547813) (lf 16443547813))) (node (node (lf 109962438189190) (lf 3252619) (lf 1153029266813255702) (lf 109962438189190)) (node (lf 96218744414351) (lf 1144014369366392848) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 9371864819434403758126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324271) (lf 1071957876786708536) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537312403) (lf 1144000075715338268) (lf 972878680488017976) (lf 10537312403)) (node (lf 93694038668630720082395158) (lf 9371846795140289593372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104419557713788950) (lf 8265105225299742343240) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1144050110474928310) (lf 1099009161364930670) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 303139) (lf 1144009971319988270) (lf 303139) (lf 303139)) (node (lf 1548443) (lf 1135019264605519902) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 1130531059214909452) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 9076680864566774104072) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 140747018469390) (lf 1409359877)) (node (lf 1044928033423917192) (lf 117653515780112) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1892553) (lf 9371765739143089799212) (lf 1892553) (lf 1892553)) (node (lf 16040911015) (lf 882795697320525860) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3383707) (lf 8560036937906308562980) (lf 42334217707533)) (node (lf 4362444841) (lf 1135024762163740688) (lf 4362444841) (lf 4362444841)) (node (lf 16040681615) (lf 7896107282434980642868) (lf 16040681615) (lf 16040681615)) (node (lf 17114718383) (lf 1071964473856475204) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 112155286855710) (lf 1153055657374416952) (lf 118209782145171)) (node (lf 135802505322663) (lf 1134999473395925022) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 698134917183275016) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 1152998479547695112) (lf 1024123) (lf 1024123))) (node (node (lf 95119098552453) (lf 918834390481076278) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575901) (lf 9371720700947792756776) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 747682759824424974) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 1153051256106614792) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 7969822183543728963604) (lf 11074183301)) (node (lf 7315234859) (lf 810742494416699408) (lf 7315234859) (lf 7315234859)) (node (lf 48933703852041) (lf 8265105209906579554348) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960491) (lf 140748495478820) (lf 7449960491) (lf 7449960491))) (node (node (lf 17043571204107) (lf 100066497314832) (lf 1098968476817162276) (lf 17043571204107)) (node (lf 16308920467) (lf 9297915703657241051164) (lf 16308920467) (lf 16308920467)) (node (lf 1761491) (lf 9371810780636921724982) (lf 1761491) (lf 1761491)) (node (lf 16577880275) (lf 138004682096720) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155861) (lf 1008898681950724136) (lf 1062968266563715152) (lf 5973155861)) (node (lf 3825655849) (lf 918829986595848222) (lf 3825655849) (lf 3825655849)) (node (lf 778323) (lf 137997836746760) (lf 778323) (lf 778323)) (node (lf 9445872513899808129212) (lf 7231799291609604079624) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120682653817520134) (lf 963875879145463872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980091053) (lf 9371756729744811786280) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 1098963530759962638) (lf 827427) (lf 827427)) (node (lf 3490079) (lf 675616915288408076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171591) (lf 3309923) (lf 9076861015148939018260) (lf 1171591)) (node (lf 1062944631225090188) (lf 1135002771930857488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 7896026214343152943150) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726061) (lf 1098969578946330662) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361882121) (lf 85766403506204) (lf 1153022670817132582) (lf 44531361882121)) (node (lf 101716973625493) (lf 9371729701549977747484) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564237461) (lf 7527172407557188288576) (lf 14564237461) (lf 14564237461)) (node (lf 8523800663) (lf 140751985139800) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164998020038606860) (lf 1144008874291871788) (lf 1153049062452035672) (lf 10478164998020038606860)) (node (lf 101717040857256) (lf 963870381587218462) (lf 101717040857256) (lf 101717040857256)) (node (lf 1663131) (lf 698139315498287116) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 7969741112153366380552) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 31338833174565) (lf 1008918473160097859) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292335) (lf 8265042157312772997160) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1044920335634071572) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 1153029266142167052) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 747675608838094862) (lf 1138821)) (node (lf 101716168335525) (lf 963856087935844368) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940559313576148996) (lf 9297942734051098345516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 1130533258909286422) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3449251) (lf 1107967979624726550) (lf 9597722763)) (node (lf 855780147877691534) (lf 1008911876090232848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 112713566560397) (lf 9298167915131978907694) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 1130538758749208632) (lf 1958123) (lf 1958123))) (node (node (lf 12147990677) (lf 94562496643102) (lf 1107986671322398776) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 9298122869240100470812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967054551) (lf 9371954905720602493000) (lf 14967054551) (lf 14967054551)) (node (lf 7986913337) (lf 140754334629998) (lf 7986913337) (lf 7986913337))) (node (node (lf 1368227) (lf 900818892459933748) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 1144031961552699422) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1130534357749841932) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 1062924286098538504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 9076861011850404134926) (lf 2483134469)) (node (lf 1400875) (lf 774711497837576208) (lf 1400875) (lf 1400875)) (node (lf 1892567) (lf 8265006130714777223212) (lf 1892567) (lf 1892567)) (node (lf 1908841) (lf 972867689868099620) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 3539327) (lf 828752496758816804) (lf 112710479093899)) (node (lf 1369129474180087848) (lf 1144052852273938448) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 130856783528078) (lf 7896125296833490157620) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248919785) (lf 1107993270875504708) (lf 17248919785) (lf 17248919785))) (node (node (lf 117659959222418) (lf 123151745310750) (lf 1062957271447371844) (lf 117659959222418)) (node (lf 9076653869361651925142) (lf 819749693805658142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794713) (lf 698139315229851656) (lf 794713) (lf 794713)) (node (lf 2056435) (lf 639585919246123016) (lf 2056435) (lf 2056435))) (node (node (lf 99517413499013) (lf 1008906378532118582) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 7379481348182792060968) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 882790748645785614) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490073) (lf 5534662810227242549260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3539291) (lf 8560172037099036901396) (lf 1006706695)) (node (lf 7315234829) (lf 918828887084204048) (lf 7315234829) (lf 7315234829)) (node (lf 12101460473106039078920) (lf 9371954890327439704108) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040943819) (lf 882796796832153638) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448974183116652550) (lf 112155286593552) (lf 8707836070477622345764) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 7379472334386467536924) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 9298059833138968330294) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 138005219033168) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261056277933637640) (lf 810742501865848876) (lf 1062977062656868432) (lf 1261056277933637640)) (node (lf 4362543157) (lf 1144009971319816222) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130531058946473992) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 9076473698983914684424) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100616656707719) (lf 1144019869408149568) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592303) (lf 7896026211044618059816) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 140754333843470) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 738667310071709708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3309929) (lf 9076536757075279380502) (lf 1122313)) (node (lf 1433647) (lf 900818886352863248) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 7379562416274619760686) (lf 15772262603) (lf 15772262603)) (node (lf 16980484325) (lf 140748629696550) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1071947978161913894) (lf 1204243)) (node (lf 6936804533563976614036) (lf 9371756723147742019612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 9371846814931498893376) (lf 16443285653) (lf 16443285653)) (node (lf 69826975031351) (lf 1071984265065775208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117414155484147122316) (lf 864786796906020910) (lf 8781713156148537688168) (lf 8117414155484147122316)) (node (lf 499763) (lf 900825483422728222) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 1130493675819008012) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 1153012773199069192) (lf 17249050849) (lf 17249050849))) (node (node (lf 2751782921) (lf 1144026463994478659) (lf 2751782921) (lf 2751782921)) (node (lf 1581121) (lf 8265060171711282511912) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1071941933398343700) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 8560262104693537964044) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 7969822180245194080270) (lf 1204359)) (node (lf 128105521160359) (lf 92361661333520) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713432342661) (lf 7896017206044386557996) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1107970730551590934) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3375485) (lf 1153040261929697302) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1008916274136809488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 7379517383576880857140) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 107762542051396) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080563219) (lf 98960543219742) (lf 9002983986652628320312) (lf 2080563219)) (node (lf 105015777091735) (lf 783718697226534942) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 9371909871923351961676) (lf 14430134423) (lf 14430134423)) (node (lf 7852597337) (lf 5239505895649074839560) (lf 7852597337) (lf 7852597337))) (node (node (lf 29140078370853) (lf 1008905283517022260) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056371) (lf 6420241649148895789096) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1130538755796418572) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 8707836055084459556872) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 1153003977911222292) (lf 4630814725)) (node (lf 15772000427) (lf 864783491727163408) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 7896107278036934131756) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1062939682415673380) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552966797) (lf 4496539664) (lf 9076626836764408348708) (lf 112711552966797)) (node (lf 1466419) (lf 963856087935860764) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 8265105214304626065460) (lf 53331750363153) (lf 53331750363153)) (node (lf 17181819116) (lf 118753162035227) (lf 17181819116) (lf 17181819116))) (node (node (lf 1543675913) (lf 139646432993310) (lf 8707836088069808390212) (lf 1543675913)) (node (lf 1515577) (lf 963864884028997662) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 1130493675550572552) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675347516) (lf 5534689829625983565832) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412490009117514285188) (lf 1144014369366499382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559221) (lf 9297942731852075089960) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 972862741193359374) (lf 17248821471) (lf 17248821471)) (node (lf 3440925) (lf 1152999579327774732) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 972858889278717972) (lf 2617368583)) (node (lf 130303739125925) (lf 1144008871808172048) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 7379508373079091216430) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478797) (lf 972868789379727398) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667109314694) (lf 117653516083216) (lf 8707908128071660404772) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 9297933718055750565916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352149) (lf 9298077847537477845046) (lf 14564352149) (lf 14564352149)) (node (lf 16980549861) (lf 1130531064315183192) (lf 16980549861) (lf 16980549861))) (node (node (lf 253979) (lf 864785690951942188) (lf 1071986461069115472) (lf 253979)) (node (lf 4362543145) (lf 918833285130780702) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 1130534357481406472) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 738665111048454152) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005338427527) (lf 963880277192015939) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309023) (lf 7379562412976084877352) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 747682760227078164) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 828739302619283468) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899282953) (lf 3244397) (lf 7231952421693516349462) (lf 4899282953)) (node (lf 3154436111) (lf 1135006070465789968) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 7527172397661583638574) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 101165472284728) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 900809546141335580) (lf 8707908129171172032550) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 9371765730346996776988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070428668052) (lf 9298122889031309770816) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140204310323415) (lf 140753058881640) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960982613777399822) (lf 918829992434565166) (lf 9076870070726705397868) (lf 10551960982613777399822)) (node (lf 516123) (lf 1144019866924613662) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 1130504670935449612) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124213952) (lf 8560117987306438590472) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 57727112241161) (lf 1144031961552699459) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559225) (lf 9298122875837170237480) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 140754333892628) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 9003056020057410568204) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 972855590743834638) (lf 1335443)) (node (lf 128104447385737) (lf 100059182252048) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758931077) (lf 7379517379178834346028) (lf 13758931077) (lf 13758931077)) (node (lf 1908967) (lf 747687708499165220) (lf 1908967) (lf 1908967))) (node (node (lf 24740957888523) (lf 3473789) (lf 1153056754604359702) (lf 24740957888523)) (node (lf 3154485265) (lf 1008918473160097808) (lf 3154485265) (lf 3154485265)) (node (lf 8707854107422429315212) (lf 7527136372163099492404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 1044942876092203076) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691175943) (lf 105557613084702) (lf 9076843020541638803512) (lf 3691175943)) (node (lf 135802102669463) (lf 900812289282998302) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 9298167937122211463254) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825528) (lf 630578719991365640) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88255274378863047984037892) (lf 1144013269854871604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227824150015983770) (lf 7527046293573482151976) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 698140415144149006) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 8707908112678497615880) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 1153011674492731412) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1008898681950502928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 7896125292435443646508) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638012073) (lf 1098968479434702884) (lf 15638012073) (lf 15638012073))) (node (node (lf 918828892453707914) (lf 94562496643088) (lf 972867685371740196) (lf 918828892453707914)) (node (lf 12148170899) (lf 6346436651858344083484) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791027728) (lf 9371954894725486215220) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986913395) (lf 138004279394384) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877321) (lf 819747502097350696) (lf 9076861041537218084932) (lf 5972877321)) (node (lf 35737953558569) (lf 810743593928343582) (lf 35737953558569) (lf 35737953558569)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 666607517010395144) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30239724216359) (lf 918839888039215168) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 7527082322370501181480) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 1062934733740933134) (lf 17248821465) (lf 17248821465)) (node (lf 3359007) (lf 666609716033650700) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 8560262109091584475156) (lf 11208302727)) (node (lf 130303739076749) (lf 900815587817930768) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 9297969756748374245422) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 1062940781927301158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140973577) (lf 138546787147792) (lf 1153055656032239652) (lf 1140973577)) (node (lf 134702591025331) (lf 7527055294175667142684) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832836805) (lf 9371909859828724056118) (lf 14832836805) (lf 14832836805)) (node (lf 1135041812513980596) (lf 1130534362850115672) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286173) (lf 963864889196724268) (lf 140753461166160) (lf 1286173)) (node (lf 101717107974313) (lf 1144013269854748702) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 1130538755527983112) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 9002749773083725561864) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322021408760414342) (lf 1135017065582231619) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8523341855) (lf 9298023796645367906344) (lf 8523341855) (lf 8523341855)) (node (lf 1089999768121016482) (lf 882790749048438804) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3522857) (lf 9002839847275296391180) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92368171745412) (lf 3244399) (lf 1153022669743390742) (lf 92368171745412)) (node (lf 25841409253391) (lf 918834384642424848) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 9371846805035894243374) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1044936279022436408) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465171) (lf 963856087936163868) (lf 7969876246530466807864) (lf 29139004465171)) (node (lf 65424767508519) (lf 7527172387765978988572) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 7896125307828606435400) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280365782) (lf 1130537662727225452) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1835164) (lf 1008901980485607470) (lf 1835164) (lf 1835164)) (node (lf 94905178124558540946620442) (lf 1135017065582231582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 137998105182220) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 882780299124572168) (lf 3219847) (lf 3219847))) (node (node (lf 31338833158153) (lf 1144037459110920259) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 9372080988917983051816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1130504671606538262) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 8559955861018387841038) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p40045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e422b85fb084610d426384ed091e146628c8568a5c700ac20752e184ee402a96fc4250dfd4ae686192d9217e187c95c92cba59642ba95cd0c325b24ae296ec7b50f814b6e11d839ea4b7496c40a52d98c3e116c21a85130a2241b4864805125aa1e5c3ca880310a2220c3ed92d92146062430c8305038d4b6630f845b086a1444864851320da063c09e90af042e0774137869d218a191430a868aa5af188490e52d38056009c96952d580f204dc01592d3a0764b4627390b8a59f1ab486552cd84ee0712965d21d027e41b2964c149215d4b1e09d903aa57f4afc29d52c5828a40ea961c06b027a41b2960c7030e0a188c24552bf8b7e432a95ec27903894aee20085f1081d4ae60a490bea56f131c28e52b58d8218142ef52b3895a4312958c041255f05a493652ad860a4a42955c029004a3f3a954c8510f294a9e02e8084a54b18a4199c06108690cc6198838b06654a8e01c9276a54317e4320523d830e48f294fc0610c4a143c21a529183124a4294ec03d00c2021294dc7d92533221c3d152978a2610d294ac011001a04aa949c00d02594a463098059038d4a3e11082f988ce021a17ac2f907060bd28e6c06d23994a362d286990eb147661f591d8826700e403f8015017904be0998017025d4a2e0c6804303654a260788112a50f15ec2505285913e1f8e44287e2a50718240dd528189b615a293fc08f017149f636086dea2a31b0430286dea2930f9c1954ff7a29245447fb91449fdf03c40964fdb9fde3f647ed87171fbd45468a491089fef1c6c8a84ff3900621c27f7cff71fe61c647f74ff78e3a1c6c7fb419f830e00bc128819ea29349f48a48719220d49f638e8717221949ee08782f2a4f3023c06b5277811e02f2383c72d0e561dda381c7030baa1c1a93ac18f03c318ac0f0527387c64772400c8af06fe20444005271861622ac3fdc88f0ff549be2688585020e13d2936c08f017549ae0ae8159017549a626486c8a4cf064411a8020a4cb0bfc0e3516b8032177a892d1250e321c5c88c5125a24a1c748b55263857a0e7a930c70f0e1a444a92fc18f0c4e177a92ec80f0f1d1f3603c87cd24b722543c847e9910e1fa292cc635038a495e407886a90672144419525591261f92929c70b1d9d4946119828e9be73a341668df2a49f177c39786c70ad122661a4835919851e1644c8785249b21542d6488d913a1c843c3c7871119492e2b78734a49310042065247830e067a39bc7270e6d491602e80808e6b1c9c39a52438e4e0ebc39b46c38e5e1b0a920c4010bce10ec206523f8f3a1f3a361c6c30ad148f616685e90066068291dc233012a035a061c6db0e8902fe05f800f018548e62c08413093548de39685a30df61d7291ac15707ae046c0ba52338dae1b442ef52318e521b9c3a6522f8766197c39d522d90b6217440647478e5a0f942cf876d0eba188c1de857d0e8e150632480888917167c9164487890e1504245522d8e5a1db4915c3e50ebd48a62cb8157023a05cc913c505244b47143e1477f8b0e1d1a044c72b0e8a1d1c36085ff0bbd021e044800d010d1df6005877f0ef9488e2d787532443229442947ad911e1eb290fc3eb0ec148760c7831b042e077a90dc5e9033d48661f4875aa42f144421a44eb89b213ac2b45215812a0a1c06b5213830615fc0be5211858a0e7a907c61f0869483615e832ca413482406b520ba416441c8848711221d482e90591450e2a454a905c71d0e26452a904c01b0259481e2df8182a38f05648e3502981e204c280cd01920521c4c80b50198e2a1c4480c47618e5a1d82902c18d00960082901c4c70ad148062c08568a3ff08cc131487b912621ea6e1cdc51b8615a28fec6090096108a8fdc851103147e6095801b01ad47de44a87cca3eb1b0438247d385960d923c1c7830fa5026e0ae809aa3e746fc20751c78ad20e240b747bfa38e1efa8f8c6250c5a0a428f7c57b23db11b424d51e1a3c21efa8f5c68505291e363df878d10a616ba8f4c6a723c5479e0c781e0a3cb03c409551e388da12ba8f0c8a710a5477e0868107004147761198294a3b7160427951d98e5a1694353875ea3af063c31681e099f71d8c3b58cfaa3ab205c3cec8870f3921de4438876a3a715ec24d51d18e561d1a8e7c8951029473631681de800f001c00085ed0cc2103443b8887102d20e64538838a3971ed442a47e191361f828e4d18b10a9471e45388969083217442051c58f0e20f28e1c81910a21f428e0c3b923591d6e396875aa37f205444a886ca37b1b3c1d78738a37708cc14851b98b9a1c028dbc789114146d604e8655235946ce4528896a3530eb48d451b1866a0e4c14c51af8322064c1cf51ad846609a28d5c72b078e1a043a451918e4e46428d4c7270aee1b3c39c51a7a3260fc28d2c8070f6b226c3da51a3834a46861df8262a33f0ea41d28c3a8fdf226c3f7519d81f61b2c27a519b857a465a8ccc3a9074e2c128cbc233077e0e7a8cac1550aee05928c9d18b100d46462bb873890c31f2c407c8930fa91e2e3c5880e8ef71dec43085caa31f03c4010518d898e13d28c5c89b113146264029187914e1efa8c2c8ad0f8f21743e348a5914e22928c1c3bf04c91eee45288a710091e263c487baa30305542b883a702c945fe0ab859307a205d22d9c46f093116c62d9853d0b6145f632983990ad1) (ReplayFast.packedGroup 6 0x186435f85cb0c8a431425484a309af135c2b447df80e243042f885fb2172110485f84010bee430c2fc90c70bc2077c02981890c3e10dc7168e2b086a485c2d0850d2192186435f81c70fae225409b88632076172c27186450ad2128c86245f1a182187c03884371c5a38ac2f890bf088242e409f906d00d610d42d085170fbb4c2c96247d5895615a22f8c1df0312014c3d190c90c32071c3eb889510c643043ea806b20da04dc81d84e909ce431c85c86bf0be210049a047d583be062402987a3219218640e387dd1006220c03884372182187c7168e2b086a4a5c2d0850d20da04dc81d84e30ad21294251900b218a09dc99347a380e210dc860861f041a41b497681df00a6062486092170012019c97081c0841b01ac28d843480131f6444387a30faa224c3f287d7112a20540ef80532182485c9698015001a01ac033906d2016037c13b80cf056200240468241026e3f3c81d816909ce4b9406090b908ee10420efd2c3066e430430f8071086e428c0368217243a41b40ef92c71eae08343ef8811104a22e422952d98d16172c43e889510c54b1e0ef807700e122e6042803b258d077e45c8f572586430430f8071086e085c95090c700da063c0ef831d21921c349a348b980da430430f92c300e210dc10b92a1218e063c0ef831d21921afc0ee826f25ea190496c90b90d3a17dc20090c521861854322868b10fa225443185cb00ea22e2961d0af2586018498e90bf028e4cd401d903aa63b43049618061252e4cb2985c049084613b499e52c3a15e3d5c961930b215e3d5c8608071263a431c38790c9242e42fc22090b904464bd298ec071086e430430f930b0bf2088c32052238b22488a985c071086e430430f806d26160fe410c86410bf24c7c8608071086e42bc94b931ca6173d5c860806d261642ba993d3270d154d1e94790bea68b057c9a1c3ef02f94d062e59327a1961ab43579326a67f05b405c4875912a21d299ec46d0ad14cae01f80848f3f224c3cf487f910e21fa40cc24f0bda120498445c780e210dc86086410bc217dc861824f09024cac40c885110f2198432285c6a6774954158533989ce40ec99bc13720d94cd6038843701014b3e0c492cea66700ec04253318d161f744018882a65717ec85c85e1006a1042994c277038a1f6444387a32656033c0469328a65f00e47e7532da15e01c421b931b20d94cae06d9329a5123f3a96ac03f01011ff645387fd06fd12862c084a080e301c4033900b00c23d5c035906d00da428c02692ed031207bc06f827725aa1e5442887db259a070430c861705f6432486285110d321c0a993d0c50c8a430a966c18903de4b32992c59d0b814c8e36086fea62f078c0434071a18201c498b8f56a6374c6c0405321831e473298ed31d20d94c6601d8080a62f187c22f9317252e4c64857822125424bd498fc085007613da98cc61f08be10d498b851b21924a5c38a90bea62f117c98a906d215e4c5c90b9318a63b021498dc03b027240ea98cd06d215e432409c870f207613ee27490c689ef13dc2a784faa62f050485f531382764c4a98ac221010d4c4e81d9311807601fa983c5df04761a4414a5305807201fa967c1c50566495692a87d4a51300e404045c7a59e43121fcc621043211949794071a182171c1fc930b215e01c4983906d252e42fc0a2903b00824c1494490c6a60b17ac2f890c3260a42e2983c0df260e402a96cc21725ea4b62981c04526054b9627384e925ca42e2987c36302f94bf628a92fca61b0c7c1b4526583124992985c13d029241b494b90bea6131914330428b82d202ea038c07300e20a2c1fcc0e51f9d0a2e14583f8a5ff05a40be428ba5fe432414590a30c3206247168e2b260e41b493c826f094a12ac0e287d7112a205494b90bf25ce051485c903b0bf6011422b8423092a4a0294bc61f252d4c1e30f8e2d1c5604fc09b90bf2076116c957843508da12ac28684e30ad10a2e0728fcf0c3e0a2c90e90af029242fc94bc45b252d0a2e14583f981be402a145d06d031e187c7168e2b026e04f481d90af008205a4957821724fe07740ef84ad04660a2c8cd836b0cf209941fc86b6a60b17dc02284572607125c2115301892a123c2b452ffa42e42fc964813f20da146c97ec31f025d4bee2d08568a5f316d429d52ef8802103a90bc61d08b6485a957c04101be4abc80552eb82d2010405d52b983921c0a2e3d0c12572171c97785c703c617843108641040a42bc90e906d25d64b6685c85ed25b2430a975c46125d94b962f890c6a5971b141cf432386460c9c1cf45c7a5b2171c2e190c30bd617b486390b925ea139485f92e500a64b2c85152e5a5ca1e5442887db25964bac85152cb842e4b22944c16905d64a2295cd0c125724b6496552f7912a218c2e552f1831e077a965d2ef25e242fc30f814925954bd630f845725e717ec32052f18c3e430c0f1845b086a190495085110ba217ec86390c921721afc20092f103ba4bba978c26f0d3a431432286150d1621f444a8863119a172a977c1ef21454bb609f90bea5d7071413c8277218a12b480552658c324992974c31d03bd4ae686092b925b31abc86552b9a182430c96c90bf2572428c02992e50f2a21443ed80530312432c35690c50c2e4af2973c40125c54b9630f8e2d1c5601e409f8145004600ac955906d2076)) (q (ReplayFast.packedGroup 6 0x1d423a6c7290e99212e39391bc8e731c9c39c473b8e4e1cea3a9c7290ea5204621f8e2c8f9320443e447bd90221ef23d8c8110f611fae42e87ea9007217442d47af90ba1eba3cbc8030f2d1e0642887808f4b21443d2482b910a20aa411c88510451e9e44287a69043223c41047f1911e1fc23bcc89b0ef10dfe44d837e9053226c41447ff914e1ffa3fbc8a70fed131644084c48577220415d4831910e20c23cdc8950f35002e449800a8b9721a42e5484790ce172a422c8650b95152e427854a906f212c2a547ff908a152a3f5c84d0a951de6423854a898b20dc262437f8ffe0dfa15dc7eb0575002e3bc800a8f031e0400550c9831a4a0a863c72f24d1067e2f7819ea18b1cb4946477f8e561dfa85fc201247942e6396922aa15f019490a40f982b603e2364c72f0d9108fe0c8823e8eb31cb43ac475d8e5a1d723afc72d0ebd07760c781dc83b7063c0ed416f82b205ba0ddc18d037506e60c681b8836b06340da41b7831a06da0ecc18f03b1194e39886528e8b1cac3a247438e561d0a3a0c72b0e810b260c982c8836706340d947498e561d22851c3b5232101c62d28070841b18a4106506d80d24b5a81dc3e9246d3f3e03691d68f47161c8d5426d87260e34196400981ea09b400490bf08ba3f3a2e2c5c50d151d5e10a8794801309b4004871d0e221c5c85790c9218e146c314831f23e909b607a906d0eae017c3d190af027240ec98c87a3215e41b40a090bf08ba03d2133c267070a09b2805c551095d20f634e86b48f4703d43d190bf0eae085422e80868f4703d43ab821500be4c4c8364757a0da428c02c883d240e42fc09d903b2566402c96380090c2603d421b84592172179c90f87110e2e431486490c721961e8c3ab52b380b203d401d80610012184c040843708b242e42f392b28eaf1b043ab92dea567487c95952c7801207c407a805900c2184c0c493288f47002431487a2a40f432c1fe9206907b41b48518059107a10dc85792c701e920f641e90bf20da050485752d1807e116404252c98d3a1ae2716c035081d38ae0b48113003602e241ec0f5001238b4715883d254a432430892c90e16432c863929f218a4b44851921f83e2487a94fc45d00c2189494f84350a1a128c2708568a5a34a9422e8061031e0854316843503ba143c03885bf07fa0dac36d8776a59341b485780f508ba4b1e030931aa54b117428892a4a58b078c03f52c38c024c0a8cdc3e7233520f641e8008a57f017c10a8ff2a57b081c31a52af86220e7a940c3fd03054966236849ca4af016c04048258c46209290fc18904f249628e6d2570c69118e01f8463254d430e18e83689fe7063c7f94fcf8a264afa207c4010bce103a7abc62b063a47d2441c4ed250121c60c482850389218e2518568909310042f392e2838f06240e3483d8bca431c2f384e5217120963ab86fe881b036403c41e180d2063c19481e081eb3d5c07a840d001204fc836851b0f4520560b48112881b00247ab80f5081a04fc836806b028a40ec814831f0f471c448644795831e47322f8c0d3004110367ab92c901e904c60c492bc81eb42fc7ab800901ea110c85c81310a264ce2098d0bf01ea10dc95f40f5a17e3d5c206903b01ea144c99b40f59eae42fc40a840d2076050c8578795004e0024104813720da4afc07a85f1219204c403c479580a64abc0c790a28be301ac7168e2b01be03948058fcf2412023c097812d07ce0c6c00880f7094a12b425582910ad208cc99f41318be21e5a07ac06b0c524c3418f83f706ce04c48fa80f505ed17c640188710be113ee280854b107a223c424440da17e205427d90af081a144486480090e16431c86582eb07fa0daa206d0bf09f642bc7ab8009081a41b403580f102620c7c3ca45f1801208242f8440d8012014441290a3081a18a43cac4e911064322206c00904121e8c3ca807901be402c033921f10c6103422a90b88f2b002430982090f2e1e54401885110e21f6c90f90c2a55f014c02890a320da473618d91cca52f184c96644fba17e002438c84faa43f019c004843508aa12b485c90c5243b179c8f9c60f0c69430e966900aa183039403c4ff38c564ba240ac0090c5e08b4113881520da0c6c45cc513025d2056004862f045a089c7ab820900a204dc81d806d0c5a218c21b84552172179c41285112192184431a840d805600242f38401041221b4437889510a220543ca840d00f211dc07292af1f9d2096036862d10c610dc41290c9001213a4441c70b218d20960c7800904120c7438181e10d4e4314307882490c7002410484350a22432430884e7104a110c85c48258012139c97290b90c6a1f76200802b23e51e8e01592d08be3002422a90b90bce10dc30886348b8f1e5c7f9863483bf3fcc3cb40718d4e487a004c071086e4b0c0048f5700c24304110933320764bd485c84010c3e171c99780848013077c0f790c10c3e01c421b8e2d1c560024836806b086a4a5c2d08517217e110485c85fb0fb900262f881df060a432497685f105f6077c02981892182485c28880670e06402c34c8009218a09dc30b81c48be301c486085f10bf642e422090bf0f4641b43efc06b252d1e8e03890c10be217ec85c8441217e10042fb90c30bf2431c2f081df00a606247168e2b0fbe019c805827703821f5c44a8863026e40ec27187a32192) (q (ReplayFast.packedGroup 6 0x436c8b990fb0bd2092c9cd87cb0f9e203c3f491ab205e456c0749363056100d6018929905f200d43ef909c806b04548ad80351ff203a494c8337043e086486d826721f60cc412582fd149100d6018929908ce00e4922909d006a44fc2739368806b4a6401c82f9043e436c01b85f50062119c94190fb271a0fe49cc87d723ee491c01a81a10482419c1658894a71b4a647818f0103f207b486d938d21f50be601882f925314da609c9066a53f015c9cb5299a2e6456c018845d040e00c438c917909ca44fc1fc843b09c63fe494c90fb00be4a2294cc20700621c648bc84e5227e0fe421d84e31ff200e49719257205d0fe60188f031e020fe48b987190c1e45e494f917687f31834018846722b60fe40f181f90c8217f486d43f980624a641fc90fb0c2e45dc3ef84ad213a40bc02c82fd04ee07021fcc03108ce18342e183371e063c0402f83f904324e3489f93332542436c01b906705ea00d41668bbd0fa247ec208889b096214cc5e152998062119c2e18f031e021f5c3ec91f725324da487d805f07f208649c6913f2666436c01a9066a6d300c4233861722ee01843ef84ad213a40bc02c827701c6033c9449368a73700bc1259246806b00d416681a0a733016417e81c6a72f023406d8e2aa72b181c0dc539389ce0bd29c8c2bd07ce0cba9c7c3bf23594e3610f803d00be4dda9c3c5fd036d4dfe26392faa6fb160492c536190361e0c0d0535f84964e2298bc4ef22f1463e01b85e925de473c9bf4031a2d200c4011803f007a00e489f90db1ff2092c8c7931704964e1c9c4518f886e117c9c481fd22e500c6018916926be40bc8c781e32605463e02e936121f6491421b845908be44fc8b9915b0bce184c31a84e310da3fe48e7808f26ca204486d9067031a463a9b0c05d01021d5c891845f27194d7e0189169018a491422f917326c243ec3ab935ea6eb015c13b8613259d4da60468ff8806300c47fc803900c24da48b9845f01014dae0b4817ea6d301849b480311ff200e49b590fb01024d8621b9360a6d7018484e80311ff200e48b4937d00fd4da60188ff90072016c03f80311ff242748b4937526d243ec10a821926d54e3638e9172a6d310dc9b490db03c6116422f913f22e6184c9b253858bd218d29bac0311ff2016c944536384f24d8a9b4c21b26d100c684e9169006240bc9c29374a71700f4040537580b64dd29c4c5f5248e470c97753878872456a9c2c031205e016c04e9385270e116422f913f22e6456c250847d14761ad40f888a721f54e1e074915aa70b45a40f18437213a4df487d81412246086c11090db22e600bc12585e90c264e0e42d9381a3ee4dfe4368634a6fb08549b453778c4217f402ad2f103ba06e48cd81b680634ddc06d808d213a015401848cf8c1206e2018c09d08b2117c89f917322b61284200803108fa432c4678a2510264dee08b800aa6f30a745315377a13a45a40309375810200ec09d9066a6e70e3413453718c1206da9b7c45f010d4d8622c9360a6db139c89f536ba6be45ca9b4c14122454d9e01e807ea6cb00dc2f4863510da473c8fb9249248e11dc12092a2a6c712b48bb5361a27e07c4971902ea6bf1c74891535d806e4bba971c61325c54d6e30981f703894d6633c86b4851b0a3431391e6914f0a344535207839204ba271d2072195135e27184d6a6af14bc25f535584b24cde3269336a6a70f841ff53518b5a1de442a534f857a0bba9a6c8a90ea54d2e11d85dea693155c2af84aea68f0fbc0c1428b88da11d4145534184fa1a2a99fc39f2673194499bc091047d4cd611d82330d054cbe865847d26394cb61fe932b8b4e060a8eac5ed011a00c412780ab23aa4922994c61303e238aa993c06100fd4c7e23d9240a63b48c425d531b8b024c4e2368498a61b0fa41cf530b8b4e05fa981c05d00fd4bb63da9180a5d31b1c41252e58af213ca971c5e70c6a21ac40791aaa5c315ec24c52df821203e2865c03121954b5e1f083ff07060caa5bdd2d716f6046c66552d7824204745b151bfa37e1022969c27703894b3610c8086a58f00fc95ec5fb084538ae13b8e2a81a3038c06852b38c3a190294dc03f252f0184040528d806a4aea941c21900be020a934c61d2645498616180f899f733ec85981f1214148f62e19248a46f13cc2af849aa46320c440b522f8846181427a522b8c02496290fc061241d486e238809aa3630f9c8d8521587260cd2904c47d2491481e8df9190a3f346442f3803523eb21b48ebd1cf25dd46f623a84aea357015c13b8613038946462f38634a2fb189421a40d180ae09dc0e2929b01a1432e23e9240881700b423e840a9c5b18042114e2b819e4a6c0e24cfb840e07b485348a78c4e077244dc62d086922560208e2a9127184c90f488f8bc64af2443c4612655221603191f89103018c90448698e6245f2433c04f252d219602992cc90bb1c2c930485b830e486a428c727245d030e39580c28e8f1d1c245484f8b2a48c2426c76919f505960aa816482e3055c0b8417782ae05da39ec7270e7906760c3819c8347061c0d1419b830e066a0d0c1870341059e0aa816682c305540b0416382aa058a204c4010811102e200840a88231004208417982ae05e20bac15702e905ce0ab8172838306240e041c5831207120e1c18903851d3e394874e8eab1ca43aa47518e52) (ReplayFast.packedGroup 6 0x200639486e9057220043a8543d8396074c1b3543b8dce50e644690a2a86f1c849e9875082f31d548c28178a3d703148f554358b4a42e2a19c603036950c61bf87f9060d50be0e48290a85b181c3018748a2f316448bc542b8cbe15cc39e542987924742a13c57310a150961bd824305ad508e1ba82d8a8431a143a9541f83a64522a0ec6732837199c2ef53ff8b2a4ffaa0cc3d30ea1505e4208504a82b069415f82eea7db0f1c9f65413834a0bbaa08c2bd05e5503e3708115066150362cc921ea81706f418454098ff61f0a9f6c57d27d9501e302842283b7189c0ed5405914a1d4aa01c2c3099603e2448c78b11214fb63b793eca803462c39c53ff8dce1d429fec2630c0606e29fdc3b50aee195439d53f9834a0bc29fbc84b15d54fd621785dea7e71b2c17953f18dd2332a9f7c06500414fb633b91d0a7d7228440185a8a7d301ac8f253e78a4216c29f2c3df0ea24f8e8c28176a7c304040b253df91524f768c5884aa7b70e4c13253d9871a09929ebd1b30e714f5639093d38f0e22aa9dec3e305294ed626a8568a73f1bbc3a8531782420c2a90fc3d922f31ba43a847b9890a20ac3dc4841908222b28b9c607036945a644e87870e4944fe44f882b0911448e3da87aaa1f713d427890db809238b20d9c0470365419e08a86e1065d1f160e4828e8f4f1e9c3e2502f8bea4e6a7fcc5fd007a06da01ac45f243d00c601a84ad00613e96032828c9e0700a407287cd279d229e309938489db167c3ae44df80ca229a018c0311f4a137c87d906709da07a4781804721b513b67fc80311f4a40bc02784ed227e00ac89180790f1e203c26f90fb25a63fe40188fa5205e013c276913f0056448c03c8791239e170c9775123a05e00c406f8fa49ff313b489f8031277a3e92276d06709da139c8b44f03a0ce137c87d80311f4a07a40f981f721b6448c9da917289db13b48bc917289db13b47fc9067009200d47818f010bf64d8c24784a9110545e68338717262d13b683384ed22e613bc8bc939f0e2e45a29cfc4e720cd13b62fd906700924d8c23690670bf601242769363013a12728adc043036d419e833939f22e6137c87d80311f4a07dc013902f009e037c8d587db2552456c03c53d1808e4ed29e6c39f27831b1416440558c12012c02a517b808e181c17681b8a2ef179c9e444df80623e9481780df009e4f048bd93cd006a3c0c780806d22ee45a422a889b0946137c9bf5177a79a00c47d2871722f213bc8bb53cf8bd24e6a9e6c1e300623e9489f84430056179c9e5c0792793475c3c8517b806a45cc356917aa78f05a406053c58d3a07729e0c0350d3a4f029e1c7e905614f0601a862700da07729c0c5e90c1e4e049cd440d804a013c20653bf80a604c29ddc20f0f294ee628984551135171e012860f01ce171c03c450d8a1e14342b4515b8892456a9dbc47724914ec606f8078a74f0a149ad4035806a1ad29cbc4a50956220a9b6c2e7022545de0a29066a13b17d4977403580623e9401a80eb22b520de1dd816e8f3320ac41b403580623e9401a805100a642749cb90fa806b00d49d342f984960ac201ac03522b6019c0188fa51e063c043cc82f9005200ac01290db227e3fe422b91fd241e13b4247937e8f3300c47d28447087a4db48b442f9a2ee00d48ad806705f200c47d280790f221e3c3c991cf101e1fa4418813121f6063c9d88ff9011e01043cc802101e242729d8d3b1008e012486d93ad227d4ec69d884baa6ef084c9bb53b188ee11f489f939d8bf64d8a3ccc11522ee0be409890fb031e00d48ad80670c3e023c020879923ce077401082130586085c0b4832f07020e3413284bb08ee03023eac4a50fa904c630b81308f33010401a82f904de0ac4120808b82d249fa01ad17700623e94817804f04fa037c9ce91230f32203c3cf93b121f6188410b80cf011602347fc806d2642077418a8295046600d40b48041017100d6817939d224600c47d291770f32203c9d890fb20da00d23ccd39d22464edc0188fa501be013c17c878f0f321f2c03c93b91ff202349d393b91ff210dc0188fa5277644fc9dec43d22b54eee9db85fb00924ed421190db08ee092c05553b9a76e00c47d2939f20ce01049da90db277244fc2739169088e456a9dcd39f20ce17d40d092470596090444a53b780623e940118029004e436c83393b5843a17f49d9c2e703714ec630b8864a73b00c47d28149027a4e729d7c5f524914eb62fa920888df11bc32953ab857a0cba9d4c61f08ae4a829d3d39f20cd4e9603c9369a4ba071217cc2f926d245cc0188fa503de08140fd90fb2246436c8368047006b00d484e53a38c3e4e8622d8640a73f00c47d28137028a4e7684e87df22d14e5e0188fa520da1f7c891814922d14e360349376a6d300c41048fa4a6c7115c21144638c5a077217cc0311f4a0be40fd90da85f300c47d2846322460be40f790fa88c700c41028fa485f3078c0188fa5041245cc2fe906d037242741738035826e419a018c031006a018422e9288806b118c0f180352246085487d82f9213a016411091730c26086c86d8ff9005e092c42d87cb101e4b4c817936303894a0e22e808488c7021c22e803085f33fe401882f908c644fc941843708ce456c8b9929981d24cba941cff905f2021a1fcc47d09422e7a17cc0352246078c10d8221042a)))) (q (q (ReplayFast.packedGroup 6 0x144c0a181491bc9001e3228d6b000e3802a65c6451aea39cc003c24f0902001aa61c0511bde38440a193bb1d0d52ae00294ab297335e421e8d7ca957093c15887e70f3652a405554a1a92e35b471d80e505621f9c43a88191c4e524e02489519ba6056c0a181371c4637e418d812a8d7b52741c3839904d2524ca4b94b929421af44a88d3501ca52aca6192551c3d530ea4994a112a252ac35e8d3501ca0e1c1cc8269293a52e4a4b8a2f0c5a479ca6182172992388aa3cc59328f153260a4813d1c5e1f7c6fc54c3804634d4072822d1c660c6c6fc8051298601e422181371c4e01246e954c38bc619143c888750cc211fc00454ab9a6a078ca53820903ba18847194951a942524c4a881e3294e07ec0fe81dd0c4235324a8c6bd29420e1c1cc8269293a524ca5c949702ba067c3e787e92992254406b8d2a92a31af41c3839904d25274a4994b90c8a525c2f7819f0f9e21dc330847f0fd2532440c815d01ca0ac413c895129965274024862d03ba378c35a8217277f050c73b495182ba035c6d346bda9420e1c1cc8269293a524ca5c94970aaa15742b3856310d2008c6b68d270bde07ec92387cb101e52ac35e93bf1ae11af63228d6d0bde008c0fd924723ee21b43e581870026530c6c28621042e479c6ba89511af21004a66877b0d7a18f42ef54cd8c2a365490b949a92a335d46b6818700260e1c1ca80490bf6359c17785df059a1af44a88c010ef618543448d950de63072a61c60f0c6a110c2258d791b0201249dc94bf9ace52de09b8d6aa9570e1c1cc826902ba52ac5cb54a1870e0e64134949d292652e4a4b94bf1ada52840f181fd03ca3614a5b8d70a94317bc0118159248e1f3c3f494a11aca09f49a182aea97f15542b3949d007e127c1c3839904d2524ca5c949702ba52fca61819f0f9e21dc3f488192992532e06b8daea99309f406d82b0a98700fc0ae8e270902302413e80d71b4552fe01f94c31c4e1204a5f54c383c600fc0fe81e5297e120474f94b71c9d52fea5f8c08a973525c2b385551b1a38eca6194c91aaa00fc24f8ea709022e7c0fe81e529715326a618d8d01ca07ec51754c789022e7aa61c5ef1b1a159c2aa81e3033e1f448fd94c3007e3554072849d1d8a531623f8a4ea98736340118ea7297712042085493a93a0e1c1cc82690ace056c0ac855502ba481401e8047093e524c7538d8d1aaa37bc240824f15a252ec0d594c182023052a5dcb9f03de0824a5cce631dde52de31081dca92715542b3815d02b6481424f949d007a0e1c1cc82690c8a52e4a5d8d27296e35c40ee860d0c4236141049492a96f07bca5b54bb849e52ec2408c09173e52fe1518a4ea977093c6a080e52976393c0ee86211d3e082451754bb84f207bc5cb54b9808e00f40ae815b240a008c0f194b9049e52ec6a08ddf01ca52fc727925584f2185c02982b124aa0712a5fc15d02b6481410781431ce552f6288832ea97712042f6881910f321e48fd8410a973078c322803d1a4e52dc6b882131b0a183ca4954b784f2185c029933103895276a57949ca95709f406b8d64a92f52dca4b8d88a93b52741c3839904d2056c1c7815d0042063c14894a129465264a5b94ab1b1152de125824f1c6d528ea51827d04ee398aa51c5670aba15542b18da71b8709e46e154a182ba035aa4ed4af071e0e1c1cc8269293a52cc14794a302b60574a5594a1004152d672782771b5d52ae6b88d651ada09dc1269498a943528c1278387073209a4a51949d296a24e42e885670aaa1274a5594a1295152d6a4e85670aaa52dc24e94b4a95f056c0ae94aea96f078c6b881e503e235b49c38d84a96b056c0ae824f295652a423f92051ca6079400454b382ba1a7406b54b1a4ba01e2a57c18d004152b61e883f0a957056c0ae895d004152a6a54847f08f635e2a54cd7d09023a5aa53d4a703ca07ec69c54a79c3e07bc69a54a5a94a07f40f88e1ea94b38cc0f28e5aa9470e1c1cc826902b605740108d89031a38dc125815911d6528c4ae80a51179528e2b38555093952862b38555293e1274211549f88b2115c113549d82b605740c78020a70707f49c1549b82923602a4cc15b02ba25340105497849a35b2a4ac03d0041524e0ae815b240a35e401e80471a4e359c22191f8a92304740b940c38b060f0c06140558c5a01b402a41b585d206d2a47c0a902cd523633286710bbd522e30085ff09e152263fd8808a90f1cc43278568a90b131c29a84f2a9070bb414b548184720a5236cc66f0cc6177a369c6d30db2177aa3fc59122f248842d6517987b245e28e5c57128ea472c2d6547d8ae251d48e585aea8f702cc0b7547982ee51de8f085aca8eb0ec40518166a8e710f421d8fa2a8e344cc7c48449227951be0e48292a8db073c198546b8b9a174c34186b4a8d30f243a2513f8ae644fca1554298b1650a2854cf5d21ae07dc85442978c0e06ea149c297071a0a4a9f5c067086921462b693eb10a1519e0e48330a8cb1da4a2dc69b28b5518e370875ca8c30724136c26d0521517e2fe81baa8bb1e2c2a5545b87d61d7aa20c57d2881516634281bd07c60a42a2bc56f1095515626780f8a8a70ef48e8545180ca0762a27c20d11360cb2a26c3df0b321d4aa25c5a3217151261d5819706a60b6aa23c4750135511630181b6a88703ec9f954418ee64742a1fc2eb0dbd) (q (ReplayFast.packedGroup 6 0xc7e0ad813f028a374418f812a90d315542b18e731d563acc4348eae9093147c00284070e3a1c5c3888e370412212271bc5550ac634f46ac8d611aba21a62ff86c10e7e50fc27948499c6e21248e7886d243a205c418886901d64d5a71bc02b22ed21a66be8ec5081a21a26d5c64924bd21d60d782628b97174c341449f8f06172a1fcc4610c810776074847d149d03f65268acf014a30d2002c005293a03f46a8803d1c6e525c43a8ea3004636ac9c481dd1dd610ec76041dd800a527407e8d51007a38dc1c3839904d221d47518d891b56525c01d8deb1d8215542b3849f08fa07741fc4dab83c607f49b78eea81fb0014a4e88751d4636240118dab1c6e011c07e8eeb0412110c8ea84ad1df6183c2718ec0a3ab0014a4e88751d46008c6c48dab1c6e011c07e8eeb088608246df840d0f22473c8658ec081fb37ac0a2813701fa3b626d5c1fb205e1f448fd8dab275a3b026d5c43d1d8121d601f80491aa237ac0a28ed9026e38340d1c15b0a2604b207ec7df1c190016a4e81a3000a158c2aa8007807e00ec2794005870e0e64134949d000e001443a80fc95a3023406d80aa90eb093c1c3839904d2159c2aa887483470e1c1cc8269293a001c00280fd049e159c2aa81a310eb12746a2847f10e9068e07e85670aaa00fc24f81a3007e093ca5488751d2d068e2aa8567007e127c01d824f0bda12040d18de310eb03a452741a3807a21d45cf81a308ce293ca5280db01d2137c6d9487582b22b4401d803d070e0e540808c15261e0bba0d1c875186a00f40ac8ad100462e7c080841110361e0c31981a31c6521d601f803b10ea186c95081dd82b22b4401d803d070e0e5411082ef298103f60118567070e15541ca8d27007e00f401d849f1af2525c6b680fd1b0a186c43a94a903ba119c95082211aea0bbc1aa8c1483bb15542b184f281fb07f442d87d123f64c7c6be4005800a5274011815b02ba35f407580fd240a35e4a5485ed087a4c7492440fd800a35f4075949d00460564a4b8d6d0bde07ec07e87cf0fd24d0c15a40fda92e491c6b64005800a03941278007293a0e1c1cc82690ace155424e8dab08fe52a475e804b041200240c393cf0f9612b46d9804f01f90016003949d03ba159c2aa849d03f617bc9cd87cf0f3a1f2c0c380e5049e008c1c3839904d2001407ec02302b2293c50488bf08fe52a40508049001603f46f14005800a013c055847f10d136ae072824f070e0e6413485670aaa12745274879828a3ae2434c4ad1b650776003824f293a0e1c1cc82690ace056c2aa815d03ba21a490280470356087424f8879090239cc0a18dde90f3305443c83551bb521e60ac810115a121d62aa856309f121a63568e468d7b492492d807883bb0774072824f00de0e1c1cc82690d7a529c51746bd800e52741c3839904d2159c0ad85550ac6057490280470bfa127c35e8869036a13e2434c24f1c9639cc0f794c68d7b093c102886883bb093c0038387073209a42b3815b0aaa05740ee82050d7a5324902849f10d32e7c35684811d651af610994c903bb077410982171c450776003861b01ca093ca4e8013070e0e64134838f09be077443485fd0d7a17649834869870e0e6413485670aaa1274a6280088d7b137c30d815b02ba48142fe925f0d7a36ac739848123aa10dc32046bd872a158c7f993a8800f52740098387073209a42b3855d071e15542b188690d7a0a4400381e310ea07ec104820510f20e542b18d6d1b0a35d42fe86211fe6524a43cc5550ace52741cc838f0d7a0a44003887503f621e424f838704d20394a54824f149d524e2ef93a9836a1b2243cc04b292521d600381e307320e3c35e82910aaa15742b3856310d25274009839510ea21e420394b903fa07e46a68d3d0c4217ec7f985df27521b2243cc8751a4e093c1c3839904d2159c2aa849f1a821204a688a4e90eb527401e94970aaa159c01f849f070e0e64134838f0d7a0a44003887502b215742b18879297235e40fe81f91d3e39cc95f906d251e3abc7008e9b0a3a13fc5698c3f014a294243cd49d007a525c01f8023295217b432288790cc121d66aa94bb007607f40fc8def1dde3a1c8368e11251e04ec76e400787321af4137949d00460e1c134800710ea5284a5c824d0bde491c3e78877299e355401f8ea6a99f52e42f7824d0c8a1984a68803f295152861c3839904d209bc43a94a1299e534669380e91a89533e01e8d6d01d20022a5dcd55007a38eaa50c5ed0046093492387cf0fa221dc8fd94a129763632a50c5ed080e1914a54866090eb008ca5088751a4e00fc01e8d79292e35b42f682b1248e530e8fb87e690eb093c15887e710ea47dc40c819f297352e4025803f1a6952e66a0803d1c4d52862b385551b1a3554127803f093e3a9c2408a4e800f0e641c786bd052209bca4e8023000e525ca5085ef248e1f3c3f494ab0561001e1cc838f0d7a0a44a4e838704d2159c0ad855502ba481424f8007295703ac0728d7c800f011c0ae815b240a09bc01180072956530ca5c824f05621f9c43a88191bbe04dc0a194cd9c0239cca65c31b2529530e0ae815b240a01e43c88793239e1fa4158824f1af217b4a549248a9573634753824f09022e7c0d581c9041e3054610833d1d0d001e0ae815b240a52ac028815d02b64814a618007025a014400393bb2996) (ReplayFast.packedGroup 6 0xdfc12182451ad90c1600280a1070e0e640ae815b240a098c07f94ab031e008402483051afa359c2238d810fbe52da182c15d02b6063c0108049060a378c43c86438fbe04dc702430582ba056c0c780210092111c1828fcf08c6085c2e28de5028639ea2e2c38f072a485c3ef832e860b05740ad818f00420124902862d060a092c205c6af1c8d0c162fb86af060a28bc0fd83f91c5d0c161c3838f072a085c0e482ef07fe29245238a4b06723a4207fc6af1ac102861cc815b071e057443280a11a4e351469c80e90816190c07f82911aaa09e430b8305240a34d4017824b05621f9c3f291f710f6171492343059a7235146938567071e15541ca849b1a8210e423e8d49242e1f7c6ae83351a620c146324643800a2194354840b014234e469388650732056c1c3838f02ba0a446aa82790c86481422b82631a6a092c60346439a8a349c2b385550936350423e8bb10c7e31da205c0a11a72219400285f702b615542b1815d03c607b4a538d3d240a4f449d184f28143001443285f70142078c0f78205294e392c9e893a31bae066e0a28e56814352ac4328005014235c4029819b08163c0c03c878f101e04c43548d8c8817066c0508d7100a652ac0ad815d240a03fc6e88d8d00f24974098419b814235f4432843d088e35e46c084e70fbe52fa050c8650c3e0284205819b1ca6111c72b84e70fbe375c09b8dfa8337028421b88650c3e102c07f843503363b14223864281ff03fc43246439dba139c3ef8d908337014c1c3839902ba056c9028263004a52ac0ac838f0d0a09e430b813105221f5c3ec91f70fd2066c22392cf05620fbc12581810a6638ba0cdc15d02b648140ac80090496066c5649499020201246f1440ba95600142b38555093603fc2058e6f00a609e409887d70fb247dc3f4864305f210f4568800885f30be4713464380a604c43ec887f0fd2185c13c84370bee056c1c3855502ba063401080470d5e1a2c158864304821a0c3a292a1043a3bbc21e8eb29ddf4efc6f14e6f9ca610f4727440b9d8a10f475340ff8d520012050d4ab10ca001405086a9004a056c0ae80ff031a00840238e6f00a601e43c8878f239e203c0988ec51d4e102c6f74e6f81fe05740ad818d0042011c45fcdd7026e05146fd87df1cad03fe01280ff1ca6393c70f902f0efb470c9d640ff804a014c03c87910f1e47dc40781311c7640bc75340a1a9562194002839902b60e1c0ae920508ae098c35480a100a603fa050c0a101ff1abc73740a1804a01e43c988310f1e203c3c891f702ba056c9028159031204c471d824b0336256c4ac8acf004201246f780ff0efa028425d8ec490cb0a341cc815b070e05746c28d4d1d7a396c07281ef10ca3a7c90282631c66089c1258a2e90cb4aac777805303de0394012847d087a01e43c8878f239e203c92485c310ca22fa955c05303de0394012815b02ba09e409887d90fb61fa495482b100f2092c21e8e33240a3a7a94cc24b148948fe0a18e7ea3ab00940fd935ea2ef056c0ac804726d93d5ea658e089e0700940158d789df70ffc0c04ec987fe05f2721d23f015538de43081c49ba300a40128d6c95a307ec81748bf895a36ea3cec04729050a360028dd10c920a3421b839902b60e1c1ca856302ba3844300920504c622fc6938d351a8a092c01781fd279e111407487cf1a921e7431284ad22fa34ac2888ad1117a11dc2ef86830da21b2245fc387073205740ad828d1c2248141318dd1086e112c104844929563ae46be92ab0012061c12593cf095a45f43e58db30a2622fc50c808d009e4dec7024dd1851a056c0ae8dd1240a3846708844308923a5a708cd45087635026e8c28d02b237446938d351a8a092c0fe93cf088a03a43e78d490fd20ad41f781810b7e35826e8c15b02ba112c1048443089252ac74b8eb91afa3b14004824b279e1f3c3f482b104f2394c0c793b9004238140248db7826e378a6c8cdef026e384218fcedd243a3a6a146c31f051a36440ad85550ac605746e88db71c5e06349028021008e13ca6dbc2091e064e040278edd095a36da6e8c005051a0c7c6c8862f02b238dc6e886b91c8616fc0d181811bf20ff409e8e229c87001418f828d1b223744a55815b02ba06349028021008e390c6ef8e01834604dc7004e8b8bb21a0a721c2091d1621b48e78e43219604dc0d18e049d1748749978ec49ba352ac71b80250412056c0ae86490d5618946e887912552473c4378e47031a180c90285df1d66432c8c892bb0c223b243608ecc9c87056c0ae818d240a00840238de32196377a6e8c025081a01e402881a31ba138de1048f032702013c02881a31c2237462568d9e9b2352ac1048d811c6e35b42f480291b221e4495491cf10de390c31a8d790c1e184422a8d8d1ba214448be4e439ada00a42f492ee9b2301e40288d909c6f056c0ae818d0042011c6b381371b23068c6b5431f863e350469392991a8921a60fe93ce863f349c002815b02ba0c7a424c5111ead0a36002815b02ba21241468d271a820c7e9028d3503fa4e046aa86ab1ac10a36104851f000a056c0ae871d0e2e1c4443492051ba20c7c6c88e8b1c7e3c0c9c08053009e3c1c7338dc7063a0a326e8c2091b2a390c7819381009e3c2c2568dca863f13bc6e8831f1d21374627786c102ba056c9028601070e0e5439f86df05de))) (q (ReplayFast.packedGroup 6 0x56c51b8d671466044c0808d9d1bce4dd40368dd69acf0e1c1c783ff142e0d7451a86991486349e2cc940d230a48d2568c86929860ac2504c277172d0be613c933b02610a3604f82f905192546120930f03750be66938243013e0134046806d1a720be49948d4c85f3027c036806b071e03141cc828f1a7209dc4a88d6b1a62349c006838715a20be42fb8a091ace098a6b5cd311a720e3c1ca8d3d065607b417e8baa9acf4e8c9e88d49027634ba504d38714112b464a8809f00da34e413b838f018a0e641478d27001a0e1c1348d51270e093c504d4a7172d254604f806d1a7209dc1c780c507320a3c6938243070e25441348d51049e29124a8c951018a31924a8c1e3013e01b469c8d27011a090c0268d4d0c2638aa17cc24105f121960ac817e85f3092ca228d348487090c17c80db01be349a17cc24305f252ac69347e582b605640138dd126da359a17cc243013e0394146c0671a55090e030809e83bb00dc2fa8951205d02862e88020813f027c17c828d0009027e2b385550142027c0c78d6b09360e640ad838702b20e540ae87e501d2219410c82150422098c010803b00fa0bbc56481dd0876090c6ef8a090202291a0eece9f1c66092c0ee4951a3864922432c09f05f2189c9e247e585f200143f286a91b091f9604f82f90fca137c050818f02b60574a4a818f1ad635e421d8d6501c6056c0ae80211ada07f40c78d6b1af200ec6b388651fe6365430891f890cb00ec6b38d6d070e0e546ba82ef059a28ca3f2c0a1013e0be4002838702b20e3c10a817d0f4b1aac1ff42f98142027c0c78d6b10ca1e940f1821504221f9417c8d6d1b0a36346bc80370bd210ec8fa921c85f3028404f818f1ad621943d281e3042a08443f283870732098c2b38555093603a4108818f1ad6159c0ad81590aba0574010807d159212bc06b826f05f2077421d8d808fcb35f474b8ec51d7a39dc0049381087e3ae495287131d991e9643285670aaa028404f818f1ad6126c1cc815b070e05640ae87a50fca35f475e8463004209bc01e8263001207f44348abf173e1f3c05293c28fcb028404f818f02b60574a4a80a1013e21943d285670aaa063c6b5849b07320e1c13187e50076118c137895101d2077417cce9f1c4e2b4417c94c310d125466c28d7908762542568ce9f03fa389a3f2c15b02ba00823d2c7e50f4a063c6b5824315a210ec6c28d81849638ca568c18f1ad6090c0ad815d0042008c01d895101d2092c23e8e33263a49024a8cd6d1b0a36346b381fd10f3183c8fc48658142027c10c936e8f4b35f41258008848721e46bc409f87320e3c0ae809f04860a4406b4243a966027e1c3839910ca098c12180a1000a2b4404f94a30d521e9412588ed10d21f448fd8951219652d24a8c0e9117a35aa476cdbb04ee396a3d2ce1f04ee368a04fc24315a203a41c78399051e0e1c4328263000a159c0ac855d12a22534476824b013e387c6d18057095e033c3d287db0d52387ca5291ab1c6525461218ad101d20e3c1cc828f070e219413180a1000a35ac4a88c65148a092c713843b1c6531962b3855d18c935ae0ad815d007e00824a8c24315a203a41cc838710ca098c05080050ace056c0ac855d0aaa057424d802112a25294632c6a9095d2b464328243014200142b3815b0aba05746b88d651ada07942578c65004200fc6bc8ad10d524b8c6c24c6584860e3c1cc828f1ae23594071827711812b466bc86a9087636124a8c95115932a4c50580a91499254603e887f940e28ec0548a2e90f71a7414848798496389a432c0a10fcb056c0ae818d2929090e6be87951b66036c121479587320e3c0ae80d70efb12b4148428d8d563b42121ce531afa02841cc815b070e0e3c0ae828f1b6609dc4608021007a098c94c800882a70b3c5cc40a1851a02840a98d4d048605740ad818f004201246f381371c124ee40a28ed484870a340a98ebd1a9a36140ae815b0142063c01080231d3e090c71980471bce1df409b8e088efb05740ad818f0042008c6c28ebd048638cc0238de7277648fa121c43d0efa2b420a9c0050d5200142fb80a10ace15540a9849b0486085c3ca93a31fe61f94a5588651d7204fc702486590ca1abc75948658aba158c28e838f0ec221e46c08ee308fa219243cc38f0aba1d8443c813f1c2d21e6432847d0d5e3662432ca9d0dce2a8a3f2c55d0ac614742b385550936349c6a28d411a6253446a48d5d08fa13fc54e4243800a1abc0a982431ac23acc21e8ed08d171a2c74d843d1d711a2e22084471d2d090e002824308b61a2c3578e9102923b9a345c0ff0009090e00280ff0aba0284002838702b20e3c2aa824304264c8435785c5060b170477d424382a60e641c3826304861f7c182868b23aa39cc0a48e9a8d17388c0a48e2e860b526c6ba4243a95629341218d6b027a35d2121c24b048509162cc93e48487388c09e8df882a700142fb815d02b602840c780210ace0e641c3855d072a481422b804904c6226c25780ff29560c140a9824305de0914345824b12a11a2e0ac8acf182604046f281491bb509166b381431ae9090e2ae8563042e1e54959851c82a705740ad818f0042012422b92050c5a15741c792170ec2054c10b83f882a703140a9838702b20e5417785c51446282c5268a6f153629f41d682b90e520f7c2cc81770f82) (q (ReplayFast.packedGroup 6 0x5640ae812300f203343c88241239e4edc060412381d63af207ac005008a125c93540ab801601bc002815902ba048c0558023005600a418280c104be03d2055c1230016066c05587d30f9a011474b40ab8016066c07f80ab0f9a01140208043081d02ae005812303360c7c07f815b02ba02ac90280091d8a394c2f481a28157393c3ca80531b5e037c03c94a301550c7e0028305001a49aa0cdc12301fe066c18f804d00ce1034729431f8336048c18f87d39ca6014c07f84ad081b36cc06f94b110cd0c7e0cd85e7080e048c07f879529460c7c02793b101571e3c954880f10de4d6c055431f9b4e3b140d1c0531125066e091800b0f9a01040cd8de3034603fc43c8ec4834712b406f8db2833703fc2f381232792179c8fa8079033612b490e8ec48337013c6d94123801603fc2068123001a01140208043033603ac0d184ad081e179c8fa921d232238ec6f7861102863c2c743831d24ea09bc18f881710361fa43c182b303420fbc3e9431fa43a4aec4088f0710920c7a207ce271bbe17a4753860f0c6a21b48fb90bf026e53320d1c04501d6010c02080ff000a103c7138ddf1b5e17a402780790f224aa48fb886f034218d416986110c1e3aac75781a31d4d103e07580ff081e206c8e7879710da01e48c8804f00a218446cf8dcb06524a520d1c6490d8217fc92f419b81d6002c0918041001a103407f87e500f2014c0288dd71bf6068c0cd47e58016048c02180450026103407f92a910de1f9445392a910de1e448e780ff000a393c05586490c4a4aec8c88e670c2217fc73586c10bbd229e07f92a910de229a3f2ce271c3e1e6e2f385c98c2618d2091c40d001603fc002815b02ba1f342e48477092e03ac3cd87e500f21e443c791cf101e49047138e4f031a219c010806702451f960ad815d009a014c010818d1c3d1e6e005840d0b9203ac3e6806f01fe065411387e50f3601e23f2c005092e11dc07f87912552473c4379241114e393a3cdc15b02ba013445d80208b9349ac005440d801601bc002815902ba008c0158029004e1f3420684972586030422a825f1c5e374c27787171c7d10367138ddf0c06102c12f81bb05ce08aa182c4971d2d048e0ac815d1b5e368c24b825f0181002e04f806f01fe001403680670016089c6b38d6a8157396c731921d1c9d002e037809f00da1724115806b0486002c03780ab089238442258e051d72139c6db40ab9c1245dc182400b80ce01ac036804d01fe02ac6c28e091b76396c476800a815703fc006804d00da01ac03381230ace157405584ae824736cc7028d7d1ca61034012808d024502ae00c80050c92180c31285df00ce01ac036804d01fe02ac6d38d9f1aca184c01280790f1e4aa4407886f255a18d46e585e50d82371a055c06d009a003407f840d0f221e3c8e7879b101e46ac6b88025011a432c72780050c0600340ac8951015611dc21491fc881b01e420687e48b93027c033806d048603fc2e488ed1ada10a451c4d6d8892394c13b8db28b930e3c04f8067073201b41478243146103fe00281e301fe36746b68dd1081617226e8c20903f638ca6cec0ff1b3a078c1468d4d081607f469a4305826e379a07fc0ff070e05641c786af1d9103fe18281e30bee03fc205809f001a06e42ae838f0d524acc3578d750ebe0d742168702860b187c07f81e30816027c00693870bee06e40c683950ac6374418282e90d92506a182c38f0aba0e1c0ac85550d5e0c126e8c1e30bee4e82205c0431ba103fe6ce80ff03f6102a6e8c60304be06da6cecd9d1b7f00e4006809e8143056c0ae80a09b3b0184962400b804a1034046800b0f1d36261cc838702b2057405d80bf00860992002c0051d811f360ad815d031e01b401040cd8bea00dc3e69246800b03340028d8907320e1c6a8c2650313159c0ac855502ba02fc05c8045093103360028d890ace056c2aa815d0086033402681891bb6397c0028d890086159c0ac855502ba01840338d511b7e03846ce8ea3093200ac060824104ee07bc03c93c30f2536760358e0d00ce36fc0308d51009a06246ed8e5f07320e3c6ce828f04ee07bc5d78455027e3b626cecdbf01c238340c48ddb1cbe00146c4804303c63674775813d1d0609dc43387d90fb61fa495482b100f2090401390c905ce37aa6cece0d1b7e397c1cc838f072a115c10e828f1d060cac13b82fd18c506266ce8d51087a111c0c48ea31db238342738dd09b3b01846ce4de5808652ba6edc06d1b39374609b8dea9b3b00146c4815d008615542b3815b019b481424c926a800b03346df809d00ce00126ccc1e900f121fe6cc887e819b03346a8809d00c2001230cc5f909f1033604e80cd0b9301b404f40cd9cbe07bc04e80cd0ace155424e8449087a3bac75185fb26c6003400240cd811a03740278e5f019a3834012840d02471e3c13b800a819b397c012804f019a062420687910f1e473c2e4880f038e0bec09145c98b86184c30c8eeb1e02083422b92091d45062622484471dd61f7c76c412382b601ac09540cd83de397a005c1890f3e203c0e281c1019a1724091800a9b332e7c0518ac49b2b16640bb4d91a46249226c6c5e303ee18d26c0c577076a1cea6bcd18907e1118e03684629aeb05640be4d6d83de082472d4d6b8ace15742574d678486027c35586a902b24d0c0ac8a07001a) (ReplayFast.packedGroup 6 0x21dc3e74edd877e3b7277dcd7924693bbe15682a517693bae36385de9dcf017c0ec4ee38826126204ac095047d3b7613282dd073d3b66087816e9d9b1bcc2ef4e918b023a42764c529029d3b161e691a69d831e2c1f84eaf8b2e05da755c3d102ed3a9e1e280b704d13a8e05b937c9a57032c6954e9f86860fc274bc1a51aaa0bba748c41326253a1e0928e838b2e05d273fc3bf034a355417b4e7b8abe126273bc3bf021e02dc0b74e73835a08b2737c57728e939ae0d685de84d70e4c1354e678c9a0e7a731c16905dd397e3478e5b8d2a177a72bc5a1095d394e1df81b11c9f08cc1324e4b8d221a5c2ef45c78892171a723c729244538fe2ce8d669b1b184c6c64e3b87565092719c1f126e938be109938c89c710ec2714d9f88764b8a2f9c46d1b3d0a362f9828c9c57165ca4843f98bf60fe2713c3ad27c1388e1df93f89c3f07f49c0428b80820a2a708c0630259383602993a69c1300dc9c444c580ae4b4a15dc4050989062e0c582ba9b970ec46e54db78b3236da6d3c3d91b4d38162ce91e29c0316746b848ed876a23b26fdc57b24b137e601b93ae836b181c0da4def80ba3fba6f5c3b32855379e0f891aa9093449438587130e22445a172c603109103ce17280f29bc7012c9b84ddf877a51026edc58b28d1375e10f8ff888cb1194963489b80da226a6e9c04b219137461ef9187114a16646db81750dc2045428e4dcb8aea523a6e3c57507e24694a474dbfa3fa4b0c1314dbb821a05ba6dbc3df0ea136ce1da85770f6a462c0b29443214536be0e491489b4f16549cf43018b32461c452817506021d4245fc575117d368e2c885ac9b3f48ac24d4d9d80b60a4a6c2c2bf1a8135f60e68697237535c62bd85c09adb489c0ba4d67895e15442e04d658b2e04740ba4d5d8b5a48843a847c587ce1f126acc53f0a7a0f4c37394170ea135561c98383034a09926a0c291052a023c9f74d3d877e4f6c17848ed8aee059a261c8ed09861a6435b48ed87ca23b43b48cea9a57046c0b844c387ca23b46758a890caa130c6738d2b0ad615fc2be8af919da02941da8d3982ce34d63de88a30e7534ae1f28d2b11da33ac2cf87691a5f14cc2e04d2b87ca23b4675859f07d631bc5b78a8901960fa466183cb19d2165c09281770f8647143b490c50b821b8428f850889870f944768ceb07d631bc5b78a89019611b42bd84c298cb1a64285c8a7095d130e1c7859f0e5a15a426183e507d2330c5b783cb26fe33a42cb812502ee1f0c37691c50a152546340877e91db0f9499548bf814a059a453c06724f1221e1f5869b0eb521e6177810524cd219e0d2822c9093010c12f81ba892712342498568861f17fc6d5430d861e0dd418640f381e64f02408c05f0432221a3f2c0350b42117c9638581098e4cf23e9c5810c8711b49bf456380ba40a2207c5310a5e14a4683431f8a221c0a146c2d3034103fe01b91d6804747340e2400b801600143218c648017008c005831f1a9235146a684450c8634ac071828d01fe00140ac815d081e1f3469c827725c646ac6a087d9092e1fa406082410561103e14685550ac6103a3cac5e7087e224a321c0670f2a0c7c0058023051a15542b1840f0f990c7e0028dbf00c2190c04f41238bea00dc3e940238046018422e87e48047002c07f800502b20a34091843708b611546a28d4d1a82179c18f87cd004601040218d2f1a6a1f4c6ac85ff102221b490e86351aaa1844324925f0d823572408d1cf23ee49043458477048202fa18fc4551a82116c6a685e7086e34e430992e3232234ac435880f095a019c69c8613086e056c6aa889304f201640e184251a620bec09a41238246002c146800525860c7c7088d4c863f0a3432185f7051a003435480411a5e1f7c69885670aba12bc3ca80f5027234f2091c00b051a00141c38395102235342fb87df1a62319403392170f2a35743e680f50246010469e85c51a6a34bc177831e9023002c002828d2586350407f88490bce0034408886d243a18d46aa861122fa14446ae484980160a3432180049023473c2f3802325dd1f96944809e8fa74aec16993608f1f4a24111468b806e17d4923464382b2057405c80ab8cf202ea005c0ab0f9a002c182c0670f29002e0028c650015048e109840a8157003400580050ace157405581bd0d521e5425740ab800a002c006809f013a010402180ab02460c142b18555001a027c207c045008213ca182c00d0bee159c1c3855d071e0e5490b87df08b61aa407a8761095e0bbc2e280c5060a03ac6f180091d9a381473b831f859a0c0464b430582b22a6c5058a2314de16641ef83ad02ee1f043da819b82020582091c00b001a027c02088be815702ac005800d013e0104022843d0d16190c6f140f5842e4e8a055c00d013e01040228ddf028a380474d400b80de001400580ab086e4b0c70880ab0016001421b92c31d3e10f475e40ab81560c1472d8053001603d474f802b01fe00140ac815d063e00340338123033636ec03c8e330f221e3c12f91cf101e0304969847724790c7e055800b02b6057418f8e33081b06340218020863f002c18280ab1cb603fc02980f51d3e00ac09180790f22473c84e43058156002c3e680411bce048c0a183051cfe01447ab43058156002c07a8e9f0f9a010c71985f5005603fc9e5419b81ea3a7c2fa802b01fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7a0ecc1d9030521d632a873483b30b741f981d88de732446348d271695076616e838d07160efc37982dd07c221d4a2881d91dce01a41f08bd107ea489c9cf8b2502364022913c2a316964dd45da487585ba0e341c583bf0de60b741f0887517a331a41518bd0a41319e435b50e7a83a406e91385de90eb0b741fa83e110ea0b741fa90e705ba0fd41c581bf16960d14039811b20fe4f947be4875a73e2c945fe8245023621d4442901305fe406a43ad4a320e91bce0d2936a85bb0b740c146a187be16649c4944c85bb1bcca5a925d06c60d740bf815929261a84315862703ae18843ad94ab04660d8c43a815900e60b72350c36306ba4bc4119917700be0efc8ec86a1295648240d882650d5201cc7d181fd1ec1524e1fe925c85bb358c7d1919703fa0b747b0525da96a063c379823324ba06948d181cb290605fa92ec6f3296a063ca49925ca97f1b9c66d525d8de652d492e818f046652fca55869d24e645dc310807306b64f247bb931d03fa17c40d78f54a97f1a9c038862b22ed52ee0b48262a413482492f54aba9562ff2a5ac6f329671a748dd544587be511243ac3bf10e952c615e832aa9572c946938bd0a93701d4298814ea84b1f0c03a853123851bce3798182a13b0274a4d46f38de60d74a12909d0de650941fe82a316964ebc6938c90a84b0d8c1ae8bb517a22c941ea8d2b0f8e22b4a068bfd07fa4eba84ec2a318d134e61da85771a712516451873c815702ac13146f38de6060a43cd09d18e51bce37994ab034a0efc1ff8879045a05fc4a282ef02d21abc1334945834a21e44a2822c90f306940c783bf00be50940bf948323460e4c43c54ab88c61bca9e4cd3f040e353a9bac073068a046c7a2525d80be52c2379c3bf07fe1bcc0d2822502fe06941df894525a5355631c85de928b1abc6aa46f98c7e0202379d4b3057a0cac9f286f3176a05fc039835b1a7e1be2379d4b3057a0cb40bf82a30de51be61df82bd29551bce1df82bd02b24dd43708945273e2c941228bfd0e5a3b3437c86f3279206c492e85ff04cd52ce1df83ff296a52cc5da8c6916961dac64883470dd2091407194b981be3dcaa5bd23b24f209a2a5ad4b100ba016ca5a8bb518d22d2c1a2811b2006038c83c54b585462f449cf8b2502360d2480154b385462f449cf8b250ed62ff43748244a9630efc988930500fe06bc17794af8726098aa12c1a5077e00ec01c9424a7df4fbc7b754aba7923b62a54c05b294a01faa53c61d0e01529600780d6a94716641ef907f02ea0bfc3e388ad1b6d52862cb83df1b4e04949c4549d87ba4ffa873c34521cd4f961df805d27ca01faa4dc78911d94f960d793e4a9330efc0d7810b05dd525e88d9097027a3e72a41c0b12905525601c826290eb21d403f549383a60754a49872f0e62394c2ef5493a3364c740ae800b0486008432a80b51b115116119828f2376031434294451b2952463108290a91f017c9784875a60a21d2904c72f2411520e1df8169015a488c17752c7815a4b1a9b5c2ef26d6468aa3dc6d50bbd51a63b583fea88b4614a2654438d0a1d3a73bc5891ced394e3398e52a88302c4131543f82360c2aa15c6990d7150968d1839305dd506e1af83bf034a0af49694ed98b0a3b629e7c5a107d21bec9e753f98b3248d29f7cf6103d63e8a74fc3cd1d3d4f1607d93c4a7cb00ec17753e187521ce29edc6fb0ec14f3e34c8760a7972ce47858c0ca7930564731839ea74f1a149d353c5813a0582140c2810e9d4f0e37086850ea94efe0d28266a77708ec91353b980e245dc3158290835706ac17753b783560bd29d8c6e121894ebe34c935aa75b16948f1477f8cea1dfa9d4c3a7117d4e9e06291e29c6f016471b4c658b4a31929cfcbb501962c929cdcec1115d4d8e9b18c249b0b0e2c1c98d84a71b36dc9c4d18502e9419e6db906702e94e1e0c992228d3708cc1f5869b110e45dc31591baa6bf0f4c9af51eba89a47ac6ca5381890243f29bdc38b05dd4dd63988237073d4dc634280c526db16848f15363a81a2ce2785c5991e154d8634286b4a6bf225c45183011d81475e05b91d6a6b716943af4d3d834a19543658d3ca6af195439b534b8aee1cea1bdc2b70ff90a061bd828106114cee1ed8176a653462c39d45f181aa17c298ec15b057e465a983c577076a4c1c0b2530f821651ea757c0cb07b63aba983d1b721454bbe0d7926ca5c749e40069276a5a7043c17752c781620082962c4132909398e1df82551cc5182e31d81b10c154ab6082810b00414aae2c08ee2a5330f441ac8d791ac949ee3659275878249ea935c3bf07260b84131525d877e0bc40d885dea47f04840a6523d87d216943ae511787260e141cc9116a4630e4c1c282f0a457336c08e8b68a44f11cc3295223857e0082904c3bf232e46bc16085dea40b30bc14f8c72a3eb16042098e7b09e1367602f8d9c9a6b0ecc2bb8d351cdd2f761548bdca3af16240b751d588160bda8e6c6cb05ed470e3d6814e9d9b1be476651ab8b0212628bbc29121920a520c4c5550ace062424e5125808a11a288bd1af26960e7a865c2a5055630327fcc3cf1ff1432603292f0a17f0ab41558ba2a13b0a8c5ee5029a8120c327fcc3cd18d13fce08782f69eaf0b041cf4f0b819605da305c4190dba182a783c5cf0b9a1c12135c26b05ed3c0e2c2816e9e03) (q (ReplayFast.packedGroup 6 0x3a1aa9fc5cd0dbd54f644b884aa36b23b48da873aa7bf4f7ca0648cf8096233a8cac7b52316465416890a2a81304942cb830b281205d2a9dc5f90dbd54e61f183feaa6f22843c48e26aa6b004400b807e928b15dc1da894511d954ce13482652a63010c9ca552f83fa07ec7bb552d8086010417754bfaa5a52fc671552d8dd21bb469054e5a9ca2012a95cfd71ee6036480a410b8216060aa94c16908160bd2a93c015001a02f2a92c76723b10c061ec83010f65548e2cc83df02e954861e186db0b061d226cac3df1b29042ea71810aaa1b543401e82eeaa3f0fc4a8ed18927f1546e34e91e2aa3352ac0bf5517857a52aaa89c11502e51e8629f85048de747dc3d0424984921cda0ecc5fd0bf20bd2085c1d902161bcc1ae835f2a251bce3798182aa2b17fc3415513a17e2f7461755118242046c5c546f382160ff4379550f8d0a0314149550b8d3a0a4aa83d32105251bce1b186f303b24764a8745d98bb2174c38251db8a6a131c8a4c41323b5042e0858182909b50043e0410ba29205fc37983e307820ffc0858b9103b231341f7884d1a4a4dd40e482a917f54a1611c9446a29305fc08582bd24ea1bcc0bf815907820f8c085928522920af496d83ff03b21ab436e8e4b24be063411294aaa2930af436091491ead4a1637983e3250a53f60c8818f05214a160bf83c127961bcc08583e30d9653f41d986f30782056415e92db03b23b6408786dd0daa52ac04e82ef2a16541c0ca8655250953f615e86f303b22ce46279375039252aaa0fc1d3283e018c14951858be253f2085c6f307c605fc1e083ff021633845c883d707de213469285990dd24fe48c28750aa0b11cc9bf54ed8b461d82a55c3c11db2419e0879066a76f5024183410b8de605fca76869d07824f2c0ec95050de60f8c085819305824edca55410b87824f2c37983e302b24b6c17982f1021604140c69511035a541c11c8021039617c4149551183b2543aa76c6f30d3a53b29f1d44d07be16649f154ed82fe0f049e581d92a0a1bcc1f183ff29da064c1c982c1057e0b8ca558ed91a8200e411686af0c7a4eeca8554ed82fe544408794ecaa2307641e093cb2a1f5414a55c2a92955543617794f9036d53b60bf83c127960764a8294ed05de06540c694f90de60f8c0ac92db0d960ecca83950d250b08bc39b928504a553b604e80a702de1624a76550d8de605fc1f183c102b24b6ca7c82ef031a195436a950b8bbe542631c86b4aa0f0f040ac8f57052207342ef5505967230946938c4ea76f54141c982bf052a17c408593b6aa0b0f040ac81ab25b60bcc1788105035a17c42ef9503839a0a4a96dc73125b54526144832c850f0a1c8a45501898e14d42c0841309e1489e45292270e520f5c0ab9187114a365418180c50ffa08bc14a54ff87260a52a7ec2932902074c010430387b216646db830302e93d5e3978f56a9f7010402182f48c4f0a54147862725e1480e2c09202a61f16241e0930ea9eb18fc35c5495a6224c140b746f38de607640c1836329294c5e3769316a98b131c27c84f50a6a4b0a865c8410a01133e267856883570f0408581aa8de7432c3798771298953be36d9274a7eb1f0c9cfc7ad0299432e0ec90ca8de70764a6286f30ed6432a9b1c18d03260bc299bc4af08e64fd2833d4f922b60bba379c6f3030540662cc83df20cd1bce0ec93630de64064a7a8c4ca0330af40ec949502fe0f0480c94ef053e25f49cf8ed9078205640b494f905de084c99b8e5f26721cbc1cf533788da142c35a855b266d53be236817f078207646068b39189e532c0658f0b048a1f1c37388ad188e51342d086850a163b6280cc2bd03b2525480c829f1696324464183df0b32509c44b9067a30e22948335019857a05fc1e081d9181a2ce462780cb26ea091437086e7065e311c76c83c102d24b8c17782130a264062379d4ef0de54d8e1e583e126c60a7c37954f985de181c17954d58b4a1a64236850aa98b0764a6a90caa40b11b4257868f2989432e8659204a9ef461c7154e6b821e49d417a82c11cd553d614f8c8ea9e71f0c3d6814aa9e30894116805f23cd53560bf94d507824f2c1ff83e103b253bea65829f26c553b668d8cd51a4e2e1299bd337073d53560bf83c129aa0ffaa75c5870cea1d22a74d3ff115a1f1c6b254e78e561f4aa72c8a51b6d538e3b880c2a9c318fc11554df893e0672a6ec0630255536e1ad807302a10a061ea88a50fee0a043fe54d982120bcaa6bc04524fd53561f283e10de5534e8c990a2a9a30d6c0a754cf8c521c02a66c3e5275d51a63158700a7970f94a345363989e4f2c8c29362928b1ef44a254cb87b60f745c954b587ca52d2a64c5ff0bf21ac2a63cf631ea608047b454c5895e1a542ef948d2987181424c54c18ac2154c27954b58ed64ebaa51c0e71e595256a4a829f05462e8aa4acbb505523032a49d1a507e135b62cb8d6ca247448c0a84eefa4f2003493642ed877e099c176816e90f33bbc43c5451a7b20ffa9c6c3e327194f961df81af29294e7e648937516954e363b883fea71316943af875d0d3e3b329bac59907be0af419694b105bb1b8408a938c82c702940b141d985ba07641f18182a6d70ed445f525d840a08240f790e2a44f1a14a2651c3a3861f0a0ecc2dd03b20f940c14ee78dce09125e8c3b523291c7e45587870692) (ReplayFast.packedGroup 6 0x590678d80e91ee558fe5dc95f9165158f649c82ab128158ee78f8f8f09023dfab1cca4328fe28d26aec5911ab9497692e963903e2081c7b15639a4ba3da40f68f76ac6f161c24c4e8b8b9e3a2ab1ac3c1270e0bcc178818d255958ceb198f6703ca3d62b19c1fb03de4292b18c589093153de2c994790b5a0f7c1eb885329ee337ab17c3db03fd58b60c6818f0451589eb138a18ac571b5435786390c7a4eecaed51e1831a4782b14d1fd05e9589e5028dcb1449589621180130bbd588eb1188c1053a22f2b11c2ab054a2532b10c5cb08694b7e97a91aa857f0afc96f45db8bb61a0c01086dd021213e22edc5d10bb61a0a2e5c5cd0b9551de2c9947702e5587e36e82f0961715bc2b8856d1615587650c82a72bf5580e36a90c6a9b315bc2b68aa0a98f11a420984190d054ed62fd84f0957f003c00680d689c313849da487f90fe02940538abe97af2f5ca6382ad054631baa63ca890542297a5ebca39175e0a945eb53818daa5362986d381221547860c78222a14f0cdc1f84ad7874e0e941d48ad6841747840ba41ff8b2651dc0ba41f38e5a0af498641e783ce07fc0f981eb0406531a0ffc1e7041607d4a6341f39eaa07dc85041e783e6429c0f381ff298d429e87181e91eed07ce85990a703e63d6a51dc4b7096228ea866d0cd2c0607ac1018f66ac073d640fb90a4a19b43347ca81e921e557f6afe9602abb7177ca7e95daac3717f4959561985562c52b0bc5a703095856530829d149d584e2b7856d170d584622a845b09f21ad436e8682ac1f15bc9f055ed853e31c252ed5ed14b958362b7856d19e5582e2af846d2b8a13cab04c4b71a05581e1e08159244746bc911839eac0b037c0718f8aac072cc45a1829f144143d613e827721e9580633c8ea2abff18cc3924b1dabfe2c7415282ad162d57fe50d8a210542285a58ecb4305462c72afed5fd16560a9450c55fd853a0aac50d55fb963a2cc41548a20abf30f6ca3c55f7a84e28aaafac4b517c557ce3b5932aabe31b5427c55ef900616c2af6d5ed2bde29141538a30abdb0aac15282ad172d30162968075096e113a5d6c58f0a0129ee1a48a7a94bb2eb452e8a4b053628da5d6d5ed180a0aa45d6513f8cbe0ecc89f55ef853a0a8451755ed853e0a8c5cd427f87b6055c13f55eb895e15a42648e4aabd30f6c6b247a18f42212aad2c58324661d12352c1d50d4a0a4a183c3df02360c1a9a5c3b50f6a462c476934b013a5692af3d43f057256dc3fc55e58a5204749fa8d64a76f15d47134307a76e4fe213fd1870fee1ff40b8827f060d578e1cf8311051d578608e91c2aadf0eecab7551183a208aa915d511245502262c58088abbf0f5cade55dd8c0e1b7a9adc3e926b5576e3b085dea94b016ca528080abb3180c0dd55d79ba606ec3018498a883069ca2055d59e3e3fa40a28fbeaba7006c00b80d69dd73bac2b45173a2e650cc3a0540987ae50229e9d3d30e45475e1e291d6aacb046cab24dbb8b0a0f140588dba9e170f74785555587ce5552ae8d1871ac9573e8b994330e8553cea798174ab9b0e8c16c55cb8b423742ae4c1590fa5571e1d4873aab8b011493b4281914a0a042a4921eab8713342b455c18b0a4dfaadfd527251109c61388306a49f18a492755bd8f861feca1f55bb8a620542adcd3f90f861fec374943eab6f08c41d5837eab6b15cc42555b3875e1b3c39b55b18cf23a9aa1fc2b9067650faad7c3df29d156b619d82d8ab0f02c40b742dd87ce07241ef85991b5e0b741965547869e561a4a8c3c712a1522615c83cd2a8e522418455ab878e0e7aad4c0f70ad1569e0d482249aab18f46aa4761803a006406b46a387d21694351869f0ec10c2e19d830aab4b1954133523f8a5248faad1c6c50dbd1a8e2d285df1d9a1a8c3b0555387c60ee4aa9551f87be547aad0c2c50659567e0e483e728890b5e15c82d6a0171534805559d83920f9c8dd559b89a21b22accd59501d203ac7935597a04e037c7c955959fda03947c955938e5e0b1c1cf55918036004405d51eba30e22948f5558f877219dc3b8858323a15636342874cab170e8cac0428185720a02ac4c6e70e41561e8d391a8ab0b19e435d48af876a22a445791951d81560e0c6818f044949c6090927085031ca43748280ab030f4cabfc34f07e155f633a8740aaf7201445293fea8171ba4a055579823a0532a85c0c52a150a5e1128297045555de2cb8d2085331a1414c540b87b20cf415c81570b3236dc12288011156031411787fb28160a3aabac685052155ce3608700a7b70fa49ed557187c255be1b083feaadb187c2ef556b8f6e1fc416c86cb2ad3160c3a25567839246c2ab1c3e703920d84ab187c7115a36dca2686e10d0a09b2ab1c36107be16646ca8175018a0454ab187c4aacb0f5c3fb9187060e05c40de80c5051d558e1c98daeaac31a74a37539fa73e1eda8cac3b523290a5e01e8296a4e30f6437792711b4d557e3de88a310955576132955b808655662fe81b8aaaf1dac8ec5555a30e229480c839323d5554e11991b511521f048f547bf8f7e212aaa8c7bd114646a2aa7c5772a6e46a2aa6c69d0d6d552e2bb8e26aa93201caa35545898e5512aa3c3cd07e146d61da85770f6a462c8da51eb87be47aaaa2c6e10a39550e15c88a911561fbc3fd878705b20c2c09d8720aa8300ec0894e8787ae))) (q (ReplayFast.packedGroup 6 0x2c5a171d49302cd08f6452917883b71f8412941b78b22164c2c78b8e8223169c0c1930b0782044434786950d3a1ab4355823d2be6169c3b881db08da4c3cb188ea3021e139420e928126c60bd473581b683b70ff41e0851f03b60af4087927505c653e436a95db0bbd0b8e1e0810f295649d4a7c822b0daa497a0edc68503b6536445341db8782056434283f505c6076c8f38e73002a45ac7ab8867047d0b8e92e822b22ee0b8a453d3752ce216b44299187114a582c91a8a8685c7229c2c985ad10a62294a2682e32c7d57e627282f2aa53032cafc53758b22164c516533ba36e509a99bc3d11ac9399e0348fee97a70e4c6d944ab81964cea171c0cb177104462d3823d25024dd4255817f030621941fa81112c5a08b4739822b0782402c9a486b51cc618b476c810f05c6531427c84550a750b8e36a82e31cce177a088c5a703060fd43b8817f0782219411e928126ea12ac35a8e63235e3b64087840b2a520bbc36585ff0daa0e4c15e82951f9e497408893370a75044632a851f2be6109c29a941d291a04448bb858d0b5a21548c5924b17a62c9c5ff94a117ed53de8f08640a6eb08f4255845b0c3e169c9ba547b81be036c0718f1ea6eb4a047319349201614ec0bf818310ca395c3e983c1021e0fd423981d928f658a2731c55b0aca12ba176c10f08ae3b6211ec2ed047a12acaf985a726561dc473186ab0d3a05fc1fe886707ea3a8c23196109cc708f499583fd05da4d643b88867095649cc231925d22ee0fd4af9852f26e935ae97582ee85db08f41df84ab0b4e1ab4357900b2bb6187c0c183fd07ea0bb4731817f02b205a46b54e63a77e099c0d886409ad70efc0ec816f21ce19347318f5685db169c11e84ab0d5a402c30f818307ea0ff41df86af2bb610a431d8d6b21ce19347ab82ed02fd3c5e07580e91e2d0bb611a94991cc60bb4b1a53378b424cdaa63c06b08694dd692e9374a923005400680b8a4ff082c2d7501b8c5a177a326c193203508f699695f30b4e08f435595210eee0edc34e86ad0d5605fc43283f50b0a043c76c93391eae193493f846d2c62107472f818d03260bba93fc4572a4e131c8be464d88d2104c20d8419017a007472f445789ea13cc36e844d808a108a11ec4570b4e05fc76c810f0b0a12ac9a484f325861ad429784ab08ae169c0c1877102fe3b64087858507820fd443295f3265a18bc357861f03b219048f0901b24ea0bbca9686d50426177c149873108e6194c11e937f095e02f4934858d23560cb4203844d292243d450d8a6914c6528452d444d889a15bc32684b7203d19365bf8d091a225284667444d8b5a2164411864d096e1132326d27f2c32032ca7b44578b4e060c3b8817f1db20f041fa88652be64cb425584270852115c35a864d08d2531c24b809129021cc41cf82bd2cbe3f3cb08c52f2caa45dc9bad0f326e9115e08783c10d5e076422b863f298252ac8d7901aa6eb58e49ba8a429f6b584479880e51f6959de72b8434acc30d6451b501b87260b0480d56058a5a148c54a50f3ac0a407c0758f30a1cf177c11b90e6a03f581480f4f67a1e63e540f88f66ac5358a427c51178736445ab08c0db01be3c822edc55f0aa213d2088d1e3095e157c2a8847308ea116c21484552c221ad408885daa8f746bca3d5405a80a214ab15c5912831588615382ad14ad58761c5838105e1006e00d80110179582ea26875314360f5450f55db831a5872977c3bf04ca4bbc13454838b161d22255c4ad09554eee75f8ecb0e3239e2453cb1b28fe2ca2255d32d0b4e12acb3495f30eee229c06a83e302fe53f411982911ca60efc0ac8ed91eae4eec12f9482a7771ad431090e6a4ff2d8ca3f8b80a2ef15bc2b68bf089574cb4af985a724fe229c0bf86b51db212ac36d86752cc112ae76c83c101a6035435a865500161ddc1fa94fd277645dc33886652bb64c3c236842709565234b1a872f09c145de2e592772a5a010c1169176a7773b642c2810f0782582c32692c3298213cc9bf84cb00424c3cb1048a78b4e229c0bf4a138ade15c450948a7914e3b6293fc5a72be64cb435795210eee0fd49dd846d0b0249648d5808f083e49fcb3b80d5270e58d4b1594aaacef12ac2855491a92215bc5158aa7150a52845575491a9ee59c29ddc5a72be61abca90877707ea0edc9969677277605fca7e810f1db20764b3092770daa54b42ef8393292145de1c982bd22ed59de2d392e32ceb05fc76cc3c11db159ce30f8640ace3287ca3f8a2cabb714ec3e9872f085e576ab37c4491c3d0afe26582be826b132c09a566d8ae215b4506566b80ea053ab01c2c12c05488e221912a8c9b11a4a63841b0e6219349114dc78762371ab34c6772a414f269e4820504123a02b33c3a702cd42267c59089026e415ab0ec19104c95866631947f18fd57eeafd9619055a5872b0cd619142d59963018682acc72a8c2588a9aacc353ec93b565f84561ad42e591e6acbb1954005565b854a3022b2cc62d29194dd69ba8a16abeb0f7ca3c4feb849a092c7f54a3b947657d451c55f7abee2862b2bc0e51fb15956b2a8205040e3e52b2acf750412444ab29cf8b01ca3fa2b28c13d2111593ea3f8a7eac9b18e48f3564b8bf217f4178564981d23c82b1bc5872c6e535c24e50f383de08248795647a3921ce2b22c6ed2129590e1f083e31f9d) (q (ReplayFast.packedGroup 6 0x77e31a81df2cbd1f6602981310c121cc42b2839d0ab6154c0c687d9249e3c323ecc05302621cbc395870b0fb122e617495dc8fb35774784477787fa1c1a25fc8b91b5a08740008d4f1cba014c0f18ebf01d6316425f84ad1de112fe395872d0c2e09e409892cf0fb20fbc41884bf0b4e1ddc77c4c599b5a087472e8ebf0e620e6c39783910aa61cac0c6828f1b7a398c13b86252d36177c75086030c0e06b477693131de611ec64286cf18b122e66d6821d0002353c45c8dfd9d42376621e8ebe917337646d6821d1cba00046a781e30aa615846e68dd305d20d7c17388b909e937666d6821d1cba00046a781e31c1637346e982e7026e37a26e6c2412d36014c3128ef11d7e03ac17c4dad9ad200041154da1828637a26b4c18d0bfa1df6398872f2ad9158e2f3844325cd13fe3988565073a156c2a9924f1d6110ae01280271ad1102638c8d5a85fb1c2cb48969c84371894b4d41c598ce1b9c63641c38e5e1cb4a5341c183823a7421d8eba838310fc2228e9880b33a543898f148003018400084372715000610d8211043e078c1c883972d2e203c0008e811cba016470581c1254a117477a832d09fe4ca20e0c001043e078cb4b880f04363a041088e5d00b2382c397872d038636f413b8057098a0704932860d05f61df477a41c3843e084410d80012d26078cb4b880f1d0239743988565073a156c2a9818d095a3bc430b82790386071417f924f1de907162a985612d31016602c82fd02620704b4a8ef080035a5c407821b0422078cb42886d239e00040e286131bce102402c9399026236b42568e88881337fc6d0842b1c321cc42b2839d0ab6154c0c68629249e5a6c30186071c06383c70a84091c0d10ae17f81c304f212b470941c5800208446fe821b1c9a00f40e2806108ba02020e2c1411cb100060f1821104365a1443691cf00021834309928c8003078cb4b880f0e5e1cb4000842b1bce07140e3826f05f6158c314877d8a361c222b1c2fb0436158c4428dac8ac7078cb4b880f24ca22146e6442b8422086c0f1968510da473c01e8391072e1df4196928d085637648fc8e5108b24912215c05d0ac610ac040528d872e0e44108821b0efa0cb4398872f0aa615840c6969b0bbe39443038e69251a37642b1851309e11df63988565073a156c2a9818d0c52493cb4d86030c0e394472a8e61081239a2000c1e30422086cb4b968510da473c40787310aca1cbc1ce855b0aa61cb40c680010efa18a428d924f2d361c2430382fb2d42394495d8e68ad43379c0e1826f110236c495d8dc8ad3f145437f477d8422086cb4b880f0efa5a2c6f38dcd0e2636b23bec3970722084410d832d07361df4442569d8e261c4473e569790d6086c10881e32d0a5a5ab4dc7310e5e063430485de881317ac23d8408ad2f087c108821b0e6215941ce855b0aa615840c696932d2e3bd492792a52d33181c2785697843e084410d8e810e621cbc1c88397031a1b8419684ff0bbe181c3878ef2ad2b09dc2568dbc89ff397417f839b072218941488ef104f2318c215845d18ce3b5c27f81471c16158c6f456939cba3a04398839b0aca1cbc1ce855b0722154c1cb818d0c12116492785df1dea0cb431282ff05223bc413c8c62ad0b1cc42b2839d0ab6154c0c6879b0c12493cb42569189ca3a323cdd6911c9a1e6c73a56918e621594397839d0ab6154c0c69691249e177c31296930e263ac2b49d21d0e263c32b48c6030c0e5a3c30987191cd15a3e447968d8e323bfab45ce4d2d131c4c7365685ad0a5a1e38e87111d1d5a16b428e7d1d1e13943858e8cad0b1c64b4287131dc95a1627296838e263c426c8c5e70bca3ab2260c47b0bda364426052dd877a4b72041c05f042a020ab40c05703e209dc0114fd1849a3f42b3fc605218d198632282510cc1008e309802290bf0f4c2b7885ea40311b4900553185d254c2b3ec05d266559ee01d9244acf359e47ce81471e8559e60a4814320c141a616682cf20d159c60a08f50a18300940f790c09b3300a46cc566d828a4122b2fc05303de01e2b2cc05f266559569cd9418ac7f157c2a884f0ac3b0edcb0e83feac6f1604278545187725142a75c52f0b61524608d83d703fd4b763b98744a31b15fc0b750c78af214cc8c64da397a24b740ba4d85857249c242fc3a91b46357442a885f23161e2c509d3e10e1e0fc2446c88d27c11e8e1608e4b1b091a3e2d388650fa519ee1de87710efd19a612680088953284cb3684a90cd2187c33a86b48cd312a42b888b1142659b42b586690cea4964989841d0cf61e8c36890e68cf711b4b1b94912ced19a6236872b1162104c2129313141e195433d86690bbe132400585690b4a2854ad78a04895359b42b88a13116215ac31284a908da1cac33a868f262648cc20e94eb1cbe0e0c1c38eeb218d11be334846e8e9319ec36b8748ac730f7c9ff557f874655fab18c767207558b62c785210b5958661d68164ac234bd49894d9f87ba35720b1c57502c50a360f88d9e806700cc146560b81a64a12acdc2c72b35564e1cc800b0caa0e1c1344d41a9fa3502400c3d91001513e035944ea927106c15f802085c70e9c171540582b6564a9b1c591280a16b2994c513298d4a060c79658a1eb3e0421d8f94a05743d48088279205539ce1d98738962f16442c98b28914f0ea499442f5a93a) (ReplayFast.packedGroup 6 0x3ac1598bf317e21304297885e89bf06340e38f110c0e3ab46d681c700024c8418e8de0838f068c6b482e720360bf40e385e309be3944b4080531b62224c2568ea889bf406c0d182fd05ce35a40e38e15239e21b46c682091c0e1e6a0e3cea11cba00ac2f6847b01d6496c92441a39ad20b9c80d82fd03463a94776802b0bce071c73081df83ee184c07581de838f068c0c6872f0e62071c77e86250bbe181c77f82e71d4a00ac6b48eed20360bf4000846309be09bc9418dc101d6013c03c87930fd20acc38583ef0062430c2e141c7834635a49b041a3838e35a4173901b08120bf4000872f031a102c301917b283a3c4431284ff08fa361c6c78d730bce068a27fc18d0c0635a427f8ea0838f1024000839b072206340e38ea52576180c3428f1125060a4472882791761071e9468d6905ce102417e872f031a00ac0e38eed0c0645eca0e8dd91e2218343128e5d1de2204e13c9252838f0b9c015806f1ad2406c946846908120bf4000872d0bce490440991cf101e21b49418bf3038e47cc98f41c7a5060b9c6ff8e610c26014c0e382fb0dd222e40184dff831a3c443038e131bfe3bfa946c40905fa00045f192839ad20b9c204872f031a08240f78eed1cba45ec2b1c62d28390b9e6b4901b0002063494682e70ac6354c6a1840b0c064c7c6948f110c1e4b9c69d4563a506158a98fd01b00021cc4397818d0816180c78885df0c1a18946c78e6525cf07c427152bb8e621cbc0c68ea51d52180c72d528380c200f4000928285cf4a3480d840905fa0004398839b0e5e0e442a98561031a3bb47508d4f0816180c6c38f110bbe11f472e86251de20a4413c8c77176211740f68e8105ce13c2946c001251a4aea967d33309f14aee95d87310e5e06346a78d570c4a177c303886aa5771a1432a86b4a53b0004946c03d264d499638b871d1d19496e92d965ea4a707bc07280532749223e3868eda89ff223c27f501b9ad23afc80d8d691d7e1cc42b2839d0ab6154c0c68607249e0b9c922cecf0e2639e28bdc7310e56599280dcecb1c071c2c38b8ecf1c263aea6f0c88f1d61376600087310e5e063420586031b0e18dc2ef4dcd8e5e1cb4315831d0e01368602393b28d7b1c2c78945638ac615842a984f08ac700048bd94c0881300042b285530936102c24c42fd886e0bf42b186bc85fb10246b482fd1d4217266b4818d0c123c4472e80011bc607bc6e642fd8812112422585c91b421c4c38582fd05ce3b2a6d0c55b031a154c3988565073a18249278ece8b931cbc3968e9d111e1724758488f8e261c2c73a82e71d5920ce3988565073a156c2a9818d1d52182492784e51e1a1c2c78446bd831a10246a186090ab6154c3988565073a493c6af8d691a9e351c2228d4b09ca1c2c6ad43299aae34ec1cd8391052207c4194456380024a72204c4090876110c21b8001253a351a204c0011ad237646a7843725390ca613c8baa82634c84a5e889a800300040988213065218b4b4d84090ac637646a74563888610ec6a344099a863a842248e98865306340988f110c0e0ca4107821327750ca60c681310652181c7884329881204c4107821303c6063419485630c5a3c44b4d85e110661af431a886d239e385473a813d1c051af67508e0b01d600ac23d80510d7920ce03681e3203620cc7408e7523f23772419c0eb1bc220cc437888f1b41378625d847b02863782860ce8d0e2e39f280dc5530ac213c42898fee9c2b00ac98f4563826206342b186091e21158e70a8329081204c4107901b0c063a1475285632d1d406e098818d1e231cc4397901a9c2b04c410987310e5e0634776862d1c290ca62048131041e084c398872f031a1834b4d83291e2238547764f118262084c10784090c1a5a6c0c683290e621cbc2e18e158c06177a2e1d68d1d090ca62e18e751d421844758813d1c06146c19445c38b861c26015847b2492205c41880eb09751026098820f04260004398872f031a353c69f862d0bbe181c204451589ce57e225fc515097d0ca6397872d0c560ca43844dad8e3239d225fc72f0e5a18ac37f41319b5a12fc0988e079c0e39641738e691c261c2c7364e138e5e1cb42e44e078e6215941ce855b0aa606343888e6d249e181c703456390da473c2b14e0f8ab6063430485530e6215941ce924f1cda0b9c3858e689c0f1c5c7344d918e5e1cb4a6748b98e5a0c7a10dcd47088a352a098c001026212fc10d886b9ab61f6e38b8d4b0e5e1cb43858d5f0b9318a428886fe84370b9c6d641318262203c43584bf0c2636b40f1872f0e56172410d88b90bcb18243988565073a156c2a9818d1b221794770924f0e223c4210dc2e704351f6675687171d391726098880f10d61f6c95484bf0c2636b40f1818d05ce172430487d91b2137fe38580308fb3014c2f185e50fb23bfc22490c108aa4b0c6c94d919b22112431a4d918e6215941ce855b0aa63b2c92792528b9336b41738131101e21ac25f81e3043736442e4844908863a62098c053097e078c10d84490261379e02981319bce04c462ccec7095a36d23ecc5e51d95086e6d6872f0e5622e43ec805303c612fc10d81311bce3aa42568db08fb312fc10d87d910da473c6c892e68fb336440f185c885cf1cbc39588b88437014c25f86131b5a078c098821b1d8e03ac3ec82e905ce3c246f885e5004e)))) (q (q (ReplayFast.packedGroup 6 0x3c14924847709be3ba402c87310e5617dc07a86a90d0639c4787824105f121be4ec8d631da603ac40880011c923ad42fa803709be3ba42048f150c22077c8c88e7110de226c954851300f2014470e49d990223ad40308ed3000239240ee92891b35204675a88111df210ec76948119d6a20446b1843d1da5204630f80590aa61584030822126664a8427c44df90223ad42048f1500b21c4477c84df08824c546b144df88123c5440887111df2187c28f87310e5e156c2a989d90bbe170426f49d98a3e154c2b085f909e1204620488110c3e276478a481188123c5440889d98e223be2408c51f00b21cc439785fb0bbe589470084df25ea088476984471ac5137e29789d8881301647098629041a3ba470e84091df2137c40892f489bf3ba402c84df1023088409f8d6289bf154c2b084de8faf4bd426fd2a109e110267098ee90812111476944098002392402c84091ac64afc73881eb0bd2083470e8e131dd21c5c6c88f1305f64a4409d87d71bee473c277935d1d6910261068e1d1c2604fc774405988123a5402c81c31e2a1c3c38a8f1325ba3ba202cce9500021cbc1c4872b0e5a0e5c77c84df0e3201647748f132cbe1c02204c8110c5a10246b18e95027a052470e93291dd120461c88397065a0834195440980c257e420496650aa6158496e96851022086496756858e5e0e443968397065a0cac30e969ea5bb000439783890e560e5c96e5665881257e400083890e5e1cac1cb966525bb4b74a9d566583863c5474a870f1e25597e2e692dd24f91026afc92a5081157e67748e952bf2050470e55f99dd23a5410687151e2957be2e686feabbb078c0008e4903f607946b196591ce156861a69188ab03131c29984f0aaf705bc27984f5008a18142478422aadb220c8f654ed87ca53b2a67c393070a0bba568c1fd04962b425ddc35506b22eea6d5c6031b5552f66f2809ea52700449494ff18d8256827f2cff1297a3fa423d8fe4a97b11fc240912a9fe3451c7f8847d226d529e1d38e9ea5db4bb442a54738b3e1d623c9c3a70f25504e2748ddaa7e70fa43af53a587c24e929e4c35d2419496e1f2925aa7770f8c8dd4d978b22365a6c6cd8d22f14ece07d8164a1731d9c85c53a586ba4eaa9ccc3df1ac94dee2b78e72a6c34fbc0f4820321f1438e1fe822c99f733ec0fc81fd03ca438a3adc3e50eb54d4e365933b857a0d7493a531f8ade57d2704c24b1c114b9e3c2873a8cd30004334528d87364a328d9d1b3284d3da60fd81e503fa3da2850d0a103de3d5296ec4e905dd3d7e1db8f5ea57709347e952b5a1b207c485652af8b221d3294ec0c527c54a360008264a50751cca38527f8762093c0b3526580020e6c1c48264a4b70ef43b383fea06b050c81a5189a66e4624a56482b8b5620ac42c52518a4604740ff522da45a0fc2920d5f3275d48be9ee8854a44319d4a14483786ba20da8f9c101029946de42994eaa34b4dec1ff519389d205ba8bdce7f0c81449608984f88e870f1c33b87429f774cdc08e93f49f731dc433b94528e7b3eec7dc82cf049a1cf2861c6771c9d42ae8c994ac9dcb0f4c772501b879205ba7afc35d26a53c361d492989bc30edc6f04ee5874655ecac04e1585720cf437694089c1f1ba41a381bf21c9381e85581ef1ebd37fe2c184f29bdb46940b24de1857a0d741794dd987523a7a6e0c0c502e536b61e98d5c9b2f12d42d74d8da44216a26b4c3e324a1104623b84109abf15f42cd85c097e3093434546f38de6033a45cc24b1fe1224eaf788a0906f0edc9e548338b260f5c93f4817a7e639ca384c70917a1204e15e83bf28251f6e99d8dca8f731dac848430b85720c2a3cdc0a50f711e4e1e983f08eef0d5c17147138a5e16b2384d1b71b01183636580fb260d179639687d28b93027469c45c38072449218ac315255d14568f0894089ff20dc0c141dd88fa07721ced22f09e5068e2be92dc80ab18a495a4027809600043e6805480030e740138ebb03465a6c00088cf0a2a39e41748ecb0e2e1c3427f45158e2a1c7427fcecf0c3a3afa26fce950e3a3be2215c71924ca3b821cec39d0002068c4678389072e14521cec4c1004e3b4a17ecedb0e3a3a12173d69d2d0e3b92159c3b5234e3602013d29d034610ac2e4818d0346182478882e71c1e068cb4d86250002233c215818d0c120824075855b0aa61cc42b2839d249e0b9c17482b30c1a378c120840705fa014c0138079255221bc2f282f9106510ae00081a3119e0b9c1748d5b1ad21f6c6a742e783465a6c30480010e6215941ce855b0722154c1cb818d05ce34fc6b48f11249e18946a78d3b065a0ca66af82ff06510b9e0d1969b0c5a068c2e480eb0566000431793c909be102c31780eb03465a6c30680011bc6090430482fd0e6215941ce855b0aa60634927862505ce10ac27f8e891026393227fd68900a61c4c17c8f0c89bf00040d18de304825a6c730862500a60be477e44c18b7e1dda013c62f0346182400080270856102c0188ded0e263684742442b83461824000802508563684173440980b23be2159c65505650b9e6c38d970e2635da159c1a32d3635a431286b4838f014c07581ef05f1068e0c681c71e2217840d18d6905ce406c17e82b30e123a82159c1c70002118c13781a305ce406c20482fd0e561cb426f8e15102e1fa423d802b0412) (q (ReplayFast.packedGroup 6 0xc7418d851c81ff03fc01280011c6a3afc7768d4f0bde03ac0fd8029248e1f3c3e887e910624aa415a82b107de061c23b84bd0b4e1c1a0c3c045010a061c93b8dbc830f000471a802903f603ac027827700f23974223889b1dae14cc38340ff804a02142b28553093a048c07f8ebf1dda353c6c3847f01d6293a07fc0250246154c2b2849d010a000407f818703fa0a346a98d2908fe07745cf895d0c0a3c44113428d889203ac52641dd824603a4526844910d5061e0008e391a6e35bc23f84491869048e000812309be38e2091c24d0496362a07fc0010012351c6bf81fd10d203363e5880f1bce39540c78f110c0a03fa012c08500021cc4397872b0c024b0c34186ab2502089c06680250012351c6bf8ec71caa039413c8ad0804b0e6c1c88291024607c40124123800234ec7108e652cde35ca012c0010c26048c0c38d371c7a35bc2248279004a494a0c3c5e9049617b46944123973a2e5c22482791aad03360008e351d7e353c6c38ef11cba3da4075824b24a90216000839b0712098c961928c8107071c000872f010a020c71a8ebf1d42048c12081871a9e10f407581fb019a014c2b18e5c830f0e6c1c48001093d048e0e380831d423afc02884c5038e020c02881230982000471a81fb1a9e078c0f28e5d2cb25302091c1c701063a840008e350bea00dc04280510e621cbc2a9872b0ac21304091868308ee37e440d878303420b2c36f84f08247154c2b0948a8107021402880010106002474c85f503fa1aac7638409000200243558ec702463a642218d4700c2061c43492891afd061e00080090bea00dc398872b0fa247ec7018ecb0bfe10443414123800200240fe8e99006e0e6c1c4824104c6216c8fb886d243a110c35e8d4681ff3b2c38587d681070214028818701fe1aac21d8001024638f40fe81dd0072020c0408e6500b60a346e241238002048c27181f11c424afc7228711098238c2271c60f0876154c2b084e3098213c2271c0010e5e1cac2ff86df05d647e46ea41238c1e10ec0fe918e81ff014404281870876179c00081230d56178410481dd0c1e4874271886d01fe35ba0eec0011c7a07746c745e18bc2355a091c051010a061c21d81230bc21aac6ab45e1800234dc0fe87908247014404281870876179c000820902461aac71e87dd2439048e02881c70bc2082421d85e70d5610240c785650e5e156c7889281095e17fc7848123256237c23c8c5e70813102490e45e18876000411385e11c4234ec0fe865781d628e22f0c43b0bce00041cd839103e21aac1488baf04f238f46ab803703bd061e0008e290bd2061c1258d7b0bc2394435e8d430bdb112401481de8bc3063c78885ff09821f620c3c0011c5217a439781870bc2350c224802903be39442b1c18f0ac517861cd83890002061c24fc6bd04c5061e0008e2903fa061c6a185ed07360e445ce86ab042a3aa4728829104f2301a0c3c0011c521124014885b0d5647dc754886d0c1e4e12042c1c700a200041cd85650712154c395872d04ca12640428e991c523a8475281870bde09340fe8791187630f461a895b173a195c23f8d7b0bc2089c6a18dcd00523ac442d86110dc6127a2f0c2150bc11e4675085ed898207022f0d2a31ca25a046d84085838e17842a98565093200041cd838904ca17b404286110c261e443eb847b186a09347228dcd1c411f5e7678dcd1ca91e4621d81c11c263b3a2f6c05100020e6c1c48265038e38d475f824d08f630d4262c43909823b5a042c5ed0aa6159424c800107360e2413287910876110c00486691a8e00dc0fe885b00c21f2c3e7880f10ee1f5c2408d7f254600e46da8085098a085472a47d78cd22e7c984821518b2131472a47918bda00043bd800908f630d43c882a915251e468df86348ef717b401b824d270517860008ec31c723bb42fa81fd0876178430886130062373473045e1a322102607f886c838f014400087310736159439783890aa6071c0c78621042e37342ef86af254217ec3568265093210242f0877b0f223bfc01884c1111d1e4600087911c823914260870d1c611e461268b9d186a07ec23d84811a8e4a8c6bf477b9d623ab4260870d1d39178603280010bc238a4752824d0f2200047148e991a8607ec0758a2e8bc3154c2b284990e5e1cc40c785df0bc237343eb8ec31d963b3c35f8ec7000200240c384010c8a18543bd88730f9620645f88d7f03f64a8c6a347d7887a10e403287910982352a3c8c5530ac24b3a26fc24f1add102602886ad1cc5071e02886ad0c3e154c2b084c10fae1304000839b07120e4411086af052209940e38d571dbe3b1c204844712b2137a0e3c00110221e447188e591a96071c76d48118002002472a88111d851e4600087911a7634dc6a9881184f209344a684de8f23078c000844701d61e447308e3904f2185c02993691b311e4626f800112b225cc12682791c41137e31e877c838f09340e34409800238f41268efc80b300fc953405180023924028805903fa3be202cc0512bba078c2a985610c3e4a8427c85530ac20fe427a405180b2137c774805108123be430f87df09ce0fe470e8df7044204dc6b146bd80c24a22204c4df1dd201442048f1509ca1af2028c9d91ac620440008e491d6a17d401b84df1dd23b4c075886f1df21f7c70e805100f203343c8824d239e) (ReplayFast.packedGroup 6 0x7046d4827d034239920e0c72f019a0686288882481ff1b84012808500a6070c01b851f00a200041c4872b0e5a0e5c5dc8bb701fe07d41788ba90d9e068207fc025010a014c0e1872b176e1cb45dc86e101e200dc28f805101fe1c640d0c1530b7e2ed20a9c56f0b2235742d6836d2c8d03fe73a8443010e34fa02ac39b07220a3c000862f044a070c28f872b0e5a0e5c196805509ca5a2c2df80ff176a2ee45db8bab0ade51fa07fc2771b6210ec6da40f180a60214317802500020894012808500a6070c01b805102a61cb4012808500a6070c5f5872b17d200dc28f8391072e15bc07886e1065a51fc5e540f18e5a0094042805303862fac2c880370a3e1cac5f4856f0b5a214c45280f107360e446cf874d05322eba078c72d004a021402981c30c5e0004078822917d61cac5f480370a3e01441cd838901fe098c5ce81230766195409881538b7e2f9a098c56f0b224b9a07fc0ff004a021402981c30c5e000407882290e5a2fac3958be9006e147c02885bf02d2022c5f38ac3269615bc2c8924c8117010404540ff804a02143178053000203c411481c3072e0e241778bbd056a00dc028872b0e5e1b7c2ff839b04ca2e7427285650aa6126407f85bf14762f9a078c025010a014c0e180370c5e00041cd85650e5e0e242a9872b072e016c112933305de2ef415a84e50dbe17fc1328b9d02461264951405580aa1c64b4140559d1a1c2c7474053804a021401b80530c5a01b41cb8391265204c43178055031e3c4435a86010002154c2b0822d263213e202ac18f1e2217fc35a8053872e226c28883910c5a4ca4197869d1f9d00de04280250e62014c0c7803705ce01540ef405981e2205201bc05900a6063c0428025000207047188e7d1d3a08047888037105e21b490e8edf095a3aec6dc80e30976077c23d85ff1db500de0008e31006e39f410085e923ee1a2c0d081530bfe093476d41c1810a009400081c10e3a38920e0c059010a009402881c103fa0bf473a842b1d12104470f8d76885739d4000839b0aca0e242a986ab1cf23a141328499049a11ec61a441183fa3a24731860f26c90bf631780011a7e08b432b8e7883831c740424059804a021402980590d96077a02cc18f00b239f4746843f1e22181473a40598e3a3b840e0818f0e621cbc30285df0c560b9a029c08500b2086c042802500020164395805107120e5c17381df00a607d627782ef22a1077e21590c080a70004029871d1a9638c472c85e90052077c75d4053800239f47128d3f1c9a39d430980530f2a1dec74486ab05f9070e00081f5038638920fac001040207d47104059810a00941c8839700b20cac6c882e680b3000431782250aa61584b3e805909e50b4e39785530e56158436f860509e50b3e8a884f2838708040f58e4c82a739f41678ee0810b0214012805100021cc41cd85650e5e0e242a9872b03861044a9d82d30d5e09940ee846502a6127415a84e70932127c0048e79059e3b2a24fc49f097a10f473a82cf1d5912f63958be9173a1b3c1268efe893f00047148e39087a11ec5f1449d80020e6c1c48265177a2e6407f843d093a093497a8e28893b4bd475241dda3c235520a9c465000234fc69b81dd02a6356a232c00108ca34fc0fc8d3688cb00040fd82051c490b4e395872f004a1044a9d85530ac24ed4169441187120e5cb2582d38efa175ca7b42d18682547a15ac001056a389472082d11ba90ad66f982cf05a637720e1c085004a0144398872f0aa615840e182b50822063c31082190bbe59f42fd84f2882301440e1802508220e5c1c8820d065910461cd85650ab60e443568291110a12ba15ac05d0d7a15942a9856125ba1abc24e846509f20ad407896850255070e02880250d7a15942a9856103864b74357849d08ca13e4204c06126310ad602f82192665070e0128391072e0ad40e192cd06550c763108219291d0b360fc81e51c990ad62ad85610a3a00d2042c02500a200041c483971d02021415a822500be0b3418e82ef251237a40008e35073615941c4855b0aa61cac39685611b0e098c8e3824b183630745658147027215dc76b8e0b0b7e12fc60c8ef50b2216b442a918b0e1e428a18ec08500020ad4112805f26310b360428001056a089402f8e351d020b3498c8de8856b021c042c0011c6a3a040fc8389072e353c116831d05e23bcc1678bbd1bfa000471a80851732093412582b4863b00041168d4f1c6a3a040fc8ebf01d628e4223843d1dae139475042b59b0e4b0c77642b1810200ec0b7428d800207f40f88e208437086c224844b1d75071e13e80cd1b51020e0fe81e51cb90096012806101064b5401241879212244414d890c819b15942ad85530ac209dc6e140258106071c0288001004a03340ee81871c6a093477641dd800234dc1268d52830f01440e38083004a033407f80010892077471c85e90052077c730862d113601b42ad8561030e1ad20eec0ff089200042f1824d03ba3884b4086b5095a36920eec001031e3c443028e410e16373472240ff8cd23b0a066c00101fe07740048d4703fa00a4066885a83bb00940ee84ad0d69077607f8001010a00940ee8d3703fa0a34696800107360e44113828f141234ea146ce630e621cbc92f860510d50776000855b0ac211241048b9d044e1ad4036889b0c5a061e34e91e70982))) (q (ReplayFast.packedGroup 6 0x20bc76580e91b250a361fb802505ce0a34041855b0e561cb42b085530fd215bc367899d122a14bc2c895af0b5a264c42985351ba1154e05a80830ba217741fb872b0dbe063c0c68e411cd23c4c12581e5049a0ff46c98eff02d21abc15a958312790b9e1fb872b0e5a280401289312b5e10944f942cd8ba2177439586df031a1f744618e41004a3c4c0cb83fd0e3222ea146c08307ee00942e885dd0e561b7c2a985610a721f5c27a40b5810617442ee83f70e561b7c3458f130eea063404185d10bba0fdc39586df0d1639040c78e6903ca24e44b2872d12ce00944a789630ade164431f884b2b06225c1b088a5243e254a041c08307ee0e243958193031a02d41b183ff05e20bbc35786cb01f6043c437812312ca4c1c47540b581060fdc2b283890aa61cac0c78193031a007414683ff05e20bbc35784ef021e21ac05a8499059a048c6b7895d1c721204714428d81060fdc1ae828d07ee0b9c396896705522382173c5dd0e5a175c380818f031a0b9c73881e51c910b9e0c78191031a1ab4357829105ce38f47108e4504f21ba44b642e7831e07947368e610dd209344a9428d86ba0a32041c3f707121cac04185ed10d60d74173486b9292064c0c682f105de1b2c07d885b821e4c1c47445ed86c6560a173c72d12960e242eb85dd03260634380893f0dd20a3477a82f105de13a4173428d927e177439685d70e02252c37483fd1e29020e0c7818d051a020c71a43f787ee06440c983bd10b50fde2f681910032064c1fb88728bdb21ac2f683b712ca17442ee86df0d160edc4a783bb11d606341fd9307224e437c07d90688bdb17b44354873873e0564437809e8bdb0fec1dd85ed10de063412792ba90df004c00e80b890d706440c9885b902a0e7a40dc013003e160420984990abe44922f6c00b235e17b440d483183e23d6a3ecc7d91c0d20be3678902904b42d41258fdc90370eec1db88b111ba230c39ec5772a6e36022f6c00b235e0eec1db83a10026007c0c6801d0172206c0898825105e17b4474893d129224e4476857702021ef445183f70e7920be40d818f031a0fdc1114825803e004c089818f031a0aa433480731e72079479d481b8026006403f86f907ee560a37cc01300321be240cc6f92b0520560098019003a056405c809e902306440c983b92bb659741cf47e9932e1b3c4fc47dd91ba1b3c46147d983f607947b640ab8772004c0c8818d003a02acaed47d78026007c0bd81128fa34d2caa441a18f6a462c0d047cf82be05f23d2c02524011e8e012937e8f2b0f64ade93f88f2345240b492388f071b2c16c477ba60e23c23acc80729591c6631f95828e23056439583c9235d1c1e4c786cf13b91bde03a95ba8d17253c36789648cd3253c08088ea8c270564309462b8df601c2313c3810655184e1f083bb235d17b649c80a311d1153633185ed0ebe15342ac91d1070a194a2f6c381071a47442a886528bc33b3490c442b8dee10aa25dc3e704660a540ac83c5073e0b0c16292c709750e6e0e4920c85c351ec78b8f2f01ca3eca0d7caad0dd22a0a05ac041018212642778de305e1022e045959307c608cc1db839505c20e6c177408b81160f8c11983b7235e465c0d780b50bc1179e2f38f4920f2050c81945e78bce3cfc09e90448bcf04e409b8f72816b0f8c1db83ff035e08cc04580b50d564c746a080b1261517868c181b100861e8a187d5af19c902d60d7809d07c608cc1db8f57011646bc98e83ff0ee21dd47298e4b021649cc6a080b1016a53ec9778aab14221b2c32a8944835f022c8cd83e3232e08cc1db91a304c606bc187938701a6189a2b1c10b152d0c3e1db823304c60f8c045938f0c063d5c8d78e4b24e601949dd42e18466022c1db83e305c249acac9839e85c30f8c119830f23060edc04582e1073e0e6e6f2806700da0a3a187c3e3011608cc1db8041263a1e946a04207861e0e6c10382051eb50e6e18790b304123d52187c1f92a5d022e1db839700020bbc1f1839b0116098ca9683ff0212158a045c3b707c60ffc3ba83b7072e000417782f10e620e6c2b2872f0aa60f8cb3a8169011602fc14a828f24be0c3ca61456380020e6c94682630d5635022a0c015001a02ea288d39f17a1138e6bc817489bf15e420991d30a72157c27944c58aea0294171446f847611ba260c4b70b610806100875c897f1bdc37885de897b164c25544bb84660a3c8d68dab04c5127e11980ad01a6511a24ec59f0eda0f943ae449b874e37b43c94465a30e45fa215c5a30eb110461d1954686531a1493942fd8caa04c214cd3f502e909763da918b17a2467439c42578eca0f0c3a242298b3e15f43ae82010ebd0876367834f1119083612b825d073d082e36d94c52a410806311854123a107d63248e5a83bf166407841c38f66225c0d040ff8aee0b8c07f82b28383105c059849a834323b46c080ff813a19546fd40f187be461c4528d950ea603143428e04810b164c10585aa80ab1c140f986fe80a70874b0d4051876e469201bc03f00c2116421a87d3084500961cb872d0722009401b805300a20834195831e80a301440788025010a014c3178001044a015404384ad01fe112492240ff800218bc112839707220cb41948d3e80ab395422480871a7501460788053006e0214317802500a200041cd872f07220894147805501fe) (q (ReplayFast.packedGroup 6 0x1cc03f871103ca3da43578f6e8e23063c0c68f611ea61abc41845158e22004c00c851503c601fc47e4711831e004c00c818d066e14540f181ed03f2081403f8f528a2b004c00c851510322502166c8bd06b20b321fbc18d11dd0b369a282cd0e224d0c1e295db0322063413180b705ce19541f388a711ca0ea41fb8a00914f24c449289191bb215cc45388068e2302e4458871107ce0fac46388e11a4e22d2472c18f295a216c40389ed1402462c2b995c6917b00c407f88e51179216e42d94ac922b063c0c88291051e1a1494e490d9b2a09f4a26402f805e390c92349038aea0b8a0fec1e503fa43e247ec18f031a23de85081e503f63d8a408c811006123c619c82b92b9923be1e390c2817302e41e386772bb523ae088810a91d30eb445f40b9817200c4472d63d055a0aa44aa48d59222046c4b6489189ca1d020cdc0a30335223e1e983cf130922361d3857502c922169a1898a90ef064c0c683bf05dd19a640386cb0f6a19a20a6c6cb02990e6e1af839a8c1b0bc430682ee90e74e6c9ff486f884a00923ebc59f0fad21ae2cf946490b720148c388a5030d20be19c881b87523b1439c48158ade1f761d4834f2156212a3ebc7691ae11dee8e4962c8eb318fca15471f8b2648d238cd4d307e11be6297947e894314a43768720830f3654a87944c81ff02e40c384a106be231c45e8031119203fc36586f911ba37644028807230e462c739853d246a22d237cc4a10db603fa250c0b9006203fc0c385d10bba1be425086df06ca1c441e4858b07d20c6418b816f11c2060c45a84e909ba56bc46a859b0a3912860b58013003a02f42e885dd09421b7a37cc03102f903fe07f80b911690d1e2cd8d2e81ff1c7c0c3803101fe0d1c1b241818b2614bc089c56f0b5903fe07f83c10e3103fe0c380310302044c1af80ff0bdb1dbc06140ff8e3e061c19b8ad7231252b440288071012461c3da87ad0bda03fc47889ab0cd32f440a6c0fb218d03fe38f83d1030e0cdc08d814d12be23f46e380ff13c505362bc818f031a431cac080fb029a2f44a4f853111ed17b64d8890313e648d4863853d2765156e2948fba82271c7c2ad801f0026044c0188181030e0cdc86385ed0df2462447e45ed8cd217b47dd895e8df3431c1e8877b02021d6428f85290df213dc2098dc713c51dee8c489928eb33eec3bd87b50eb11dee86385791b962f444f189f30ede55f238fc0b90062232238cc193031a3fca2adc3a3074a253a05cc0310ab602e4345c10f02f9175e3b28dda8aa7028c0b040b98ab6064c0c680b907861b6c17b44a18efe1dbc0c140b9894202e41558964817312842a980b90556254a05cc4a107523a7c4048787100e462c40291870d16061c2ad8337031e004c00c8193031a02e41e082f70d964f8439087250a7a15bc376862f246a042c11380810bae24a205cc4a1079a061c19b8031030a0aac009801d017223ac15984c50caa37ec4ae470187824632345c55b0d1614bc085468b8af2147c40a85d100261a2c38084c709e6108c383c0250fa51c0629486f98a622752345c4a10bae0aac2f6c52912bd175e2bc818f031a527ca4244a18ab6154c01889a112aa004c0c88019003a05f448e8d27139e1cb4b0383eb0941156e2a9818700620d922a9c347006225542a983e70941154e0188955059a128614f896e868f588c1f382cc85cf0fac166c18f032221ea0c3d1e10df2560a0bcc58b2035048e1f888910e45020ea7287928063020c1f183e50246177404183e507c2175c38082cd00620f8c1e5818f0032007c17383630256061c2cc834712761ba408d907304ee09e40bc4347831e0634374811b20de079483942e7831a020c1c0803103260bbc17885dd07ca0f842eb8701059a0f8c0c782e7068e12847078938868f063c0c6893b0dd20d1c87281e5216d128614d86db01f61b2c42d894885cf063404183810062064c17782f10d960b341e585ed0c5e0b9c087863f094224c447289210dd20d24298943889431664374871f0ea10b9e018818d01060e040c986db05e10b36018808307c20e040c9818d12a60b3449f836305e20bbc36d80fb0d9626c4087877a859b0f841f1829b12d900c6041803107c62444486829f116900c6018808307ca0f8c091c967130a0a7c47040318062020c1f1812301060f841e582cd12a60a7c46342cd859a0a7cadc894e859b1ca40ab88c3117a1ba4af34123929a0f841f1896d12d21ca40ab811b02461f04a91412387c20f8c4b6833b05720eac1e587ef1c760dfa05ac27d04f2404a018c03101061b2c1c087712ad100c604183e307c20f943458123006219541f283e1076612842ad86cf133a166490f88a923161cec6c0856f11de05ec3f4403187ca0f841f1803107220e3c1738707059a048c2a987e90ab602d4367899c8ab71b3c4c445538eea38046fd93130b3a134c98044a18d9e245205ac56f01690fde69389b0816b14aca3f40318b0215e43f480311402266c49889b1130216441d58157016900c62ee85d70e0200c2173c6cb059a104c77184a10abe13e40b4881a859b17742eb8701024600c6166865f00621b3c4ce86e913110b363678990851b14e499241239402266c49889b113020eac0ab8599016b08c4400408385ce0fdc04180b5059a17442ee872b0dbe004c00e828d0172048c32a8d3511de) (ReplayFast.packedGroup 6 0x4c35149358026481248ac0131cd524260098e5e87ef004c1fb45f1802617c2464c0131d9922ee009941c8e8f004c72546d980261b62369c0132919177e00986d285cf004c8ef41f9802648ca0f5c0130e8d03fe00985de8043004c0104031a5961d12009c031002502e60f681f91ea5004e05c8013054e0aa446440b9817207ac07f40b985ce02e445d42e7929224240188941075207ac49c829d12760b9c4a5891505a224d2018c03103d7090400941e9a15207ac87b81e91f3d07ae10181eb1ed515761c7855d0ebd00be046802e927b51c4941915508863e4a49ac3e7127d24c69b093ef215a07dc86c492d8a663802494c5790a721702492c6992759248645291870b3205d4a078db6923b131c299851c9233166caa248838352393a050c88308420282488c1cb01aa0a4a47ec58502fd23ce35c86490d750c8637393ff0a524f4a174c32506420e7a172c2e905c923961619454916b01b445a48e18b9a108a46ec7d3113523662ac855724724f148a448d589924802330c5830cc11d061e494828cc317e42fb87408bdf1da42e0425b84b60954191431186360c4407c419f88fe17bc0cf8f010cc105961d38805100e461c3da917f02760592468d047026e3dd2463c5a7268d1fa61d187e88ec30f9c3b0420d800208320e0c5890381082e2c1820a91870e8cad048c18676361245ec0011c5d22d60009376916315e41a3428d8af20a322a6c7630a99229e1dc9538911f0f849e448858af2560202cc04100b11d262c3874890ef17e493e438d871a445a419c0011a6d20c60008e4890330cf4aa1481187ce578a3f4c33929111d9e1e090668ec353f48c2473d9cbe439a388c3d72b711a261a493168c270d2491f45dd85824e022e8c3e12add11be1eb943e87ef0fa49c443ed882647b21eac5a3097e1d72100c5a70402060a13dc5a304eb0ef41f281e48403033433d820084530b143644201819a02e42b8856d0a7a15ac2d38ac5040228ec5f1852d0b62214c8c388a5097a2ec40c1822907be54945f94229a46a2f3404383c902b21cac0bb8d6502ea03145f6811526fe58c4239847517e651346db86850dc246c421781d32b4a0ff48ef85e6840303342b68571158a0f2405c856b0b4e4d1c5ec842517da56bc5f983e50b4a07963b382012171064e39595c883231d8c3bf418f80e21a9c2378ecc819b15bc593818d17fe0334ad78bf6831b169ca5a8182819b15bc2b88ac702b245dc055c4250e0d01fe26584f2803f08ccad8401da45a16b200cc7650451004e45e807f00260ee4aed86770772576c32a800b019a06440c68263015602dc0c98019130225a44c288c112ee0ebc2b9873b1142200c0bd8d9712f9006600c86130ba2195400580cd031e177400e817b25d61d8436f81e5003e236449687e9019637220f2c27504f636a200fc5d10bba1b7c32a868907aa0a8c0f28943003e26421eac8c311c20ebc15ac52f026107960c782a307ee26744a5801f86c20ad200cc655001603340c78019003e05ec095876103ca0f5446389b5134e26b41ee83f687ab063c1ea868907da249445a893507ee24b2344c18f140223744f489f907ef15b439e43ed8caa046c1ea86890ade164c0ba87c123160fdc1f689908d13063c46c89fd01961a8413c900087ef164c4198175096a1f04461918b07db0ebc39d41e5930223044bb896d11aa25f44888573096a20ca0c9c3b92bb606440c68263015602dc32a800b019a064c0f28191031a0ee413180b7031e0074975876110ee0fcc1fe88111ce209dc6e741e592da261469389108327064c0c6801d06ba35aa066c19103261cb41f2839e802722f40c8818d0026576c1339183078e0f1404e88852686272c06688f2838f0d3c17140cd8aee557c476401380fe22f406681e50796063432a818f0026006433b8679038e26044bb88c1075215cc39d82ad114624ec3c583f1066e206411141c7831e004c00c818d054a0a8446e88d111760ea42b9873b038e228c3c583f1066e020411142cd8e5656aa0f2c6550cee19e40f28977054a23420f2c00b0322064c0f2839f078a4d0a130c0a51a7107963968025111e071c4c088c1075215cc156873b1276228c31f878b214e560a0e3c2a50542237445d83a90ae618fc39d958311460cdc76040cd8caa002c03f88bd031e004c00c818d12de0fdc130871113960b344df88c9054625040f28081086e18fc1f691af0e5a273c066868504f21a240e38e211cba4d94a4f8e50819b063c0668e710d563992066c96f04ee03346e784ad1e1d03364b78019003a1aac06b80cc87db25bc46482a31282004c00c81e5010218fcac1801f0ec20fb41f489a1025624740c1811b01961da480443ed92de0a8c4a08573139e24741f68f0b06be1f049ee898a8e7b12d4723827d84f209f48074711817223221fbc655117a06440c68263078e0f141df89cb11e61cf44c542cd813a02dc69c88f280ff0b3445e8191031a01fc1fb8711139620c43de88a31b0219548c1954f131520c62bb8191031a23b4713809d2342262a388c18f0a2901fe45e818f00fe145634e93ba80ff0b3445e8013032200640c688c911e60f14aed8263016e26fc17389cf0a2a01fc4a081e50442020496486ab2b3a268448e94a1084a27120f2c18f031a089c31f86af137201d42598f9280ff063c009801903c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c49b8a030e4e15cc1d48359132652b44fb8807098e19a48c5890710960bb44cf45d781e21ca43f589230bae277a3f5c4df0b3a1fac499853113aa131c6e8881d101a237a3f5c3d307521fac2cc853106b20fc44058823116e203625988c48fd70ea42b983d30e52137c20284030fd614c41ac83f1100a1ffc75b84b3116d1fae39484050806055c3f588ad114220344c58db68baf16641ac89be89bf147c26f85330bae27dc46c89368f37258446c890e8baf14cc2eb851f0f3623fc46c88e68f3714cc28f896b11b203c4491879b116d25ae07889d711ae1e6e259879a918b100403a844e8baf14cc28f8769118a27542eb94290da21b6431490c4918b11dc299859f0ed2516c2bf81590a3e03c420085730d3251cc3af86e107020fa410e8f070bb225ac31489390e0a12949a486c1203a13e408788c492d7139c211804523192316462896b0196245a4eac9f511b224ca4e7c0cb1305272e3b485d7285212fe2ff8663097e431226fc51f09be14cc4e2c7371255137e2cc87290a3e14cc46c8359137e137c4fa49bf82ae1014201857328ba268226fc8d927da258415584de92b31954365874091b3165c4c09225266d126e294873681e314e424d80f1135624ca20dc41b290921ce2be876f0b811cde1e985ef880a165437390cb27fd126e29c849b01e224dc2cf85ee8b93104c4ac86cb23ea58fc32a85c92471126e24d88d90e330f4c1d4835910e5126e078892b11b20f4c1d4849b0aee15cc1ac83f1100e462c26388d9075203c447389270e6e452224dc8d907a60ea4078849b06b20fc4403918b0e721b2c863884b11ce043c48b449b86b20f4c1d4849b029a1c624dcc95d1076140a46cc8d901e222da2f7c5790bdd26de32a91f4936b1a6424548d981e226dc4dc8933136a03c429c857911b21dd42e048d9876a15dc0aa8727080a100c2c687ff0f6623649b58926936f26dc4dcc0f1123d26de3b9828c936b03c44d8c17b11cd00661e480188f37100420193a90aea1e6a4d5c57d132d266e1ac879289bf137c46b40f181e215f429c89978ede4c9226fc72909bd1e663cc84848a97055c20284030a961f240ba40f1851a03c43b48a030e52109426f89f492b7165c99b85290f8647144c040f18ed203c429e85990b2e27dc4ad89070cd30ed43ba89d107a20d6438c86691341256e0bd89d106b22684403918b27c2212c365899f1233043c86340f18ed2256c07844df8a5221044c940f18ed203c40be84df07a20ea44d5816902ae1c9c4cb895d0ae6045408e83591342201445285390afe0fb448c4997900e26b226fc99b11ea2744393815709be462c4ae8573021e27044c683af0e6e56bc4e347378826221436581690e6e195494344df87be265a078c76913361c9c0ab8405080603c44e883df09be1de44cbc7c11aca10944e344df91ea15fc29c85731382265c96288972ba2271a078c76909be14e44d880f102f926c61e8872702ae101420187ff0ef220143e089a1136a05d2078c5730afe0f443b484df0a7226c43e381751aca04544da89a1100a229448c92c501e227da4dac401028204f482684591e8126c640689ad86b2268226fc99b0e4e14e40ab80fb09be256c4ce87c1231625742b9899707520f444d5c35909c5265e47a89ab1382104c8a480b709ee157c4ab86cb25560ecc9ab495b93360fbc0bd895b2b5e263a26fc99b0a7204ec09b8139132e0ff429c813b026e04e408e811501f6137c4d689d1138e166c86384c7256e1b2c6e886e111121c824d6c7270a72055c2028403075252b440288a50ffe15ac2b9891908024b14209914911fe3e0426580af0166269e030802089bf04e408e811501f61c9c29c8157134e25742b989ab075252b44028539114a137c48cc9ef13ca2464a0c49ab89be27024d3c139023a04544548807134227444e389191b6d26861d494ac93371c9c29c8157080a100c2bb83b50ffe1de43d98805112e1f045e88e270e7248d407d86cb1336267408e8139295a431c4e3499daa4605d41e889d0933703ec4cd9523133e37844db499b827604dc09c83fd132f100487f84591ee9264e0ab84050806165c2948779107626024c8c157080a100c2a587c90f7a05dc06e8166931f109447f495b91ea1db4483484192b62104b1c498b87520f44509498982f623fa4c2c3e900312606202811d0a0525f6039835102a125de1db9262835306a431e822c84ab3b6408783c1295609541774973aa421b6c8ea496f857a504417b835f22b5103611983830586099420691ac92db0f9c0e4829110b60e4c19b82dc92d3161417384f892cf582468c496586b62eea486d187114a24324b1c6770ec650a24afc5731b2d257620184050ef1256e29f853d0dce14024acc581260e428c07d88a1213a48da4aac6d105ce1d1c488495380ce483a4a7c3e706c251824a6c3e11b5e519c0e483930dc25634148494b87a60ea442f856f07e21c5438d93d72c55161e2b68d9680270f941de85870025158e2b18ca89293011caac41e58bfe192c07f40138026079213ac01304e909ee009827a87ab004c1ea418f8026063a2f0c0130bc107d600981f4897f004c25f40198026006225dc01309751df6009877c928b004ca49473d80261cf24a1c0131dd5250600995a4927f004c95640898026022249dc0132bd524e6009924e8d47) (ReplayFast.packedGroup 6 0x26cca3c862b139d063e26f81850b16063c13d893711c610042c985ad089e21620c7c4df031e274446584050806247c0ab859326a20de4a3c80cb12e218aca4889a2831f0d640c78593126e063c2c9858d030a258c3b1945b121e0a7448944df802606140b989f713ea0f2426f89c70a020d640c78593125514062b6819113c9137e0c282758b1609d20b9c0f109be27c40b9892a89bf137c2808173126d140626f81730a0252d448f450189be0d642b78501100e20248c587872b8e195428186992be61b84358862f0e45140eaf990c48a030ea41f883cb2481137e0ac80f113fe1cb426f80f1296a27241d4892f07a2236c0858999069e469c42544df8fa60dca238c4050806055c2c99350889f208c602842513c1061600988ff01e2240420081850ada15bc47d89050e5622cc39b853511f20fb625b8c050b62208442b4185916603c448081850b22004c20085ad10b2208c602898f11f106160c2890682e7164c0b94185a96a03c40c243778ada1004201844f02f10dce078856f0ae6279a0b9c15708061014393856f0ef221540894013802604740b988e6831f101420185ad031e214c1b983710ffd0bf62b7877b109505ce26f801302e60bb60788182831f1014201801d06ee0de49a841738242047408a858f0802100c1dd88b7123616140c78ed902de245c07d82fd124e15b425a81730b5a029c42a82ed121e20a417382350906195413442fd8b0a0eec0c7816f01f63b6448b840105fa16c442c82ed10460b9c60284712472248a17ec4b707da248a0c7c3ef0b1e02740b98927016e02bc059890f0a02063c25b893312460ecca5a846d25560bf449b450187c210142d882a910a6242c41c8361175a1b8419783310586073c01042ed880a214c42b88390f5a2eb44be86e112160d84a3641738802100c2b684b505d9004e26f8013080a163c28191c510ae16b42b78173126610142c78503238a215c2d6856d031d13ee365819b8dce066a0c7c9270cf6247a0b9c4df080a163c28191c510ae16c42d6856f0ada05cc00988430f62063c4998359029e03ac46983c90321063e26f858f080a140c8e288570b5a16c442187b106b2053c0758d5911c505ce2c784050a06471442b817311ea210c3d893e706b2053c07588b282e710142c78503238a215c2d6856d0ade23ec33d8904802710142c7850310861f240ab88d902ea3a1ca9183790bae15ac2b6856f02e6241c47a88fb120a1694009417382ea0f6ca918173031e26744f7867b1405063e062818f04ea260c4f585a523d109d62d28274831f27344d1897113820f243a4818e89bf03c426f89ff01e224bc07888d9296a272226fc0f12b5e24ba227c09d05db20ac24241bf933203c408588da82ab06fc18640f189be0bb40788155089e26ec4e389d10a4e232c48f8597023a260441f884310461f2446281730966031449289c0889f055426f80f1080a52d44fb89e1126e238c2cb811d0a4e140c41f884310461f2446281731d5e12cc062898713de1674a8d419b86aa1c820aac4df05da03c420281551376271c2ca891f07be047429389611ac905560aa89b107be113c0aa819b09be03c408e81750f8647144c0817b12d5113e0aa84df1311066e26f85950b3224aa0aac15505da03c420285ef089e165437384fb137624744e085250aee14044e6883b0f6a0bb43b7877f27da030c46583a112ae066c4c644fb889e17bc078895b0a52207c27d867b126513ee0aa884109f5256e373840513a6249c29283df023a35b240fc59502aa1ca420284030aee13ec3bc8525115258e4491444f8bde137c4f2892b09be0bb44e380f113ae1ca42cc83df11ae14c403a844f0cf627d2227c155080210142018577076a1de44c8881f089d17be0aa85750bde14a427d491d89be0bb407889bb138e149427dc729080a100c2ca86e709f517be39484df01e2275c49585ef11ad137e29984de8faf10c404044df8f320bb43eb89c109be0bb40788531137517be25985990bdd137e17680f11376137c25988ca89bf0bb446582ed01e226ec03a84de8bdf15d42f747d781e21e642bd802513251e663ba88b08bdf1004202840302aa02943cc45d7880a26e224dc765018505368c587b517a2053485142ed81e2175c176853313ae256c49142ed8bae03c417689d30fae27841e983590936275c2cd8d710ede277c1d483f1100a131c6e889228baf247423685ef0b7e147c2ce85d707de05f40ac89bf138a24dc39691d918ca4ebc26b8381231924762eb82ed124d17be2ce85ef0af217022f7c5d705da17bc4934737933e1f4a2f7c0f1004a16f41f789930bae03c449585250e6e17bc49b479b8b3624722ebc3d105da16743cd898b0af217043b4876f13de27ac2eb89e5098e374440289ac8f370fbc2bd80f1004a1e6c4c9c46d1aea4dfa3cdc99307de05f4298960105561e6a4dfc59d1ae211b42bd80f1004a14324cfc15b02ba100474d8431083e00824cbc1df0385264e1f7817d08da15ec07881590a6223643d188d69317147c176853311b227924b5c8ff0a4e23e24b0d2250a0520360ac870689bf100426f47eb804a15a226fcf8b253644aa176c2ed0ed222c426f46698846221226fc2ed09be03c42f7c7690b3e1a648628d670c524faa176c2ed0af2137c4cb45d78a4a17ba176c57909be11dc078859d0b82)) (q (ReplayFast.packedGroup 6 0x243444b880507be071c5079601153a15cc11e8a8d07520a841f895c727c228f419b8d3c847b2aa40dc8a63121a214c2cc817b0e262a920e3c3bf0372298c554890d112e1ecc4768bd11b02428c04e80fb0caa1b2c13493bf072628f417982a10a062a320dccaa906020d2c53981b914a20eac0e3823d151a0a9c51e845115020ce442d81bd0dd21fa2228c1c9069e216a11eca7314a20eac1e487710cf605ec2eb9429153a2a9451e95cf0cc615b40cb823d150204bc08d9070847b0f7c29781ff1aba51e49b181150dc2031434291b103aa25020dcc34b038e29cc1e4858b27da19dc4778fb9154a1d048d680430c0e06e4546958b2b3e201411e8a80869759a452881c7079216642a58a8d054e0e9451e82dd08a22a02180caa9154e0c04528834b14e60ecc0e3859909062a341538a3d069e149c42d81c91501120e539817b154a15bc280434b8b320d2c54682a7147a149c54082dd857a0d7c16e434b8a9a2a942b7848286032a9c554852b14e60ebc0e384df151a0c0411983df07ce567c8f58a3d100a0d2c1f844df8d02137a295c1c7078a05642cc852b151a149c19f8a808a4f0ea4228d21f0f763a7a19fc23307ce466ca228f57060749940ea88ba86030b4454041c78b320f7c2288a8d060229cc0e38a51054e28f41819187114a061c3a881c90dd22a02181c8052b15071e1808a7306062a9c2288a8d141e0f7c1e393ed0cee46b4552809d0ae2071a180c303154e283c2288a8d067e29441808a9d0cea5482180c3df1b8e372c0548301066e1eccaaa8a80867f0c0c55383c308a22a3450783df0a4e28f49f68677235a2a9404e85710eed0c0e5078451151a0e9c2cc83df06062944119833f14e622bc3a986850bca46d48ca83810f2647ac40245e587be1f044038d9507e2031419c829507ce2a02181ca0f08a22a341d383df0e52055c1538707147a461c452818703922a049af83031b02091c3fe433f874e16641ef83bf0a4e46d451e88a90f82201c3a8952307e21b8408a8337067e4e445404451941e11445538737141e29cc1d685d7147a05fc08081a30bca1b2c52894490fea19ec3c48dcb1539175e1f195630bad1cde5078451154e0ef41f1850307fe1dcc9858aa488a31144aa78a728e0f15dc3d9889724fe3602228c4510a9a2a92228c503076e554c52887db153a0f8c228885310aa2f4c8f5468d820e4522280c84b23161402340c56f0c570f8c11985efa3d654f22f2cddf07c608cc34091eb153a1ecc9db45d7a8162a022a5c7710a9516a63b980c28a9b0edc3ba854b8a0654e2241c52f07be51fc0ff8d5d09062a02295c08b0a070d742814527877e08ccacf81a523462a04727809d0caa34e45538681153a0c04546836301150c062ba83df12060c04b3345039a4e2a02091c12312c62a9a091c50314e60ea42cf83d106b252b4403810f1cee462c54e85730e721cec36586550ed224a473f8a95147a14c431993b10245140e1d4834f295a201c8c586cf1096490c2b98655153a02dc6fd450194e6553c507880710aa562c0c08a8d09bf05ec55244bf8f8222a46db952309071b84238c115274911462bb85910b5a147c29585c91529113e3b68f5e880b128c9bf40f186b20072009c01302be03c40bf43d58d3e0f52201c3bd1281100631d86ba87db131cae5437d86ba022a1bbc3a7024a165c271437388da48e21b8c68d0a9906fe386873881b3024c010401381b203c4009853113b614a421289f0832755ec2b44185815e02cc01041738d9e206a06cc52f0027004c0b980d9030a064c2b785910e5211c42b785ad10b2208c20088b7180a109449141938e5224ac2b78470831f19ec0c141858026063c4fa80d902e6061446b819313ca100433d8675138e54841e989952afe202c4118c051d22275a0c9c5910e52064c1bb80fb021e06fc4ca4193896a235a0c7c17301b21644394818506e20dcc105891706aa064c493837d06ee03ec0c7437d896a22da1b9c15929ce0dcc4698401084a0fb44e943738e5215b42384371830a05644998371015627aa1b8c17302ae03642c88729080a100c2b687ff10a616ac25a88de85db056405541bf86aa063e2b68401080a100c2d4885310aa1ffc3f7882906e20df4241895905b103660b98185002603c44f880d906aa06fa06cc2ed01e224bc46d810b1332036438889ae81b303c422788db125e0f7c2cc81570e52101420180d906e61ffc4ae854b103a1f0409b8f0b12fe558c4a3818f080218cc22843738b0a131c0ac84df290a13e438380f106e627ec39584be89bf16141dd816f098e056402284df09ea1814280842508451406962870689bf16140ac80f10a6a13941bc89fb06e6123c3d140d981e2113c2c288db125e056405580d906e627ec3958379097f1b4436b937f08e6121621780fe889f03c4497815901f6113c46d80d982ae1ca42cc895d0f82365420184050ffe1ea40a8882701e2100405580d901c212144f3444f81e216140ac80ab06e627ec395937f08ea10c4173418f884a276a0b9c185002603c40b9818f13f627c425f89fe86f305e42c594c50e81082e087820b02f1063e0c284df031e15b4009817306f2113c4f784bf8ec650a425f8dda889f137c0c2818f002605cc0c983798ada056450185e513d5063e26f8013030a05cc0c78a031266237c238949106f2) (q (ReplayFast.packedGroup 6 0x49cc9dd8667042e188486480ff0e5e0c5233ac67517061dd4a5a8d171a4e553c6698f5f195d19d63ba812326d61ecc3de9187114652d43ed87790eb219d42bb83b92ae23d7c2958f0b0e6d1de69b587bd11461ecc45280a516922e3c8d483dd16b234e432a8f5f0d6e149ca2146758cea337c64683d71a551d666058f0b1895091e34e951b12a61ae20aec18b048e1dd42ce94b51c022c440ae869d2a361ae422d895282bb2adc2cc83df08da16742bd812315c23c2c3e388ad0ea61a148f1850b157e574c03391ef00421154269815d0d3700943ea42478246062c5848ab7296a2c442b987750d362b841f1869d0d721adc2fb8d2715ea3d7c1238897266a47aa34dcab7296a2c442cc83df0ae61dd478587c10f8e462c45687530d0a1adc32a873b075e2bb47af8d2715e9196e077817c8b9314e42e440ef831605ec07740ed9b2a1e9c07640ef831603bc32d859d2a3611b434d81c10be214e426587908d371674a8d869d01aa11b42bf8159004a15a42658777030a107c8f7465b8cb603ba343c0e91f6d196e6389601185a0a7c091447987d20aee3b493ae81df062c077812316e621ac67c8cf10d3a0aec6169427112e461c452952327f236546db8115198a0314370956705522f6a15dcb7310d633e4678857302b20f14119869b112e212c6938ca1067e3312077c18b19e2004c0918c71053e30b45b980cb0ae6055c4e187270eb233e42cc8f0b1a4e09143e087c7198a1b8c372918b115a212ca268ca10d0a1a1c3bd84b319d21dfc39a865b08f221143bc82bb1b763b6407780ad085200823bfc59d0d9614e476c810f0bb6142a3bdc01319420af414f8c2d0ae6270c1518bdb06be069471180090d961cd432d94de8eb316745b986990ed21d7c1f4812f198a046c1a4909120fe12cc1b4875919d11dde9a484cb0be11d262e180bd24ee46f23a0c4130a76176a02acf5700a91cde1518bf88317062c0c14707846647aa35fc3411df51a6e8c391eb27f20f9c662465980260ecc4298855114a462c32c944c8d03004c1d983df0ade16bc723885310aa22948c586599b6e39cc39d86bf0c2a17ac32c92d88cbb0b4466e959f055a2fda303c2ab2bd9153660582a51859091e4258aec838f0d740e3418b848e062ca5a8d208a07212c5e0424782fe0eec0c5854d0a06091c09194b50b26181c5fc80730cba337c08d9235068a1f0c3d6852f029d1976303856f030221548c5884b19760d7415e808b2955181e2b7852f2922060466f885506c2462c4258cbb01160af462585d7a4f639ca123c123171e1dac9e5945b0b1a175c123869b0a95091e41b82468baf0d8c123454d8316175c303865d0ade048c06583db0a991976a5a8c8c8c0f52d45c745d78316140ea5a8d22831705fc091818b0a06347c0858cb71716175c644823307c6007c68985730bdd175e0858cb717163c2c3e0918b109615ccb008d128a07062c0bf81230bae08cc1f1801f0c0e19748f585028cbb16445c1895f10a6229432e921f16cd19761be82468c0f007c1f18233171a34548f588530b0d175e0c5817f0246175c303865d0cea461c28146759e164fe4633465d8ade06044298855230e22948c58f0b2a4636dc42581150dc24e9462d460782fe062c2c8812316920f74b008b830b0e214c45287510dc2149c1dd812307c2091c7af835d057a23ac9d29499241a37bc981821105dd175e0918b8d19163c2c8c388530b0e580468a418b8316048c5c585d70c0e349c66d4607988e558c1548bf48baf311c091829f191115362979478831705fc0c581230a9a175c303860d1a4e004c1d9856f07be26a4297947926c6357409886150dc6196432e92f710fa4d02306cd2719b9181e6938c228baf558c2eb835d2a2d175e30382a917ee2f0406685d68c0f312460b85e58ade175e91781808a9b16445c68b37048e152c297856f06c616b4a3f885516ce462c15e92750d964dea2a5cb3705522c8a295c84b18b5062e0c581228a4f1ba45b34247971a2d64297856f0479062e009872909be055c1ef852712f2322c60581810a5e15bc1d9885310aa07fc9b18d5d0262462c08b86150dc61964123865d109621143fe8d270315149e14f890d1892140e42981808a03140460582a91765140614f82a31741137e59b829f1691120e611829f18cd103645d840c86ff162c7dc42718f821f0c1bf87fb04e11146aef923486970efc0d282bd0c1903c629780f0847b1e1442541238246289a0dcc52f26c5048e1a581b9047a2a94228812302f62a3211ec5a7047a060a1a5c483154a08f45468a51069606e2241c1b90906298c1f5924082272014429889707e2044c38d960e890708f4546829d14a1114611e817c869721ac9bc43018eda476211ed4b50371071e1db82bd1b6612fa0dccaa90372298c2cc8157121a071c539830114a20eac14e829b04622a3451e823d154e0ef43b8957110022a0211ec3ab112e214ca13823c86030c0454681b914c62aa44868805038e29cc1ef957e86030c04ac78aa68603071c53981b914c62aa448688530f6616641804339a4ce511a180d54b141e58040bd8a9d154a15cc38941c78372298c554890d0b32071c528829d151a0c04a718aa68603225c4299427076608f63838a9d141e05ec552856f26f616b439d86cb0a3e26dcb0241c7acd22a9c0dc8a631552) (ReplayFast.packedGroup 6 0x3dfa423c54f1cf521161df8e96908701ac95b48418c7a1ad241fc04324d920de8c388a51b2a4e9ca26482b807e38b2413c4a30a19133e0ad84ce90470f44abf47ff8ffe475a40fcf7303de438240ec35914f5202e09c911a900309a4133804724cd1ffe0ac8589016e11b4ab647d1886202c23d8c35906921ec2378c129024e0082215c699218a10ac37888bb0e7a18f435947bb8d96206a3d8c35519291e8e1a48bc88cff0af419a466d8cfe19b407f479d8dfa1bd48b5477f81c6036c7f64707a0ba424409c91108b1b04fc883454b896e12d46824527a23641fc09f8f7c8a03233c9ca84f086e71f4c1b9802489bf10944b344838466120a26ec03b02f1120e1e29440816302b405843038cee46b2175c3e70e0d08061818314838b22ec441873c83870574ac78088836b169c042817e813302243b8815c810b05742c58089024605ec33d87711f72514c331808501d6026440581b5026614bc3e88f9c813302140ae80890ee219ec0bd83bd024655c404c953906c61ec43bf84b51a2e2e0c657871119a502160ae80890b161dc4a2986630cde3ee433d817b0246070c280854b101606d40b48133038a1eec3e8852f010a01cc7ce40858a5e2fe410083df010a418409b8f9c838b1dc41de8501100254e20dac123011205ec0ae858b1f72202c3b88ddb077a1404a9c81b507c6514c331866f02b21cac0bc84e905d607141b387bb05ca048c2a5852f02463ed406290af2c662fe410095f485cb0c542958747052107161759311287a016c36887470525070e0ae80890b161dc4a2986631bb63ee433d817b02b20ef439581232ae204bc04c953906c6071400d82e50f92024405e87b100721dfc3ff852f0906070c66f8cd307be15b47ce80df28f1070e38183d702364254042856d0385120e381852722d90716044815d0ee20ef404c83e32ae2162ca29866f1bb6056439587a302f102660ae8089077a1dc4ab8812f0b16514c3318ddb1f7219ec0ac872b0246137c24183d70692046c04c801b26aa4b8c3e4900324b6032c38181c520f902660f1858b02b20ef4395817901f613bc3ce84e901e620741f9839f047e025404c84dd0ad21634a7980df01ca3eba40ed07b1f8a41ac83b85311c11202e5fa82a9188d2006a7183668fff1dc429d84030c7e1fa60e682268fa31dc429d842708051f261f9836327991eee46488868f6352d404447a7826e41223d1c0f3073e08e44aa477f9a4232dc5c5871119b50ce6083833905cd181e3a386b68a9b535c989408982fa1dfc0ae81830ede376c9f6812301121b6c2a682ab055a1a746258b37182e181c1d1871112da308a044c76f2852198c1e490c50c5202223bfc12302ba060c3b794290cc60f249f6854d0efe1a745ed86b90c722502346c46d0d8624d2058c0b1004119f6265868c86a301cc1a8814e8cd719f433580fe8f275394a53478d99f21ba4662478187ce50ba3bfc2ad055230b2303cba105562f6a2a6c6070a991dee1a187d08c1b183462547598b8649b20dbc58d036e1cde3b5945a8ceb1724009465d8ade16bc8e494268c1b1ba461141c5991a1ba40e245278a4e2e3a0e1cd170dd2334a0b3c5930f1a12f20aec1230316070c0b3860d191621ac691815d19ee0aac624801f161e0e9c32e8b8c82bb1834645877502b91836152829f054633dc6248bf70eea0ee433c9571171a1aec66e83db019618fc08d8d0902e20d24a124051834a01421c5c69d0d6e0c1e39b86b882cf070c0c5812302ce33dc5c682ab054a0ab46248c8b17ee21ac691959f0c19059e0e18d150316048c5c6838b1a4619d41f1817b161e02942ba877502ce31241d8947505521ecc5fb92272ac633720b3c3e30466511445391eb037a0cdc3d981671c4e0dbc65c83071ebe337233acb8d19160a7c151877518922fdc1dc95710c190e2e4da818a867f1ddc3ea41c3824603bc19f818b038621ac1c5867507520aac1568b3717421a744b6467587520aac61182d1166d0e2e1558c4a867f062c07781c3067e0e2c9a1452b8e5e48421c5c0b702b215ec2ce838b0be61d1c281c72f11a90e2e8eb849f1c0a0354173433f81de062c0e183ef02fa21ac09182ad0d3a0cfc2b98d1717062fb4acf838a867f1a741e28159046614ac33a838b07ce0cfcacf91eb112e140a1c5c3a905a2127c119812f06b22f3ca568911100a0b9c8f58dbb0eee0e2c07c80208ceb127c5fc83592b3a24440978cdf1b76206c01086cf057e32ea295c49f16460d64ace8911025e2d9c6dd881b00421b3c15f8b58838703bc091852b038603bc1f7960102f9004e00988468cb7004c97b45c980261e020e1c0ef0386048c295c2a50556302a0e1c3ef0f9e048c1d481c315c232045a4857306b252b4403918b0a56571c9f0810f0caa1b2c73f82ad1765070e152812282bb091c0e140ef81de057432d42478d3a380422d86b883bf19e4aa641c38b3a091a0aec675031605742e48775296a1d64012857b0246167470081c303be34d432a818926261de626992008eb31dd433c86b70d76186c33c857b1c021d64989841d09ce13948bd41df966e077c625475983861d640ef954f19751d66aa78b588ceb05740c587750cea21ac3ac8d172a9e32bc7af8cd31a4e2e0a3acc18b02ba19d4091936b0f7a228c3ba869d27f61ada39bc655001617dc1dc88a70466)))) (q (q (ReplayFast.packedGroup 6 0x246e31b86b8922f0d548f9441b8b06106a489cc6d29222d3a487d0ef04ee4092485c3a50752310a482c13925d91a3e1e2868e8a97152cb31437787ae0dda339c3c312e5096e000825a82cb15c40b245518abe1542305c6730c152106339884092030564ae043d587aa50d242cc3ad10b10e2e3ba838a91eb0efca0a40ef8e6603ba12ac39304a923be1f0897686070f1c18141c38076070a465c459253522d611987c48faf1f3445a439b87ce0e6a271c3d109c515462a8957a89430d2425047d3879e0f4c1e88b4e8bcb15bc2f246f58076293a2f2c3a901e10ad61d9865f0569177e1e185df0e8914562b8856d15bd0de6173837889bb29145308a690b221972254c52f081b16446c6433985563072021c1bb008e010c0bc430780721372134c03f044d0336119840c80774cac465803a816b002c47a959280774cac05a803b1ebe563c06694cd1f9e0c1c483856f0a5e240c28a890111fd02d629780cd2656563c01d94cd0bca12a49ba83b90b5a214c42a88a5231622dc174833907be51e448280c52ae2118c05a41118ce6190201dc269265604442128087034a0d8c01d87d684d30334995958f0952109413444a989525804a6c4269819a4cac297958f0ed6179448593750b4e16b44298855231609a4174433994ce515c52c426987be0ff4134846312410ba650e9457145509a60bf83fd07c20ee413494a505d109a66dd8585004a21943e983fd07c20ee413481a911de1bd40b78129067117965168aaf0bca29e2485d32b0ed6563c0668307120e15bc2978904920f28ac5578d27150924169ba85ad120621546cf918b0dd229aca2b8a84920728b4a488a86920351e49b180c5016914561ec851491ff51fc50f48d5834a219c01d822500be58d405688d4916f4d8ca2683dd143521a64249162807700eca6793e48a2b0f7452d43079436296c6938a6884031cc4a8241dfa01613e20d3d1fd1b7e0992066c0cd034e077c99581a711f20ee406683e3114e21a411988b7060e0d9c100932b0a2a069a183c3e30466394c3628747060d22de2958f5706cd21a699583b9019a069c45383e30b4e05fc28a8d7d0466083c0e591ff1c9e02c4a0288ba8d1f475c05b88b6834f069c212868e843f17e443441a7884a4cac06685a702fe087ca25837f11fe52940d385a12b2a129428548ff819a0fcc35e868691b71ae435b85f7084a21a621786408c1f457c8488fed22aa43c400488690c1e09e471b421f895a087a3bfd05d212204dc7c946c5a4ca0ee476e83fe843f033410f877f0d8a1a1a3bfc0cd07e50f561f283d48d8b150401c8425010109661f0852a843f087c06688ff07e5087e066932b04b21aa41f98221043e51421f9c6c52b2d09663bf80cd04b2097c35d42598efe4cac1dc80cd2ae21a5447c94f10d7622ec12c83f28d8b03ac0718f3487e71cbc0b6816907e60e7c36294c48eff0334343c77f0d0e236a3cec79d066923fe2128086881b074c20694bd073d12ee6b481d3097520fe11983b9107d23ee0a38f3e91f3002c12188f58caa3622066d32b019a232e2d3886502fe1094012869d24e61294ae0440d858a075420647d98e56160c9bf471d898e37fa333d01501b63f5a289c5a327b507b65c4949119b10336212932b0ee2033428995f3034f12dc25a80c50b4e199c4b3854b16f214bc98f40cd8b4e4cac0d380872be623ac1fe81ed019918662e791b88a27069c0438512819b033458b85af10aa462c30c9457176e059c59346199752059c58c45138b4e23ac99587710ed6069c170809d0a2612d425b86190e3a1ab430f955b26da118c3208967194a17e436787d88e3b0ff434dc46324b918662d08025147603345d78be917d61ffc9b683dd11f61644342934c83db118c0f6451385c2069c28986ad0c3e402c72b934925ea190414586188a274cac1fe887d0b4e1a6c38e901f02fe144c465487da972405234dcf8d01be4082174c1a910ca009417486f4834f10940d385a702fe161443284c70d351bd643e86f50dfa1cf243ec32f085e23d242dd59b0e79199eb00817e85d3018c91d94b705d21abc1154373898e001c94b42698ee2131c1fa83b906e605fc2c28dbb0102073ca58832b10b60cc41c984230f3a568c33384f902d209a21b9c8ff2cf63c0c0bf41a78b4e069c1b9807d10f90dce94b8dbb02fd069e2d381a711f2090c1b941a78b4e069c17088ef886223ba47fc12911dd069e21281a68fa32d34a2b8b3e834f4cac170932d0352069c2118771098e169c47f817f0b0a05a427c88eb2b4651543e848ffa6564cb40d381a90846169c17088eb11fe402c7e788e291ff0164263851309e5069e00681a721c6593411148fba3161ed447693f691f302dc0bf48f5858a1cf2477c17f11cf02c40b488e5824e2392471c6ad04550b3e16784f491bf12d425b852f0a9651fc664483fa38220fc132481faaba09a20f6c81f040a07b246dc77f204d2366b3c8f7d2cda446a3d3c7a720fd0196032805b0455235e11983b927fa4702347c0250d1d23560d292312345234e4698f3501ca3eda469c0df01b63c9a0f6c1ed1ec9232e17085e782d2179a464c51308624a242f341f19eca07c47c648c5886249e245bc2631b42180e134860304c522ce295866c915f15bc2b68c8490fb10943eb485b8c7a569a42cc2b9020256b221fc44b087e) (q (ReplayFast.packedGroup 6 0x1c4e5c3945716ad12a62548b648a6b21548c5885318862cd4a2b955506ba3052244c3a50746291a242c361129903c62c883d301e1106e1b19538881b1a5ca81428987c607e449586970c72089c149829100b7016c951823905ce05e2093c1270b4e060c2d1873702cd049e38985a703060a2442b878710aa462c985803b02ce0eec09384b50a5e57dc34e87710d72376ca9c862f0d961212093d30b0776059c14488570f0e1eb442a918b1052214c4528159007615b4093858b0ee2514c6ed95390caa1b2c19b8535083610342448b3c881b1dc42c594530caa056401d856d091214bc206441b8ada4c2c42a88570f0e0a240b38853114a462c3d681270ee2162ca298ddb0d960eeca9c83370a6a19bc32a872b07c620a40ac85d11ebe0b9411c8489007614bc5968b150e4a25f431980fb166605e420d80bc8a6b00ec2978a19145a23fc39285d11ebe285ca198a1d0c66065c29a8a22824f00ec2b689212bee14bc2c8812728fe248a093c59107c612c41ae82bd2a2e25340e4839b0356049c09486e100424abc11c9574896316442b684b110a20aa45ae8b2706aa0d840e4894d022a053cb35806f29c22dfa258cb3b10962cb2144c5a70512060a195c3e724c50a2642991870b2648d442b87872616059c1dd8289096a241a144d30b10a6461c2c9923510aa20a40ac803b0ada059c49a82890b161dc4a2986550656234c6138489814e12c424448d38ee2162ca2986630cde0eeca9c872b07c6164c429918702b20b941c986b38ee20f8c201892b0d2e1bf419a8293022a3702195c7710b16514c3318932851324d442991870b2648d442a918b261600ec2b6832b0512251c2e88f5f0fb2255462842898076059c42983e323d608ec11c88a5230e061c1448d95018a0eeca9c88c90d660d8c99046b38b0a0eeca9c8367287a085410b82e711a61acca8a94c49193558c0ea81d3124d0cae49a930b0776059c42991870b2648d401d85a71192251c1fe832b057a1a74475941f12ae06ac6d781270ec1255e988950c92ab0aa45ff494799ca1974613432b90aa462c1f1859310a6461c2b687d918a20aa45ff81c90d3a0a44a378393018a544c19548c982ce2324429493787fa5552464c3e323d608e41dd83fd0b0a0fb4212843105ce23240b74935a6160eec0b38853230e164c91a88570f0e241e01d89070b161dc4a2987452a721b2c19b89350a5e2a1c52b87250ba23d7c521943314f218cc0cb8a9b0a6b14d486a49358ee2162ca29866302ce24ce1dd953910a6461c452892f830e24ae3b894e3080607540e68366920f059c1f188552316214c45291870076241c49295632aaa061ca2691eb03aa074c342823904760ff4493c3bb098e161417388e502de00840228969290a4a84a8a86b28e271c4c9ba84b529d5246e34b891a92472cbc32e8b6a8f8b072490a87c4916f000406648af874a3142232c2e702dd05961d388af02ca52b43d9814108c922be8c083a702ca051ca5647d9a84e212c60e47138ada1c4a32cc5a30e6d180e11991ff2b26180c00082e48ad745a442545158d9e44fa258c46b0fb105561a2815482cf12c40b3851506f222ba13dc58b04f5059e0b384b1265615aca5a8c868ad716440b3803b0962302453089750a5e472c2d68adf168e19641bc8c848963059c25888b72656059c01d84b10ad60a7c2b78379188515ae2b58b0b077a1dc48e88663085e100a45bc57129b20de450644b18a5e4cac0b3930b116e52d4258952906f22e1a45bd32b02ce52d498584b106f22a82258c4b1154614bca948b88896312c426e852f0b2216b44298855230e462c2558893a6f6152e365947f28ae2d9499d8b5689bb164429785ad2c9e21548c5937b28ae1b2c99d8a708963164401d86f50a5e16b4429918709562cd2242c3370e490ad63b8876b1a39059e0b3932b056a11c6a5a84250a950ad62388167096a12c424282b5084a2a62238c167096a12c401d8425149910863b5903a82cf059c01d848526561084a5a852f1126247a210c52f090a00ec0b3874b08e21644995856d0b5e214c42a918b09ba51f4452917910a231ac5728b4d289a1a1421083ec89bb22948bc8c0f1806515c1f08c0106ba0af480c8b2a88e3137453341678a5e4c2c45b932b296a00ec242856d0b6221548c5847102ce0a7c59d9457165a131c2c28ed9021e109422b44718b6221548c58853007612142b6932b26ea24946cf86e10dd2241c238885107da28aa238ca551432515cb178471148d22de28f85b110aa462c99594b5007612142b688b702ce24841ee8e470d0a147c2b6848500764caca5a85b110aa462c45b816712424c2c210829f081b10345974421a6560f841dd81590076161429a8201004a240423a823f11de14ac1cf82c308ea05642c28201098e10bc21880ff004210844b481e52a761ad245bd30b0a3e16c442a918b10a6229499594b5007612142b689251b3e22dc37489070d0a248a483c907284e2922492caaf284e295a491c3e10776056401d84c70b0a14d41008025120211d411f852b073e0b0c218842f00420b9c07f842102de232427c83fd299124865ca94271679247e6499427182124765ca884b16bd243ea488ce484fb09f44874485a6561dc41de85830e8a1b448e8866f0cc612121bcc72b120211d42c18159040210bc21881f906f1) (ReplayFast.packedGroup 6 0x2e240f69251057a0d741b6927b0e71152e01d80cd05fa345a0a9d30b019a00ec04285232c5a137442a918b16e22e1c373854b02a5161e17e8b86847b14bc11e456d82020d549cf4535927e05ba25dc5e10d26250225ac69d0ec112c61af9410890f01cca684471857a043c76c94ef06be19ca1bec121023a287a066d32b296a0332174c62300a90a2634e959c82671f4cabf41278a461b9c6d640cda6560334144803b26160214099812729c6148c25a856d0b1e16ac42b87ad06fa21548c58853230e248429a94911c56251c062956117fe21445d34289a61600ec042812702660ba41dd856d0ee2376ca1486cb0caa198c337804308e255c409786f5051254e2238c523096a15b42c785ab10ae1eb41be878710aa20a45d38bc71652029c1aa811d0e26121c39087252cd61bac8fc437d855201cc59e835b023a053a174c56d0a46163c25a85ab10aa462c42b87ad096212ec2b685230b1e12d42d5885523161f644299187124214d437c8e2b0392542a099c12700764c2c2b68133010a148c2c7856d0b5a21548c594e3124904ce53c835514ae00ec04285230b1e0eec2d6890305fa215c55787ad0f0e1dc42388ddb2ae204cc94586cb14861c940cb8892824f00ec985808505d215b42c3812706fa148c2b6812f0cba0d8c04586f48cbb2ca4a488bd486fb0eec1ae837d057a19740d292d28cbb2ee40df8b28824f161c2c785230b5a215c3d68073024e0d6c0a7811d16da0df41518b4e824f0484093458786fe161c32e8ce505fa326a32ec58f0a4616b442a918b292224722c3c5230b1e16b442a918b10ae1eb425884bb10a6461c48e8eaf1c56031445a8c9305fa318225dcbc705fa2ffa258c07306b6053c08e891c85d315b401d930b010a148c48182e9155e1cac25842e98ada0bf41748a788963163c29185ad10a6461c51681bf1c5629a406284ba88e305e407d871314590bd63448ce485d3148c5168903037e0df453440cda61600ec04282e90b0e214c42b8787019a15b426e852306fe1dc46ed86cb010a22941dd82f52a720cdcac442f588e21acc154957105e90ba601d856d010a148c26e80cd0b2216b404287711bb61b2c42988a51b4e215c3c383bb143e55c450b86e706b61c8212cc47f1e4106ae3779416819b15b401d808509ba164429185ad10a622946d382e9096a033449188570f5a21548c5825909620d7415e9517035607241cd86e10e9a1a1414992771db109662b684dd0b22148c2d68853114a12d4238865d053e2d32066c03b010a15b42c885230b5a214c4528da709ba1f441f18233019a2dac09782fd109e2d443428ed91b760afc6a040cd84660f8c42988a50776056412c884f0d0a4eec0ea88bb2382499413280ad01991f462b68591010a148c2d688552316214c45284dd0d661b9ca4e8b4d0fa24d4c0a942e98ada164401d80850a4616b442a918b09ba57dc01d80850a4615b426e82e891930df450e42e9810a15b42c885ad10a622946d38a1f0ada16442d688552316214c45282e9293a0df450d489384123d8242fd273277620fc0ea866a8ea70db49ff47138a4655e229ac56d0a6a248237cc90f17291bd62918913037e2db4090870306921bb435fd09f07fa41f2359cda7293a2d0229ac1bf123d137e090811d0dce2db226ec3df24a111c6a4e8b2a868b14a43738d9e837f0f6c928411387520f4c2c8885f1296044c40388a5231606fcb15423b87a60f445c44167874a0e8c60a416587a21afa01dc5a70076060a00ec3a70ae2164c1e881650b5a007448281fe824f01cc1a2814e807700ec238823a807714d401d930b0776059c09387711bb650a4a9c85ff0cc61aca093c535261608ec0b38659024e169c26e86f90ade137a26ec1270dea536426e4535a616059c29a87710ba21a7446d45358476049c2d385350ade137ca6c45358b224c2c29785ad0a6a1c4a37cc42511bd0ad637c8b6484774c2c01d82b502ce1964093823b188a2a8c5c4852f0b2616c42d7c853230e48d466c85d109530aa45f9423b856a059c98583bb2a7200ec09384a90476376ca1486630cde16bc359c20b06ce010c14445af856a4c2c0b38127007612a411d85d10b5e1a0651288eb166916be0b38159056a50a433783bb2a720f8c39582e5072646dc33185911126059a11dc56f0b220f8ca75961310a60f7c8f58d27230e22943a982390476335c0c38685119112a62c882b502ce4c2c1dd9539024e16bc4299187114a1a04a1486630d6624bc25446b38d020ad498594290cde1cac2c885af10a6059c1dd953902b20f8c09385d105ca0e4c35988d3144a23ae1548b2091a7056415a94290cde059c1dd953907c61cac17283930cc616442d7889310a51ace33191870b2200ec09381670d662cd2340c5910b5e214c8c3930b00760ad4093816704de1a04389c8552316214c01d8167024e3d7c34e8713114a461c1f191eb030e08e411d88c89127461c35942b58076059c32c81271126311455182b5171214bc2b7859303da16c4a3e8855161a462c46948938b22049c3b8816729d6214c8c388930ade584c91a893719ad224e98581270ee21644a758853230e00ec0b3826f0a6a1a0625492350d0114d642a918b10a6049c01d877102ce14d449b88928d03335c4d286811841234ea2b8e7326a632d2449cb870a5e224a26ec4dd1541))) (q (ReplayFast.packedGroup 6 0x19ec16580cd0d1e28ac0dc835d057a4c3c76c94ab015e1bc46d741b9972a06e45b59179115a043c40191db04e62dfa347c2cb019a0f8c347924117291a3e59d8abb0a5e16448e58a2a837306e45c646078dce2f520fec1fd2569075e9de829303ae0e3224cc5812c6e58fc24c84c90da517966f193928baf1d9c05f45d38ade1e1492545a584661a3a2b8c7a10f250a3e31c87e8835b10341e081ad051e0a54348925f0dba2452200c91b0da6100430341ad872606b41c645598dce1d3220dc6e1287104260848020868b0edc20d430f8472486a093d0351e950336093932b019a00720dccb6b02262e520dac72d0b4a4cf2066c1ab0a460edc27e85a7019a0f6c08e81bf0a7e15bc2b88d6d0dc206e41f082bd06ba06d4a7c94110db61b54351830f2b5e2c4a187ce770ba506e629180cd07b604740df853f1ada1b842b781ab09fa169c097867b03720a660a9830e83730edc1f2876b1c36425c3ad875d0a761a4c2ac92ab24721b4c9aa8f56819b06ac2d382990bae0d7415e81ab0cf60edc27e85a70bca174c066962d037221546d983451579174e2f2835d057a0edc0ac8ed9021e4c3c93a80af269e0004477933926aa08fc2e99323274a223c45e86b48bcb0d7415e81812a31175e0d585a7053206ac33d94b50bae15bcb168853114a1acc59e829f1459175e59d829f1455163e376909e853339dc0bf41b9868a2e520dac0fb07b6163c27e81bf023a14fc14c8d6d066e1b849d58e672419049e09381b4832311b42d0850b085e062e369925883030edc3e841278e264c2a01dc0ab007503362b7857115750076093801d167e033462d95af0f9103360938b3f003a033433d8c5f0302214c8c3852f0ade5244629842118c20f7c0dc93711b2900760938b3f18aa007456d80cd07a2164c2f28c5f0792064463095af18b6049c59f801d15b6056405580cc824f4cac0d585a702fe049cb0081590fa6060442a918b10a6062c1f082bd06ba4064a5a856f0bae30420c5c1590fa614bc2b794910cf6169ca5a818b18d91f4e33d85a7296a324c0c5d5af0315049e2d3812702fe19ec5a687d32c022caa3e9c56f0a5e0edca5a8b4f0b2251fc2d68b4110aa0af41ae918b021e205a3e8c3632795054e08e852f02a51f26a5a8c608f8b0ee4ab847a78baa54fa3d0c7a7028604f481b47939ea23df409c8f428e83157c3a041ad835a587a3a0c5810e8213e23c6c6e70f191c8e3768a868a43148439147638cf606aa0c5c0ab03151d8634a846d0a062424369841d23551d3630686ed184d1d0eb0081aa8e471b9c6ae471385da00ea296c3a9115d130607d91d6820b041447a42738a5a1302138c157023609c40b8827704e650c21bdc37b20310b5e36787211112222c41c918b0f41092615c83ab100e09243f782d684931c9c40288070ffa462c12446fb80ee3d5237cc6f9087f1bec21f84ba8df710e422284471f051be687a8f8a8deb012421146ef80d604b20efd34903bd1bae31180fe83bb03fc0ee95108d031cf448495088c4f0e0c313466f87be461c4528d952a46031408a946f278619ba13ac76304e907de0fb87228cef20643a8465d8a521972339c5992aed156e1ac855a8cdf0f9c3e240438792162ca1680428cbb1b9c9ea949c8bc30adc8e645af8b2e0d0c09286ed28120dbc27145ab87be46cc9ff4587a58622422b6c953095d15563df8f0a8a9715e427a425d876a0972181c53307d90b7e11983e307721cac1bf87711f7219dc18187432a72155441f86c52b2254cc40887c8859b5474ac542c9895e11d4214893e80630af417b40118346377c2ff8773077a15f439583e30466229c05a82cd006205ec16f866b0e8e4eec42f81cd05920044ac888d68a271ba43c944fb894624ea25dd12d228a11047c644a9a20a3f8c23e9110880b1cb4202851288e3045437d879a86e336ec173940300410ad608a879a84eb50a43378371079212ea0f6c56d1c4d06ae2d381270305054e0d5853f2921033699580cd03da09d407840cd819a00ec093847102a615bcb09960d118632ca0a9d62d10a6461c0a982b505fa4cdc64f44719a2a33c45c18815195d0ad62c38b5683db049cb0b4153970e4cdc6794127a96a03c2089c5230b220f6437781270a7e3572078c0cd02264c2c078856f1a3a00ec68b85230a7e2e2408e81ab02a633620d5c3d70dda35b20a9c3c91a2e11c465a88c319ea1dc41bf9571188a12a45514113a616044c078803b019a021429181ab02a607b423895af1ab204845b241edab5e3b945ab41aba9c606acad78b5711822d920d5c37f0ee20f24ab895af0d01054ead78b7082270334078856f0a7e044c5c341279b4e04840d541138076033468a8523023a0f7c3738d6c81e300ec06680f11a2e58b44299187022607b467a411382264c2c3b880f1019a0dfc622803b1a2e58b42c78aa30b5e2e22078d30b0226054c093811326160ad40a980cd007603c41d29669187d0ad60a980cd0076049c65783a301e1054e1e480cd0076054c042962d10a6229426e8b71056a1dc41ae949d2a722d1a0a9c0cd00760f242c580850a461374b168b7116ae215c3b8878709f61d12089c0cd0076054c0898d172c5a214c8c381eda66e2e22089c153019a00ec09381131a29054e066815319ea3474066854b196a4c2c01d80cd1a2e58b442a918b0a46) (q (ReplayFast.packedGroup 6 0x346a329c01d1a4918ce00e8aac8b63007464845ad803a313a2d5c01d1a1d169e00e8d008b27007454b4591803a32a22b7c01d18f5154e00e8c3887630ec42a9452f87be16640a688a90f8236dc0ba82b58dc20ad227bc53909ed028600a84750141148e397873101fd13b61f584ec8a430e049b9450d904a09341278fcc89bb23748fe44cf894a1432266c4cd10d2212488e871522e91336365885d1092459438d911e859b00746548b7d199a0b3468744bb803a42fa21fc6f9087e133425d843d226913362249222897b00746178bdd151d12de43e80e301d63cb2242c3c524ce02c413144678d5e207a1cdc3af0d9e15cc4268f0a82e700742ab8c8318d2323c2b9817285fb2c645cc8bc5178e16ac5df4281831e1a7406a89112a0d09ce2ce8568847b15cc3ee42258dce0f7ca1b41c387a64ffa085c01d021506ae19e8280831b1b9c3914113803a52fa078c76f244103be0cd8889111622943f794230ea1022e4528484803b4c2c2d38183003a063407881c301de022c11e818d16be044c5a884fd003a03c400f8b2d044a06ac1548b18847b169c9a3801d031a03c4139823d04e603bc045818d01e205642d381830ec602acad78cb884e703bc045818d194614bc00e818d01e2070c077808b031a00743b18cc10ade524464d85930b5a215c3d6822501e213f408e848703562f1a11ec56f04790896077808b031a03c40ac8a79044a28720dfc46d25f503be46381bf01dd08f626e81c281df00740c680f1019a08f4995876301de02144608b6b265608f400e8763031a03c400f808b03560e6c59d41ab8d3a11b400f83bb07c616241b081c928de244414880d307260b9c6d7816f25261ddcaeb81ab0f1d08f60c680f101de0564112d5af0d1d070e04280cd82b21a7406641bf837e03ba0a9d5af144103be0c6815301e205640e180ab01dd070e17e8153831a08949958763038612dc6888b95084a021411e815319c908f60c680f10ec6070c23684b71a22007434e808b0b12007c0e095d718a21ddc0d5895483871d8c0c681c3031a03c40ac852f0b62214c42b91870f5a1a3c3b1818d003a14bc5ca811d1c56121c062956117fd070e6728b9505720cec0c680f10b121c7c3e091870fde214c13985b11a22148c20981c3010a5214628950101f60eac3c14225831a2a443b18aae83570d840e48223044a119c3c8418f878a056424f869d04660f9c29591bb03aa22dc45d8264819b16849b680d50199062e1aa86f6819b1624236886f099e10bc2b48185099a062a01dc3550cb90076066803b031a2d3c0c78b4d037e0072066d30b02b206ac066868e837f15bc2c8823c819b06fc06683dd0ade14820dfc03b037e06ac3a1932b0cf60a7c59d40cd82b200ec0c680cd16be03c40c78b9505fa1a3a0dfc159031a03c4347803b019a2874319803b037e1d8cafe41bf8b4e0dfc0c1403ba616063c0ac81bf007656bc00e818d05fa324a0dfc15900761d0c045818f0ca612f43e388ad2c7206340df856f053e3142329c18f031a194c17e95af155d00ee01d8084831f063c0d5428385060dea349c6a707d64ee2348c23307724704ac988b28ce724040424653943a29dc2b781be8c670bf451541b3a51606cc0b7405d80ba04b2307c6e70dda331a2f2c6e70dda2bda2efc63f2ab5161e3a5878c84db0f9c13645838b06161a21fc51f087d0a661e882988ba70ef49c645a58b2619ca16fc67b05bd155e00e8c5c819b0b2c066453f878a3c0a0fec1fd0c1d0b961f382e48a0b078c34d44019fd600221cdc50514550d4e319835322d10e361a995fe86db0db41278fd086db22e486742ed8bfe1b7a15fc0ab01110a661ef83db18e907fe1c6865283bb528452441d78b1650a433185de8373134c249413189ca1792045c5a7030604c416580cd0356169c04583fd01160d142d2817e826304c40d5418f8b4e063a0dbc3e703a619fa0d6c1d50cfd04c6995930b0262148c176808482634c2c0d6856f0596033409885930b5a21548c581b7057a0d74a5592751b5e1b2c08a873906da07fa0dbc1ad0ade04c42c985ad10aa462c4299187261616240ac82cb019a169c76c810f0156021409792511c560afc1b680c5030a1cec39c86550d961d04955853b09ea13dc264841d0e8e075a098d30b261e05640d682cb019a0f8c1db8131057a0d7496d8ed9021e49d4a5580af269e53e436586d51b5e07743788dd7036e20f432a85d282630b2c06683e3248204c49858b6d167a28b41a482ed0e06021409781210dda0aa483e8363165104c60d6856f0b2216b442a918b10a6229498588ff0e96043c2d39179165e0ecc73981310d9619541768703010a1d0437392ab16c614ec25b914a835b14bc0dc930b05320d7416580cd057a4c3c1f18ed9295649d4057839b1b5e1b5437081150de206b404280c528ee14fc91442998b120b2c06685a705321dac39b86590aae02140978523023a425c29d84130802043caf8429982b219ec14c868f815602120dcc67b167628ac0dc81810a0b0aa459341b98cf61a3c515930f02b20b2c066852f16760f8c1db8b950b2206e415e835d25b61a445c686e71db2043c93a94ab013a4d3ca7c86d5039236bc0ca874703ba0a4408a941f010208bc74886550d2614fc282883b238a1f84455875304a51a4e2c885ad0a4221541b681da8d23) (ReplayFast.packedGroup 6 0x13cc30280fe84e30d941fe88b084930cdc48788190b5620fc2cc9029246906661e683d319a101c618d8fcf0316146c038418b863604ba0b9c17327e2342a0b9c6e70dda3342081c5810a4603fc36984eb0b65031e16580c70192158c37b93cf01921b7c445884f2a9e1be41a786cf075e1ccc1658e9f105e05cc40385450fde092447884c110bd0326a5a80c784e2031c2d883bb10ba21a4693884f0192004cab840c990ba16c4ad786f70b320f7c0ac86cf0ec603241478897113a461c3c38175027610941c6856e819316c442e88692b5e1bdc0ac828f2b5e1bdc44e87ad031610942b740c790ba056416586df0ac61bdc13d87dc80271fe442e877110ae0ebc165859907be1ca40ab88551a4e0664ad7884f02b21bdc1f085a1051e225c44e9187114a109441b87ad104236540ba944d1b6e15bc38980c9018e045c30a86e300ea14c4259818b08a615cc1a981030c621d8c2e483610026191c1bd428f909609ee2b980ab0e2509c6aa786f8835f09c40bf41ab84661a4a0ccc5570df21dc4aa7885682ab1ba41ec8729067a0ae445287f703561ff43a7830910ba08bca2c411f8942178434440f38ede357a011c0230305016e25d84bc8047016c01187710d65008e02d80230d65010e154874c8047538cac7805b0f1a204402d880302aa19ec01180a71029008e0d7805b02aa19ec40b8ddb0086008c00d93c101e60a7c42e40f3902e056433d83bd0e560f8c1cf8239017a0c1c40b94290cc60ef41548753051e2502011c8171bb61b2ca14865502b20eac19d82b9077a1cac0bc80fb01e60b643f687f30fea1fdc3f187af05521d4c14f885d07c652d41cf869b045e1ca41ec818b0dd2094c3fe881906160c240cc863f023e008c6c141af82be05fa0aac67b077a21f442882710fa21cdc15c833b02020eb42ba956b2c31016e49381831076538c02d827b0b321d2c0d7958f02aa213c14f879082ab05541a482de835f21f40d787d085bf166491a87c7115a1f0c3d6811b07be1c44374949b0ea905562cc92350f861fec08d87110dd205542ab405ba9c60b7c0bf80432852198c2e983e30cf60ef41b389410d2e10340e686390522016c11347558eaa007434294f484f705fca5a88390c66042c13d87a0907720eca5a8652924f249c0c1492b9a4e1e82493c76b0ee2194c41dcd27107518361eb81570ffa08bcab2428787260a1a2acc5590c19173e2e795ee924b1e9c99149238fb2509c3e9492186aa0d6c3bb43538d9e0d4c39c491fab6a1e12139c57b08da09ca48ec6230dfa507c7f740a58482029456480a315fd245630f946a8cd3245433448718c2e21c248ac8850092431a052c0a51591244e2bc937e9017425c405906092230f14ac345918b221b3c351490f8b561ba441f49078f6e1fc43678858916b10bc36940a5814a029c3a147958f2a0a7c45a49058e521c9c329487981562142429c87910a621a4150871e90270d7c409415582aa1dda481d09b1f4604dc832458da0f216347b947a386b21e8a018c3bf006123fe17b82bd06d123d607b812c8c0f1bb430348eba206442c23e8fdc91bf0d54af248db8b2e059246bc3590dce234e1e99654917b0d5445e48c78d9e1a9a460c77311611a9e1d489a109c61a9c40342578afa095a3ddc7bb1231161e2c3860f19f107760ee8a18917b1654373852905ad1d0e9a1874315991e662cc83df238605d23a1c8bd0f321d0a45ecab115a605f4a5a95af15b11fe608585568a9b15ec2a68dfa833714a40cd41278ff2049c0a481471e6d1fe67a2907b028a40c23adc15b0be2003404f439987fa1aea1cbcd271469027e04f94bd07320e1c00586551aa10bbe1cb800105dd16960bd85a50e3e1d8c14f875a8b4b05ec2d28793053621a22d2c17b054616923cac7630b4b0aa442f445185460aa42d882df0b5909ee13d83790b4909ee13892350f861eb422881130676046c388949b084a16aa138c87d0fa209c438a87e91c2a1c44042827b0c6506be0d7845084e31fa443e87d104e218cc0d7879484e321f43e886cf0fd20ebc3998e1502ba09c4a7686e108de11443fc86a78a7a5002138c7d106760ebc39382b907ae1a9c13888689173518c23748b7853e16b245ac2a30eb522ce31987d110d21c5401dc6cf007522be08e8752914f17ec30086ba91270e0ca5745638aae1b7c461885c835b0f9c37e81ac803b00742b141af803a06ba448c01d245521e600e8878911f0074a65488b803a3fe243ec01d150521a600e8a6490bf0074606485d803a2d2a42bc01d191d215600e897a8973007425c4853803a2a3a428c01d153d213e00e8c68909b007464c4849803a335241fc01d199920ee00e8ce0907300746714829803a341a412c01d1715207e00e8d20903300745be4817803a2ae240ac01d1709204600e8b68900700745ad47e9803a28a23f0c01d19d51f6600e8c188fa7007465847d1803a29d23e4c01d19791e8600e8cbe8f2700745294791803a30923c7c01d18991e3600e8b388f0b00746204777803a2f0a3b1c01d17691d6e00e8ba28ea70074592474d803a2fea3a1c01d15a91d0600e8b028e6f00745084731803a2ff2391c01d17dd1c7e00e8a3e8e3700745f34715803a2aaa389c01d19051be600e8ae28def007464446df803a31ca359c01d17211a8e00e8d0c8d3700745c9468f803a))))) (q (q (q (ReplayFast.packedGroup 6 0x20140d082a12b1630a49f695b519d90a8617187b305d629345378a89054228e440980fb021e223409242eb8196091437086e70112166c2998843054a3274614817d11ce3b620d0c2cd022e0b8c40282eb18de297c0d08c0710460ab40928c5728362eba175c2cd022e0b8c3d9802505d60c041818c9d185235d48cd4303804a0ab49d4826b024a0b740ac919b17390c0617d8a4d14de0a9c54442eb859a0b8c40282eb2b162a22175c2cd022e0b8c402958b18520b342bc82e30f6623a40928159004a56bc04484c70b3615a429982cb0466567c6dd83c50a0252ec2a842e38b320f7c8c388a52a461d44b1c82d7822a1b843cd8088859b045c3a58553003a164c16582d70fc2208c16682a5100a0bac2b742d78b2600742cc958f0d4615cc4258897230e22946ca84ab289a0314194856e822f045c45487c105ae0b6216fc2df0b250b662cc8593095615bca0681870316072416f42d7822e1f04a918115115216641ef96390ea2513437086e90d0a1e6c0c58089024612ac63c82a9129e2f9208bc1170f6a372c092918b284e0b643e388ad2c720b5a16cc6a3153205ec1558cec822f0b648c594271b2a03143da8dcb024a161423b85990e960b8c54c84ab18fa05ec34e8ced26920c046558ed9021e115c29981168603208c772880506063422171c6a3003a197cad942d98f6a372c16c812485bf0aa438d42d9a7320b5e1bc8084856b032c1ed8eaf02e2057408d903b03150ace70091d90af6167c012869929aa47b42ae8778854f062c012919b02b24d14092426b98ae2ef41448c12833305349ff8088823356bc61b411787de01441ef94e90111020e0bd812480a3045c092805119de0d6408c8d110106553c5f58cad153615dc1558c3d034a0efc15380fb1026062c0cc881b05660b8c3658655013a09aa153c709054a19547278c7e823316ac08b812500a233bc3b782a7074e046444681611a0a254454d80a31879046615a8cad054e16ac2be83a706b21edc3da87f1100e2a6c1f883752b9a1b2c3a283c702310ad6061876f0b550a9e2d581010bda32b2028c117024a342c29485ab00a232b408083ad06aa2e0408e95e5122e14441ba87ab1a221fbc3c181a280a32e0454d8117024a342c294811d00a22fac043835b00e6121c3d491871d063a1c1e5818b057a0d74a278f4480a304742cb82a7068a31fc75787c10f6a01440618d1080a30d1463f83db06c639bc6d18c3d01f60142153c7750b55045e2d5811702f633ba08bcd0b022e34447868b80822f16ac54d82ab27da30f2041c0831a1634441ab8117170104661558c3c822f0ea48c4408387de0a9c044402d87520f4c1f88805114a51342cc91871d56138c403918b0f6a2f446c090a311da17ac366802d0106046408b808d0dca191433a42a78dce16541ab82ad11a60ea454c428f83aa4d5418a40fd9512293414e8a5e814b029407e41a1a7521ed440383a703423a7c0c5427b980e4fb463e41a1a7521ef445187b3114a0f442ba82a50ade0aac23c8c0718fe4fb42cc941918fa131438793e0824b2ad40d08b07024a2c143a0827b15f21dcc1de8a0b27da1d0c14f82a915ba2b0cab8834503161c44575427b83422c1c1ac8d27031616640928b050e824fb43a183a5054e0a74a568ac315ba19bc402421b8afa1dbc1a341a1956a0494582874103d62be41ac876507a2068457583a32afe230c4028b010fee40ec0c583650572046c2378e930dc209fc2768adc83430494582849b0e81049655a81a115f21d0410d8b0104f6062ca508b07093a122c311876d0b3e0494012812f1c3615e4505828f2012176478384a7128509ee10d8b0103422be43a0827b160e127437082b515d60aee2cb811d0a520d5416b42b583422be42278740851f1d04065830115b909ee10d95af1601086e3a08533043509c626182ba8493349c0c5421b8e82166c0d08af90eea35c457f821b160e2ad41248743284e225c992854f1ba109263a0877514162ad41248add01964f8c3428e3f118a5294acc424987161d0210dc1a115f20f9415d87408343068410d8adc83430684583886b0e8106860d08ab484370a9450541a194160a9456e82ad15860684155818b2b3e2b3a0dfc59511ad0686399919905a1062e0c58cc314fa20fc0d08ccf03d61dcc66881bf15e62d8c10d8c1f0cf6332405f8dcb0f66461c7858d9518c6031434e947b0d720c74149421b907e06849f68cce837f062c661817b107d06860c58cc3107e06840bd8af283430ed40c58cc314fa20fc0d08cc9117e1ecc3de918711461dd40df8c6307c623e48d4942704c2325c60f865504661b120dfc18b198629f45b18f0b296a33420d0c21b18c6062c661883f037e33443b68b6314fa06843e08eaf1162332a10dc18b198606fc6688301107d06fe5b18997107d062e0df8ccf031633445b183a907de20fc2cc88992532234c27182b51995062e0c58a7c837f20fc0df93ed183d06fe1558a7c831720fc152886b18c501c60c58425063601a43ab818b20da01c421f851704924a548f287cd043606fc211860511fa13d20dfc1bf0b1205fa10dc21b1d7e3b5c2238d4e84931d5c83680710316145c21f831b00d24a548f287cd037a009413941bdacfe108a038c115037a0c6c0c5807100d218b412485170a364a548f287cd04e215e41009603218e) (q (ReplayFast.packedGroup 6 0x3ec5e880c3005a03f42998a9902c6380468140fd803a049400f805301f62f44061818b014634449fc87c7115a0f5c0b98d0880a7028c0c583d700a603f402881710186057474387c7115a05ce9ff805082e3062c01687732942057207ec0530146062c1eb802d0af2007c00e8125218e14cc26386db023215dc476825d013a1f0408d8171005a14cc2bc818b01460dcca3d80fc8233349c68840fd9a4e2a6a029c02d0eda014c86386dd07a9014e24e876d0af20edc96086d505821b1c17b82f309f2014c1b191fd014b56146f140a3805a007c00e8125014a2dfc07e8b8111da02741da8a23117e028c5bc8b33093a122c31181190cda37ea08cc49d0af21b1cac981b481fb1d2c00f801d024a02945bf954b16aa00b43ba88b1023102960168773014a030c5aa40a5805a1dcc00f801d024a0eb471381010aea05845bc895101fa2cca00fc0a5003e05cc5aa401f803e00b40f580a50f6622948c38173195a548c6db9399022a1b843cd8ca682e700b42d4801f805a1dd400f416596fe476463e82b51531007ea5a81930f7a228c00e812502e6428c365802d0af202943db87ad003e2d540cc8533218e0dcc07d8a2303420d141b18165168a0a7c59941a1963e0d6ca6d80730e1a1c5c7be8fad1f460d7430c92b2833302940b9801f16aa04667af8118803f02943d991870f6a00b400e8125273214bc00f8ca682e705cc6884193805a22c40284173814a1ed4655801f16fd05960d2961c81fb028c51140a5803a0494aa880fd005a1dd400e8125075a1edc3f887ad0af205940d183bd0d9655c41aa810105b64c9433d802d27da068c00e851f09d2054405280bf1f7e07ec32b41658f66461c0b294b51a2105965bf802d0af21dd49cc816481fb03f40c5802d0eea1edc3f887ad003a04942bc810110b2184c36581a302cb0d1c68440fd803a0494483818a805b00740bf401f9a4e059200ec02d02f603f42c9801d0ade0a7cb008552803b00b400e8819003e062c6938e150b561964414401f805a007c40c83bb2ac655c43b585aa803f03f42c9871b02e6007c154855282e7164c38d82a30add00b601687e101fa00945b7846d033233bcad7867281fb064c0168173033203f46774199805a09c207ec02d032603f4673419382f605ce01687e102e615bc1f188190b4e00740c985730332154c11995570bde16aa0ccc59302161ccc01687e10b2237ac44b9187114a0b64aab85aa832700b43f083bb0d46008c3b8837f2ae20b7c2a941738b26169c0b9829f0aa505ce01687e11032164c065801d07b60dfc351857302e6062c0c9811d105210842aa85aa83271efc0b84173803a00b43f0811b1c2a4f7c0b888290b561f0c2d184c30ed61fec45c4165897e062a07ec08316dd00b601693470ed20acc07e402d82e600b463f82a5153503f607e819302e60a945a240fd83260fbc9a380fd024a05cc0b280891e1a0aac152827a82cb05cc016819903420d640b993470ed2272c81d82a50316059463e419982e600b40d08173268e272c1528c7718fa08f462b4193944605cc52f802d15364d1c3b483ef17ae0a7452693ed15323c34215808881fb05cc1f783a70332297c1e780fd1532104414e8a6f149a064c5eb40fd82e606649a383ef27da03f20ccc19903164d1c23c8173005a06861528c7e83330a941a183cd02e6131463b4193854206943bd818a82e74d1c435802d02e60aac54d4173805a4d1c0b9886b187905ce9a3886b005a4d1c5c0817303264fb4092802d195a0f442088d1083274d1c01680510b3600940ac857f078a14cc263856908ea154414082e682e74d1c0168051170208cc01283bf268a04940ac832b03160d040c98d1102cb0ea40b2853d0f7500b60cc8173005a0aac5994199833200b415281730556301a0ccc1a102e6467c0cc82d1031605cc34e802d0342467c156896d17390666155802c82e7086c01681a102e632ac5bf8199024a0a9463e8513054d06660b981a116fe086c655802502b2066463e919b04910666152802c82e7086c016826b02e60ab45de41738332049438c817284d7066409281e304d60b34a0d818a859b078c1358199024a376440288a51b4e05ca135c3a9043609ac166818a84d7086c0168241054a09aa166c2d116a906661e9934707de266c4028807114a0662150c35f0695086e9a28125074600b40d0821b16fe1664152816518fa063c0c5421b87a64d14092957f100e462c10d96012b6a2de210dc3a304364d1a016c1a1268e2a641d4802d1446086e1e9957f100a22941a683ef0b32230c6db82d709c500b653781a11532233410d84fd144605cc1ac802d0249086e0d08a9907520fbc10d41a1a68e06841d282a127da2932150c1a1074a0a849a393ed16650a860d0934707460e9469382a503164fb46098c0705ba0ab45ce41a187de068410dc1bf0111068610d934683274fb49a34173859600742bf83c102b200941f780890b36043c29984c7032504660b9812f0e062dec84f4117ab5e329a041c08303420b3408b81190b36131c2998dd10f660a82041c1a1059a045c175808315310bae0d082cd022e0bac1808083823214bc041430198760e2c63e42eb8b3212ac3e388ad0eea15e4b1c834702b90a863b980c302f604942ba8e2727da304a08cd5af02ba4fb408c41a184920b3408b82e3112e) (ReplayFast.packedGroup 6 0x1f340a080f70f9a01b40108e11012e131c28c414180b215e40594127824e07da02cc00100961f3426e8027041e1824316803700da09ec02c814104d612da0a0c05904f60274000804b0f9a137422a8027041e182431680370b1a03ac138405984f6000402587cd09ba1154013820f0c1218b401b87d7028206cc0ca90f3028e052402c8f3e828309ec000804b0f9a137422a8027041e182431680370fae06cc879814702820524118805901c63caa02cc16900b2104c43380be836706cc13dc00100961f3426e8455004e083c304862d006e0b849cb825484bb136c3ea425584aa05ce0b9964084ab095407580e52ba9095612e814704a9097679f80e91e3106ce000804b0f9a137422a8027041e1824316803700da0974047802124da05b4173827a824f06cc093425d80da012c047802100021f3426e8455004e083c304862d006e125412e827b836603dc09342718002012c3e684dd004e083c304862d006e01b425b8f1b011e0084209827081ef03dc3ea4271a4da132c0b687d484d749e4212920684bb023c20992ea84ab5924b2942538b76133a127c4ad0d71092630f8243899e10d20b1d52b02c6528c7d8423d8556596a118cf3f01c63ca2117c3591515089626f8f448437086c5cf82ab17b1086e15482ad185507962df8ddb285216d439584e10da2187c0f241f982ca466c4b241f7824e234409d813f1e7906560ca81492ca107ce84481f3027605147a441f3a0ae40cc09f8f3e83b710fc2348010836b132c4d341b38272050409e8f40835f11fc98641a1927a00420ccc12f0ae1065e26584f8832b3e2c0a08f48832716148c940c98192215a0c5c2a90fb1061e0c68122830319c40c086d282e31c0c0b88587055615620c0c5232b8505de7138101224505d67f080e9221d05ce07580e51fad05c688780eb1ef505961ad87a282c7038406e8f1a82c3199c07180e91f6101de03b8010824b23ac7ea847b1fad045e08580b3830605fc09286330fd202cc08b835d02c609540b082dd10d10586059817f1db202441e08117057a0d74a968255021e0584042815904de02ac9aa88450179058e059811706ba05fc1e0815911de043c17741618fd256bc31981258166045c0bf8159078207cc1ae818104a9046628485470a0d045e0c181170ed6045c08c86992895046608c86e110fa1fa41eb80b3024622440978597069214a483f83630e3e05d43e187ad0ff61e1c0a781f70619046608b83e510fa1d742d18123112204bc2c741178c661fa4693887c81df16543738529286d02ce0c187d102fe05640d787e907c2055c059886907b652d431980ef0e521e4c1d58231022e1c54367811906c20dec4598897010a37ac43c4119816621a4077879305361c7a08bc0ef016606bc0bf83bb0ee255c42d240efa96a02cc0bf87d102b20dfc38a88b3010a03bc425857310f103be3e8817f06fe1c541d78727296a18cc3f480b310d20f6c0ab81af07c2225c8c388a5289a03bc38f836105063652077c0b3296a05fc1bf88b3010a1f4438a83af02b202ac2128851002215cc2988352816706bc0bf80b3031e1e4a059c2410fa202cc3b887150d9e1dac31981af02fe0d543f483bb2b5e558c042871f032e045caaa87ed112e51246f580fb0b0a21448ed81b301dd045e1fe80b3835e05fc1f087e9077652d4a9c86332b5e021408b87930b0a02ca08bc603288a50f447340b38fa2045c38a86cf02fe1fa40d794b50c6656bc04283bb2ae21c7ca9c8241032e06cc41890df0232437432f824f10a23f4c05780b3112a1bc481f91db20e204dc0438f6082330ebc0ac86550bfe490c1728897113e08bc11c9187114a1f8c0c38253287a0274041411782fe1fa4a5a863307be16640d783bb2ae21c7ca9c87d102b21cac2c58fb92852376c3c986550bfe198c1d5819705ca08bc11c81f90d4a031406a817701061f0404e81da81fb165c11240ef8022021c37d40a3878214d2041c2e709fd014e1fa83fb073d01462698846805b0f6433b401d86aa14a4373859501dd0046008801d02f9004607e8011005a07ac0518a9b2b5e007e4608122802300b407e81a303d6377c3b9805301461b4400889510cd610bc0284011803a049400f80fd00220a7c0298c130cf623a461a4011805a03f40f580530146007409281170022040465680831949004600f802d003a04940b183b118ee004461a4051803a049402883df0106329467f810111bd045e07e802d03d61dcc02980a3003e00740928951023201441ef81610202045a0b0c01d024a0ec460988df186d0466460802c81fb028c00f801d024a03f41d6954b1c4e04041aa85430aea0584681809d02320ec461d83b902ca31f41f182332382090c1318195041a0adc16a87ed0c1a062c8f8869082cb007c00e812501fa552c71385751a060d5408080a3005a0f6caf28d090eea24b208cc01f003a049407e954b153103f60298a6f005a1dd4029801d024a007c65588ed26d6329404e802d0af2028c07e8533194e04742f991ef09a656bc65683f7036a04bc70d40fd80a60074092801f19564dac6528e010059014e0298f5f0eea00b2029c0a3003e00b400e81250316014c07d8bd101fa1db43b9811881fb0074092801f00a603ec5e8818b005a030c07e816515321f0c0b187ad1a0624b43098d0881fb0074092801f00a6))) (q (ReplayFast.packedGroup 6 0x295c0bd849d08361d0a16ac3550a5250ec16a419581661b2c36781a314a902a651780a9140d031e0ca8784802716c42ab80130ba2031c011433d881e04747a5433b946209c4b19419d8bd20672195c857018e155a158d289056108fe2fe830e812b08fc04a91bc83f715e429c84e709a61394b144029805207ec03c425184a2059a194d0fd220e00447b9432787024f62192c50f25f10c8e25184d6864309c4367856a863b01d41358fa70b7e3e5a18dc3df0641059e0b38c2a82ab1b6c0aa43158452417c09b9092861f23fc1b543039d7208a476a42cd855a3df4888822925ea448215fc2cd057e09ac12e8f76859b43f47b9828322110afe7b8822922010ab67be910504d64442153d08b04d6420a0d7c26b04b644da092c8eb035e0492148c2a70eb906f622a84e7037a10d2136c3a7074a1d0a12cd14726524232124cf8b04b23e5a123d1670452453210dc21b227245341358f9c8437086c899825b1f11086e03a80111f250756013814e83131b3c32e40ab831202aa0c2c84d1256200a016c6e90d9e0ebc01640978a72104c33e81db00c201f40c280212472025c18741ad82b656a20c4d65d031106ae2ce857b0716546c34e8775264a091c06a875b0a9a1ae4338877d049106568c595b48317161423241758ea60aa43c641718ba205fa078c18b0eed016eafd805b060605c407882a9186601cc52e8175043656bc0448533084a021c138827b1f1505d62ce951b00ce56bc04f82be81e357ec0b880f100b60c0c52e8b9b17c256bc04482e30a5e225c5609427019a086a0b8c0f12bf6016c18182ab055a2e9c1ac80f385d22682078d5fb00b60c0c52e806301e20aac1568ba7174a1dbc1ac95af011203cc043802704e23df43cc836b02fa04540d681d681e3016c52e806301e20aa4618857d0ede06541b5917302fa376ca1486d70da21d1c36c81d519f6187413640f187ce2f7c3b7819506d605f407883c91bb650a436b86d10e8e1b640ea8293052209b41c98287123a1bf494992772319040e012919a80c705c40ba8063020505d642981ab00b5018e0b88303035605c403187690d320b320b8c10300c610940b884292609040e1b4810282e305941b480890e0605c40ba430581d23fd20b8c607055a183a081c183062a05c40319321020623e404785790a724bac4d5828d0b3a109c25684a5060a13dc2a584192b8a132439e43058d860c143a488bb0d690c1631d86af2a76193439e85d6820714e4209842703b60c1424c863b0b3a11b42818102843f05a4093417182ca05ca031c183010e0c540b8802702ca0da40b98f73011e4bac03185bf0a6604d64a9824e80c70da47ba8127041a095c0318f770112087c09a41718306021c18a9321060a0c74181857b02ca0da418d817102e6166c248842f03010c760438679062a15ec18dc4ad2c221ad2184c49706110c561b48165096d0c36790820d1e450c2e8ff838123b90c2635781da826b431c09a854a860f1e843678652860721ac52e40c98192155a02cc25700b10c0670286ad1c010bbe17080b2850b19140d98617050a4cc2175c06126090b7e2cd920283c31874360926926b61c120b3c78502ce311443581e082cf293c3c2857905be1dbc0ca8167037e30fc29980f304e2009c1b98f9c85d30b8c40242df92161e141e983ef06b20fc440282e316690b7603b808705ba0b7c7bf847f1f090b7e23e84811f1d0b7603b808705ba3c7c23d8f1c85bb021c03b8f2485b705ec05942d9a64e076a16bcde325c2102c8e942d582f61d0a168d4b50e610b36a54845d1c7d0b1603a8f7481e714dc07942c18c4a531a15ac81f0d3657a42d842b38d821baa153c2e90ebd0a862bc839c80f310dc03c429b886e18d214ac4370971004622080108507110c008427b89660042138c531002109ae21e801084bb10ec008425b888e004212bc525002108f6225801084531124008420d888a00420fbc34f118d078611e9614837710ec99741b380ae21c20cac5ed022d05ae1c482ee82ab095c08b41418092108c26d87a481ef02240f5815c8137576411340758872004202cc0990112514c0ae402d805a14f42a4873902aa225a01bd085002210f47a7402780ea0042000c0f71f9e00dc02c800100961f3426e862d00da1f5c30480b30b3a009c35a84af0abe192c07f82c508ea008404d81e1064e251410681ba81370b14304804b0452580c27781bb24c20c9410640278c12050404d805901661674025857900021f3426e8455006e009c10787d709461a3449c84cc8283026c02580010f9a13743248e9081370164059859d0c12012c2bc80010f9a137422a80f71f9e00dc013820f0c5a01b43eb81410ca2193ca4384eb0996008404d84cd0002096c191816b017d050607f84c910c503de01b80590002012c3e68609028203dc05941418002182402587cd09ba016401b8141032a11543eb80b30b3a06cc12f8748836700dc942805901661674304804b0af200043e680370282009c107862d00da008426585690c9603fc0d983812c8617740dd817d020e14fa0d9d1dd052a374c1c285dc832b1f340368497061e02cc010859d092613440fa8e048283016405980010c12012c3eb87cd006e1ad407bc5790b3a13ea01bc00100961f340a0825d0002012c3e684dd08aa009c10786090c5a00dc09380010096) (q (ReplayFast.packedGroup 6 0x359419887c10dc2462c12295b30ca5023e02f8183005a03941b0817f0ba2063cb00801d01d62afc92b81a90846023c347835504f63dca047c02d030605fc0c795d3157e495c07685a1004a005c08580c90196007443283b9048a1b840478585099d023eae9808f03b609543578843100103b60c1817f003a0214708853b067903ae0c1802d02fe005c085818f0192032c07593e30d0a09e404e889b0a76103c80840eb80be060c016817f002e042c0c780c9019603941b096010d1e0d5413d9014813b00b40bf900b1cae11d421888e70105017e0c1802d02fe005c085818f0192032c07283612c0200741dc87a10f921f4c9f18245121a3b9c3428897010a2104212827b01da02740758f2f04fa402c02f82b081d709ec2b98abf24ae108c0b9963b0e1e21d2072c02d030605fc00b810b031e03241518183005a05fc00b810b031e0324b0087530e9a1ddc391839b0e61023e0b488c521e608c40a384b6805b060ca5a80230306042c0bf81852c02023c01681830046042c0c2817f2c02023c15c8069010a0ebc00e822d0236037c3d4814b029e03ec28f85851b76131c27a84f3084a501a06fc11b0e661c9c085818304fe0cac1f1860c811f060c011810b030a204442488390ae6212c44b91871e1618ac4274069821608b40c184fd112204bc08987030d7d00b6016869a808f008c0c18d27005900760bd801d008e01a40a6404782aa011c03783bb0b0a07740b7406982aa011c949812f003a009c04788811c2219f40c780bc808f03ac00e817b02aa01cc00b815d00de045409e8891115e04fc1b0821f2cad00760bd815500e6005c0ae83bb01be03940238137115e047408583610d661e3440183b30d9e00749e5869a808f03941f080df02f60554039801702ba01bc1dd815901d6011c08b87770e9a22f439885850e5a4f2c3b581dd25fa0c4c0b79219110e4cfa023c15501d6039406f817b00de0d8408b812902863fbc034804682870eec781412981ca05ec08b836101be0554037816d02d2057c25b81430251057e949888124ee072423695d7044503ae07280eb06c2075a075c17b02aa042c039801702be0572072c17b02aa03ac09788910f721c0c089908e81bf071c0bd8155004e07841b08891025e037c037863f044e03940758fc704be0e6206fc15506c204bc0bd8891042e037c075900507fa3e9435c41e183c2071a116c355069221320f0c17b022e0554013806f077618fc9e5822b03c207ac0a1822d0512075c0ee8881025108b61aa818483d708b425b817300ca097c41e927883c301bc09e8891096e05cc14481cf24f1077608381691c220b820ebc06f01ca03ac2f38fc6838f05ec0aa811700e6005c0ae88af02bf1ddc3a688bd05a1011e111822b008e517a0aac425004d053603782ef21e605a40a2812981be03ac7fe401782b21dc4a14837f02f60eec2c587450bfe1cac399802307c20ffc08595710b4a0b941c98663002e0534094943d0f39053600b814d06fe05ec085877107761ccc011957128520f841ff85a502b2162c3a285ff0e560b9411c8393124219ec33182e70106100c05e891b051e1bf40228027066a1c7408a851f0f3205d20a6c77102f60eec39980232ae209d42288730802f0dfc0bd877107761ccc01195710b4a005c0ac83bb2852162c3a285ff0e561ccc01183e107fe0b9411c83930cc619ec368808308061d1c05e828f0d724a4c0f08334802f005c00684b4820304040a68ebd047a35120a6c25b041a3532080c3031a9103ce07980b30eea04044588a1f02461d2c381818701661dd4090812f213d04060598775020202ca079c0b30eea03cc080d5af04d903ce05987751ebe28748d488a10f1204040798a1a820302cc3ba8f5f143a46a444b88a5293a09b2079c0b3003e03cc32f838b038503de1aa832081e7057c38496270202232200fc01f151603cca5a8aa281e728940798aa101ee349c53f40f7803229c400f8a8b05b628340e38a2481e70064538801f151616a4059401f87de08bc079801f141a28941d383ef01660ba4a5640f381662a8c23c8aa3003e283400c8a71144a29fc1a18377024603cc0aa8aa081e7007c50683a7144a52b4403814d0165007e00f8aa3144a006453880b306b203cc55095af024610bc3b781d681e728941f780f30165007e00c8a7101660f042bf8159144a03dc53f898515423c3420281228033007c5458a25016607ac50681dd154603dc53f83e900322a8478681f708e2048a0f5c7cf003f2894059817b141a0404aa78aa103d62a8c1ef88df003d03de05982d515420ea417d88db01ed0bee16a8aa107de0bec059881d02361a9c0fb86cb123229c216ac0b300320fac53080b3053a4fb4527426d9162048a105c6e71485070e16a81c314ae1da405941c38386292c1ac80b31432082c0798a54841728640e18a4b06b2065409180b305c62014a568489041609b216ac195024622c405941dd85d2562a0e1c1950246070c52a88c10165070e0ca8123143202cc0e18a570eda22c20e1c0b302f614bc3a141958166070c5258195148e1dd47af94b503ba295a0e1c1c314aa3c3450c41c385aa291c05983c3068229244c28a57038622b43e3933714310d062d78a1885ab0e8c94c8a18832b0d54294819501660b5452a81eb14ae03f450c42d586aa14a40ca80b305aa) (ReplayFast.packedGroup 6 0x4a0c1c2a100250606972801282ff0b7c009417b84a6004a0bac2e3002505ce0f2801282e319a4009416d9226004a0b0c2730025057e27b801282af0e2c00941558f36004a0a8c929002505363808012829721ac00941499162004a0a2c28d0025050e4428012827f068c00941299c0a004a093cd710025046e7008012822f377c00941138a72004a086c59d0025042e2bc801281f31dbc00940f78ed2004a078c59f002503be3ba801281db1dcc00940eb8b82004a072c5bd0025037e2dd8012819716e400940c98b6e004a063c57f002502e62bd8012816716d4009409d84b64582041c083013a3e4412e8fa0813b0a0c1359152810744ec7c382292261018e00992570072232c8f7405f802615fc0ac8233078a014c0318083013a525402f918d016202cc1f382c3073e158418889650026377469f81451cfa16fc74a40b38c5a4bc204ec06d00c5017e031806d020e02c404183c5021a017a041c01300c60724435809d063e004c03181cb0392020c04e886b039a55cc24180b3090a000444240b38026018c0e4809d10d651a40e6957324dd027604180630396072404e80b3017207341e281c481730f143978901084a1542059c0130b36479495b409d802614cc041c01310d6018c0e48053078a020c04e91ff0426083c108812f01121ec40f5808a813b018c04181c9025e072c02983c501620274059836500fd02ce0e4812f039a084472788bb09a20b1c97f80f8813b02740e688bb1c9e084c44187470d69027626882c70d9213a407c4083802621ac95c407fa5fe049a031c08300a60d9405c809d00c623649f480c680c7004c03f808300a60d9404e83c5046621ac233925d00c6285c1cb8a4280ff020c0298365013a08ac31f808300a60d9404e822b0f6202e41e2807f01921abc05940c99efa446c12d911080ff004c04180b9013a014c1b281270446475c8fe857f11b2238c149807f29b9031ea4b8527029259c205cc013013a020c02983c504661ec41b280c723ae16fc05c80130b7e0d9429b8198818f004c29c80130106014c1b287b1013a0f14119857f02b202ac06380b71d4e00942da956d091a0ab2063c2330173069c15640b3a5fe46b2055c5bf002502760098233013a120c2bf815910f60e44055833f052502ae009859d0afe120c119887b0722127c0ac84a3036a15a204ec013078a15fc1409494812b14cc009408fa7da004a045c18d06fa41f2041c3e7296501a651b8a17118628ca032d1ef0025017e11993fd2359014e0bd8013802602ca023c8f7040a02e2021c6e104e21c82016c8cf1292076a011c46d0b42060200ed20f001a4af200bc6dd0565004e009802d030605fc00b8175003a010c3c7401d8306008c00e83bb005a004c3ca869d0216248402380c501c60a4c80581d3292a3dcc1fe83f2808f060c00b80130216248401680f10f2a52d402382a90e621b3c1ef80ef1b2a05743e080cd2316509c39140478306005ca5a802d0b5a1b3c1ef80ef1b2a05743e080cd018d004e0c194b5005a042c02383e100be0d84032806902fe007402980130d3a558c06681c928de0c1c2d687a10d1e020c1aa80a71fbe4a8c7bc40538306011c034806506c20f84a5a802d04de032c02988b70726168412293e30dc21a141968425012a42bc0e881cf08e659da029c06501960f6c1378183008e05c40bf83bb10ca01a40ab94b500be24141f0802d021614ac045802500a60adc0478f0b27c61f04342809d01561e3cadb87c88157462c016810b124656dc48f409d8b120642047c183296a00b445b408b884a01a602f815d030652d4085806901160d543d0408b80ca060c023805f0216558c06480cb1dcd01a6032818300be042c03480c91d5e1f0c3d6818302fe007408e8ec880d301940c1804700be52d4085869d2ac6253c32987a10dc20aea032c047030652d4085806510061a6c367835500d220940c48595117a066c42e811501162222034c10b10060194367802d06aa011c03480ab102901a60c1802d0f1a05fc00e836100be0f84085829f10ba1a740e4946f0f02020c0698287221a3de4378807d04f5011e0c194b502160614011869b008e2042011c0230e66060ca5a806902ba16840858185005a023c3c88839013a225c8c388a5084a20dc6ca944d109210c421780c50d0a029c13d851508d659da04ec02d0f22008ca1380ab1091023e0118733030652d40bf806902ba16840858185075e08b400e83bb02b20ae408d80df0f52052c0a780fb0a3e1614263842509e613d42a882d309d5020e7f8953b052d0196359805f8306005c0bf402d830652d40c1802d02fe005c0859601031e0324072836100be200c34d88150d661b3c1aa865d0ae656d4042889d0f5a1e1c0328425157e0d5407b92570c5e07aa032c10b0306200c016835502fe005c35986cf06c200741f0806504e21c840a781510dc2045407d832f11ca0e4c21880b10b0a511c0414065885a239c0b0405f805a060c0bf80170216063c06480cb00ca017c9f182450d0a0274373808480bf0194072808f0c7e017c0c1802d02fe0d840c79601002e042c329868f060e0d541d7857303d6058439c807b112e239c8c382b480cb0394047863f00be060c016817f002e042c0c780c901960d8444783e110ca0ee4ae98065296e48ec32a852b084a22ec0428e1103a2)))) (q (q (ReplayFast.packedGroup 6 0x52d42a082e10022047401c82a7050608a484040558062005c09f86d10dae045c0fa80ab0d7100c600b8113006204fc30f92a08063015400b811300a60254055800b021659cc0ae80870bee17e42fe94512c3a226c0188047296a4c4c1aa82fc80ab005c0898053012a02ac005810b066e4e8c33085f700630574317808712a6483ca5a93130a820b8400f82dd0149005e018836b02fa0f0408780170226187c9d192a1047d00c608980170156021c30f8641013a1a2c0ec40178156002c0898087012a042c0cd889b002e0afc0b282bd00620e3c1c8817d24ea13543ea925d07e65982018c2bd1136513ca584017802e044c043800b03360254085817d02b2043c01880550c52384c991800f03bd01560188113001605f404a80b3010e226c0cd80252c063b640ac836900aa29741f3867f0dde132c0b0801a80ab0f040878ed902b20af40858911015a015436e81030a16159423980ff08660dc418b839f26aa1ad202ac10b03be065c03385f124f100c608980870016066c0be83c1021e3b640ac801706d2025404480b3021645f416086250946015404181b7006200e408e8b1c80ab173c18c8055264624e411b896e802f0da408980870016066c05980ab012a47641f493f3247a0fdc34f801702fa056476c810f07820c3c05481b12671030e1ad96608063009c09180770415002e0558113010e02cc01892f502261aec45386b90caa4b0c00582e101861d8421140c38d3a2afa018c03101660254272813f02ba139c08980870a3e030c08c812525e6186c35b86552586002c7a89293257a06e49048130824b1ae428f84e509ce00c404a813f02ba030c08c80b309a6044c043810b05820492098c1951066092c69441259a6634c4431411980a604fc1be811d1bc2285c50e8a0514560d6c2bb8176818700c404a84e5027e057427380530226147c03b8a071482285c2bb8597023a07b45198de1146a48d437687c3238a0462052ca430636285a018c11300620dac4b28087059900c601884e709a613940528369026205ac1df82f3072a0582054c0f10521029601892f509ce134c27282bd0152029417b40a9870e0e240b04031a5ea025404484e709ca044c04391fd024a0dac1b4830f018600c41e080bf02ce02a4793818510fd02a60448167017e021c00f80a9030b226c49840a981523c9a0b3c077004e290400f81950fb6281a092c113010e066404e40f3824a059a06dc47f04a102764b282cc811b1aec35c865500161d8202cc061104e45f2028c045257a01449804011945a28ac0798a04800b001400880ab1f4e0014008826b01564572008c4070322071c0088f8e800b0014046805901b600cc05c846d02fe02749bf8953030905fe0f2931a8067023401980db9dda3a942fd877c80670164019912f035e02ac8a04033821a01640468005006605b4002801d0216453c2b4825b09a64582019d1fd00b2023425284a301b6226c00e914f03d2096c8b084e509ce435c816916f21ee45c483181b310c200ca06dc4a500b2023404a80db013b02748a740dba3fa4af4022826705c2070c1b6825b0801016604680051f0a3e7c6a985fb00b247f42118f5d02160034022920f1e4a131c3ea8f331f1e0374133824b038501666a98005017211b40b084d302fe01647cb408d811a036c7cb820d1f1d036e0558fa6811b08a4046807703d6025444d80db23fa139c08584e509a6416c09b8229047a001476190ed0012456412c87d50066189481187cb22ae203c70640db800a036a0f5c229047a451a06dcec303c90236114912e80af018401f80c8805f021c0f188cb00c20204944803d005e00d410c806503d63ff4821904b1f7e002404680db04ee015c379902e83d707ac7de8075012a3f020f5c0e9003e11fc23e9051208240e47fd86a900ae092c17c9052805f40f482c8fff209e3f0c06e802e83cb134c0b041e1823611b435792de83bb4a6459e41d786d619fc1b441d382b6132c98041d180ce254c21a83150b9a04340a0402f8bea092c01741cf80464c6a0e6c10d021603aa0e5d167227209748a641c9800e1ae20e3d1370322451a0e2d00d21a2429414290ce837b229c21141b580de1dfc1148902833725941b582be819323840cd40399e923d1c12e8f4c801f019c1214007819203940558655004a003c39f8039113606d4030882b086a45f42e587a70016001a0dac0391136003c39f85ff0d5e032407280ab004a04040ed91fd1c5a4b0c26c84eb001a1f5425180d705c20c2c113809904ae40ac19d4039801e1cfc2ff86af01ca02ac01c810103b6436c716820101de1a0c084c91102f900e607280ab06e5001e003934924ae00f401c81b52949001e2b48007030211d4084400f8d5e02ac00785cd0c02076c0308143086900be23e802e81af172c341864b2ced003e35580f90d5e0394055800f00c206f49c580d6837b05c444d40d78156039435780f90d56003c41581710156018407c80e5086a245406b934909e1035ea5292890369003e0ed91fd1c5a4b0c87d8171001e00349a4889b086a245406b81b5a3fe0e048dd41ab82160dca0d4c0ff0e8e07fa0d3c4c70301068e19481a304d60b120d1cf7104b643fa048c0bf0122460a009c8730025066e0de8012833307ec0094191863a004a0c6c2d70025025e04b8012831306ac00941858602) (q (ReplayFast.packedGroup 6 0x2a403a8059009a043408081db23fa009404f86050092042c0be83c501824bfc08784db020e02841b589650faa00840b181e7086201a40ae40c1821a176c2858f028093012455f900b021102f603a804d0b9a1a54213861f0152002c0ed809f8216108c37a810880ef1a542ea80ef01521adc31b85cb116a015203aca5d0016018e07781cc80bb2afc2574059821a002c00940519e0605341b58626809b002c026805101de0052028c8cb010e10a4988845f05b201440be92131222016a028c087119610a49828065021a040c98894a9084a004c0ae805100af402c9a484f280a3007c35585291fc90136a9a8087084a0172020c425011100f68fe82572199006e2b285670abe4c0400d804501b100e639784d102c100c6096810b035900be7968f31028e3ca2011c529229500560a2800f801a10240068087004608840078031002a202c04382210c5e009403080352512027c032817b0d0e00bc00f81390951008e0068087001e0094018806101024c64944803d002a072c06f80231da21c1c02c821503f9008e0078031001a018498c80150396037c012803904ba3acc0114039801e00c40068061263200540e580df004a3bdc011c0590d71005609d905500ea4172007c8cb001b00e4012800f0c5e005419280231f26358412e8f890082037c0a484d3086a15a400684a31c5a1ac2020cf9304ba3e246b08040804718bc0114041804a0c943bc4015801e18bc01c801500470a0c1148057226500563148f931f5a09747c484e50e163eaa007c0411ac23e8c7c98039004a00c400783250292002c90789531136078c00a800d009a3cd47b7802309463ea430b83f301a24a7c17c811d1e4e090404280c08047002c31e810b0ada03cc2b4400f807201047d18d61004a003c1928022808300e403191550082139c3bf400f8172187c0288325001e478a020c0390c3e0c9476880250062008c03b8027027a1dfc15680df001e0c8c81384af22be11d435b85f701ea43c430b9255253e09040208fec80c700e40188063017a009c30f832504d63acc012802300ee04dc09e9055055a4f4406f90bd001e0c8c257901d228611d40aa8005033e0a2c7f341558bee03d487492550c2e4a7c1208fe7008301049e340238c3e02e498d846d0d52008c2b640bd807202f401840f38992242205ec0bd026e0c9427380251bea0554028c32501721aa4028925880c709ac01c806300af139c0da4039843600e402b80f322aa096c7d140f3847a08347c94057843600e41238f9c8073052408d801c8063424402b80f3007200c48438e1b1c3a1f947a8825b212e05d4354817e82eb03cc01890870072387470d87e51ea2096c84b832502ab06e435b40f3807200c4843909b04524a6c7a840398226046a018c0f300ae02e401884071c3609ac7a8861f039e00e2079c03108b603ca018c145006103ce84b814500e9032e07481ba80af07340a280571ea208a4135909b210e02f60a4801c80af051402b908700624a9484f8061010e4a2494782191f9641fc198907501d211f417f8a7e811f5784715406da82605e2023c08f1bb60f24adf81928087081c023862103c605d4231815500da4c841f380430196116c90b87df0b8a0094197800f29fd010e0ba804703c6081c231932107ce03cc0aa92f500da03bc357804302fa063c05e40f381a6520205ec0c7017a259415e8767014502f60d180f3084a02f4949821e82eb011c0f1869d08c5055602382070c42078c35b85f727420732093c0ef024d053e1128f7a822b0f9c0eb40fd83c6045497a841303c6002c07e80250086078c08a814f24ba11b40868f6707fa3da40aa817504b63d6c0c687ff02f905d687581ef03e105567b3820d041207c20a7c06125a1045605c81e323da0bac08a80fd0156076a08ad31b0d5e03f60f18184808701b404f862d008603f42918415004903f602181e308c64c84316846d02c2237420a841701ba134425a404383c602e4036862d008647b407e930503b503f60f1800a808707849d183f90bee4c6a00cc35501ee03e40a7823b2afe201440491870f0e00645c48d1d266e07dc3678085022a055421280428033053c07b823b2afe20243d6880723162014452801901de0d5407c8175170e03f442580850a7a50643708155022a109413881d482eb461c9cc83ed0109053e00c80ef06aa03dc07c89bd19e633d45b886cf01fa05d404287a91112225c921814f084a09c20a7c3df0b3250dc39286e10dc618442f18155022a0d44350814f0c8a009c32d886d053503f6294818919e633d45b886cf01f906261d188c3037e2e220b5c16b095a11b4029810d0312142a0c2c00b023505de44d91fd037a0074134416b80a602fc0ab8eee82cf042c00580ea827f482c4928ff6826347f41134129812a06aa092c2711f3503ce133850d01e50466022939c822f172c74586fe81e303dc07881508207484c07540e18aee15cc58640dd8da606a204ec267013902ce35c88a722fa1894291800d02c2108a056c1c90d0102a607786b8814b10340d4409d86da070a046c0dd01c20c32041c5c3012202ea031cf89045244f202ac46d021a15b201cc06122fa018c0944031a122097484d40179ee623ec7c540118dde04bc161944e8017025402a815d0226021c0058031002e014c05980ab011a1ae4127917d0582) (ReplayFast.packedGroup 6 0x132401086ef00ce3d2c052811d2bf9004e23680650d7a0072003c10d000a031c07580130abe005c00e810d018e03ac0038333006a018441e862500ba020200ec10d03b61ab42b64017821a004c00280c701d6001c042825701ee009c029840723fa136c26c801702de232c01983c51f163c8406d8f58802f11342e685cf0bf60ccc7cc81250e163e52009c10d000a031c0758007010a095c00991fd0012226c465801d044d004e08680c701d6004c0298181021e05a47f2801919662d5c7868c9e800b043406380eb004a004c0ac8129098e1fac4068007000a069c0ed814302d200b2002c80d098e00140b4804503050016086880d23fa04a406380eb000e056426387eb0026009c76c8037086211d4173818b059e0f1428e8005003e09c41244005821a031c0ac87eb094600943ea8005002e02340174005821a031c0758007000a014c00481e300e209c40e28f2101b63e2a01bc10d0252031c075880d000e056426387eb004a004c004863d02e200b601b87d505c1009e0168159004a009c0638642804f04340168159018e131c3f58149000e009c25186b4804f043401680950292001c0138159018e131c3f58013001218f40b8803702d204642794037821a131c04a80c71db221dc421847505ce060c279804b04e20272016c10d018e00b407580270246095c037889b006e007c003803f0d5a00742b68fe50abe05a40c0403f801204c40ed4037821a00b403780c701d600c40ed841d004a009c091825702b205843b0814109964d2437781d103e500c63568054805b0094055806f02b200b400787df021a1de40d0402d80de02ac016800f034201ac94980c8805b02ac3ef80148057219c0044029a53228b2011d4b502f9006e3738022801b18fc004400b89e2057c2659540800704bc0054001825e000404c800f01320512000c7030002048408e8b6d0a5204bc00180ed22da002e089800e8007014c090811d15660df45b5954f16a2000c09c800901de0d8c894400396d6553c5a8852917a21ecc3db88a50f5a5274a6d8b41163603bc1a24001825e1c0c847800b001a006c7a780010006104c0b580648007043470c8e170005000607e8477021a423c70c8e17200e0004001c27104d642543bc90848003013c14a882d106a1e7c3cb80790052000c015906f019e421413b800120e5006e381812f00160034086801b23c61894030843508ba049a00dc703025e002c006846d02d6019401f923924ad003609787031c2e0fbc847800d213203bc054869d003642140658fc902d6401c7e78e3320e5006e34a88f3114e03fc0a284c90165002e84780e901c6002a006c703025e0024847863f01de05dc01a80368017401c0b58fc88013002c01880ef001a1a74004801b1b3a4d9c98291ff078a05f200dc009008200c400d802d084a001a016c01b001a002441e803101de003402080b510de07e401692f5084a19040d18e5306d50106006869d26b219e497a931a80370104018800900361abc077800d031e017c1b4812f00fe4e3a020c03d0061006e00680ef0d3a4d6435a81db000e10a40be818f093e017c0978944801300c4077802d021a0034004804303b6006ca8d846d01a603540be8d75019a10d420b8415004200e406e401b8012010c0ed803101de00b4006869d021a010402480bf0e92549c00d8159004a05b421a404184e214a40204049801a582c0218009006203bc024842508620134028817c809b0dac4b291131eea08a48834049801a582c004804303b6378c01880ef021a004c02480d502fa01444b2804c80a3031c051404d811200340a5836b027e444c7ba90b11fb2080c07380688093002402181db1bc600c4077810d0026003434e817d1db20dac4b29017001a052c1b5813f22263dd485891151fb217a4101804f0b8d010e006869d010e116403093110086031402b4043810e00c40778425011214a403795fb00b6030c0474009a6de00c435792f5263603bc01680430c8209c400285fd00b6070c00f824d001211ec85d4043806203bc0868013001a052c21280892bf6016cad7809f2c422a42018c10d02cd00b60868013001a00b4081815700ed00b630f862901de0434006869d0c5a109c2178433010e00940ed8101005a129401884eb099a04541b4402d821a04042e681db0282004c8f19349201611340be84f51db21e9a006c10d00ea003405c846d0cf2580498992590a1600b435d803d81de05f2016c6950d5a4bcc230811a801b002c031800b001a013408681030d5a128c23180750d5649940ed80b50d320164016816d02ba00f4050402d801a013408681030d5a128c23180750d56499405a8699017a0164212842902ba0284282836b242605f42b492e9005a23d40eb402d864e1484a9881b110b602c2006c059009a00340788049084a0574050802d06d20594381812f029e01cc045402d809a01d40068049017a118c005810d00b203c4212815d014205f40168429242601449a482c909ea182c36a873c805b0f141b58043018200b478140c18bbe4972028c07502fa0f14026923b110249e41318051021e00b2050cb1d013f56bc5ff8f0d17c1012600680ef0289003605e80750092003407781110d6d00360068049017a01d408681030c824bcc00385fd0bf2099cb1f850a801b012402687df01560032024c00b08c6))) (q (ReplayFast.packedGroup 5 0x541ee803b003629b464f801315d1006e0868003002e00440558001001a00240d2801d0eb2006c04980910d5612ba00ec017000603bc00880050132003c00a949d115200240d2934b15f615cc1df88ab0ff6462c1ee82671126195439d873506de1b2c34482f106be2bc200dc00301560004006801a802b005c0088003015603bc000800d01e200245488afd19ea553c1308ca30caa069404180148037170c05d40178022003c1378003000a0264077800101e20f1400b8a9116ee33d414c8eaf0ae61f043e1918b0ff61e1c4258ca3021e004400481a50006001404c80ef000203c4409811f198d005e00883c5001e000c002809901de0024a4e83dd2b5e00ec45488ab16e22d4c8c587fb0f0e15cc0d280170caa099400a823525d6204c08f8b60802f00440018005013203bc000800d00121cec39a836f0d961a2446a835f16c1004e001800501321654000800d076a22fc13087b30caa2294a1086b48023000c002809901de0004078801700220a7c00740118006001404c80ef000203c4008400f8006001404c80ef000203c4007801182a62a42007c00f0022000c002809901de000407885290026005e61995af1661004e0028003015603bc000800d01e200240f180130e06161c8b282af0fce47dc00b82cb034a06748694017800203c40028703000602ac07787b106ca4462009c28900110046000800d001e1a7441e8013021a00040068003015609043a48005013203e407780f1002214a467e8cf5284e029c44b8fe916ee461c0718e2a80270434000800d107a000c077951b08da19c4332842701fe004c0be81c10be100460868003000a026437380ab01f2000400680f10e92045c29483050035003e0018005013203bc00080f118ea56bc5a140078002003400180ab1fb603a47fb4005884a0002001c10d02a2000600280ef029200140048001002e0d841f08383289e0014004800101de0d8444d92d6800304340028001024e03bc0014001800a03bc0048053000202fc3e295910a8204ac0074001800a03bc00e8687000a03bc0a480091136001c000836107c2004496b4001830e000200ec00501de052409a4005800a05f200bc0ef2ae100569df80088027056c01c400781e2008c002c007000a02ac0ac8013008e01b40b985830341004e0038005012a02ac00993290029004e09a80090baa173431c8625086602b406b86b0800f04340028095015605643b080550d7100160868007018e03ac0028013083e226c4658031002e3b649be80090cf2026a00bc10d004e00140428257018e03ac00380131196107c20e802500a605640049301091e02dc057830903a6) (q (ReplayFast.packedGroup 4 0x40068009034a00ac03e807b020a1212005c00f000e0ea40018005013206fc00780070752000c00280990156000407880152312002c5168b5f002e00642b982ab10962cf4451805f0f1604ca00bc00f0002003407880092c02025c59e829d169d00561ac800e8017043400180ef1aea02ac07280f90002003400a841303b64c6c28182ed0015005600180050132006c00b85290029006e003800101e2038400783a9079e0fc4403918b1096003c00080f1054a29e200bc007000203c4573954f18c1005600a800f000203c40048cb515de29e42628339079a0a2464d4015800e000407880e10006003c00280990012553c10e8a150bca0aac1448742800f003c0018005013203e400080f1000e005466088c317290056003800f0006001404c80f91dca56bc5ae4007800603bc3e78003000a026407c8015000e56bc5154007801e00541e98003000a02642ca800906b214a40df86e72b5e0aaca1b836f07421b2c938801706be0af42588e23000e05a43a14017800603e45b54015801e000c002809901f20004078800906b22e542ad83d11aca462407d87c306de14b440987fb05e900460018005037e0262007c003000a026407c80ef000203c40078cfd2b5e2dd2007c011001e19e47518013807a000a007c00f0006001404c80ef002e) (ReplayFast.packedGroup 2 0x17001e002c0098001001a0aac00a40018022002c00780070752000c0028099015600040788009066e0d7c8c48703025e2db409085292c89005e008800f000e0ea40018005013200040788028802b004400780070752000c0028099000203c40ee4011801e001c1d48010801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40045 : (runProg 6 (evenMask 217) (s40045,get4 s40045 0) p40045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h79 h80 h99 h103 h104 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s40045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7055,(R u1 Z3 1)⟩,⟨Z1004,Z4730,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6254,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3823,(R Z7354 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨Z1161,(R Z4843 u72 72),Z1161,Z1161⟩,⟨Z1943,Z5553,Z1943,Z1943⟩,⟨Z2780,Z6512,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z471 12),Z4171,Z7691,(R u12 Z471 12)⟩,⟨Z1370,Z5151,Z1370,Z1370⟩,⟨(R Z2210 u35 35),Z5756,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3047 u124 124),Z6682,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4414,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1484 93),(R Z5276 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6074,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3325,Z6841,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3654,(R Z7146 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z1035,(R (R Z4773 u72 72) u79 79),Z1035,Z1035⟩,⟨(R u106 Z1758 106),Z5445,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2605 113),Z6352,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3878,Z7490,Z256⟩,⟨(R u24 Z1206 24),(R Z4874 u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1976 u104 104),Z5602,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2829 103),Z6548,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4214 u79 79),(R Z7722 u64 64),(R u12 Z522 12)⟩,⟨Z1400,(R Z5199 u79 79),Z1400,Z1400⟩,⟨(R u60 Z2248 60),Z5856,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6724,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z907,Z4470,Z907,Z907⟩,⟨Z1500,Z5321,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6108,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3384,Z6872,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7217,(R u65 Z66 65)⟩,⟨Z1095,(R Z4797 u72 72),Z1095,Z1095⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨(R Z2678 u124 124),Z6392,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z298,(R Z3994 u72 72),(R Z7540 u104 104),Z298⟩,⟨(R u93 Z1287 93),Z5077,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2056 u56 56),Z5652,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2921 113),(R Z6610 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z575 12),Z4270,(R Z7762 u64 64),(R u12 Z575 12)⟩,⟨(R u12 Z1419 12),(R Z5223 u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2299 45),Z5990,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z6757,Z3205,Z3205⟩⟩,⟨⟨Z957,Z4519,Z957,Z957⟩,⟨(R u93 Z1532 93),Z5346,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u104 104),Z6152,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3462,Z6910,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3765,(R Z7277 u64 64),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1141,(R Z4817 u72 72),Z1141,Z1141⟩,⟨Z1858,Z5520,Z1858,Z1858⟩,⟨(R Z2757 u56 56),Z6432,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z360,(R Z4046 u72 72),(R Z7580 u104 104),Z360⟩,⟨Z1341,Z5109,Z1341,Z1341⟩,⟨(R u106 Z2174 106),Z5700,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2999,Z6644,Z2999,Z2999⟩⟩,⟨⟨(R Z692 u16 16),Z4347,Z7818,(R Z692 u16 16)⟩,⟨Z1444,(R Z5247 u79 79),Z1444,Z1444⟩,⟨(R u109 Z2323 109),(R Z6026 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R Z6805 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z988,Z4587,Z988,Z988⟩,⟨(R u93 Z1580 93),Z5372,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6196,Z2522,Z2522⟩,⟨Z3528,Z6990,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R Z7067 u64 64),(R u1 Z14 1)⟩,⟨(R u24 Z1008 24),(R Z4753 u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1733 u42 42),Z5422,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2558 113),Z6270,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3858,(R Z7370 u104 104),(R (R Z193 u72 72) u76 76)⟩,⟨Z1187,(R Z4849 u72 72),Z1187,Z1187⟩,⟨Z1948,Z5572,Z1948,Z1948⟩,⟨Z2805,Z6520,Z2805,Z2805⟩⟩,⟨⟨(R u106 Z495 106),(R Z4190 u79 79),(R Z7706 u104 104),(R u106 Z495 106)⟩,⟨Z1382,Z5159,Z1382,Z1382⟩,⟨(R Z2214 u35 35),Z5777,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3051,Z6692,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4422,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1488 93),(R Z5284 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z6082,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3337,(R Z6847 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z7152,(R u1 Z38 1)⟩,⟨Z1039,(R (R Z4779 u72 72) u79 79),Z1039,Z1039⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5454,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6364,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z267,Z3882,Z7496,Z267⟩,⟨(R u24 Z1213 24),(R Z4893 u72 72),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5612,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u120 Z2867 120),Z6556,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z558,(R Z4230 u79 79),(R Z7732 u64 64),Z558⟩,⟨Z1406,(R Z5207 u79 79),Z1406,Z1406⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5956,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6731,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z922,Z4489,Z922,Z922⟩,⟨(R u29 Z1504 29),Z5327,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2456 u64 64),Z6120,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3432,(R Z6880 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7247 u64 64),(R u65 Z70 65)⟩,⟨Z1102,(R Z4801 u72 72),Z1102,Z1102⟩,⟨Z1837,Z5497,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z6400 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,(R Z4006 u72 72),(R Z7544 u104 104),Z305⟩,⟨Z1304,Z5088,Z1304,Z1304⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5663,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2942,(R Z6618 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z585 12),Z4306,(R Z7800 u104 104),(R u12 Z585 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5229 u79 79),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2305 45),Z6002,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,(R Z6771 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z967,Z4535,Z967,Z967⟩,⟨(R u93 Z1536 93),Z5352,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),Z6160,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,Z6930,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7291 u64 64),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R Z4825 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),Z5527,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2768,Z6440,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z369 24),Z4126,(R Z7596 u64 64),(R u24 Z369 24)⟩,⟨Z1348,Z5116,Z1348,Z1348⟩,⟨(R u106 Z2178 106),Z5711,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3006 60),(R Z6652 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4370,Z7825,(R u80 Z708 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5253 u79 79),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2328 109),Z6036,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3298 120),Z6812,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z992,Z4614,Z992,Z992⟩,⟨(R u93 Z1592 93),Z5380,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z6212,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,(R Z7009 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7100,(R u65 Z21 65)⟩,⟨Z1018,(R Z4763 u72 72),Z1018,Z1018⟩,⟨(R Z1737 u42 42),Z5430,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2577 49),Z6278,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R (R Z7376 u64 64) u104 104),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R Z4858 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1960,Z5580,Z1960,Z1960⟩,⟨(R u120 Z2817 120),(R Z6530 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4198 u79 79),(R (R Z7711 u64 64) u104 104),(R u106 Z505 106)⟩,⟨Z1388,Z5182,Z1388,Z1388⟩,⟨(R u99 Z2223 99),Z5788,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3060 60),Z6704,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4434,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1492 93),(R Z5305 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z6090,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,(R Z6861 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7177,(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R Z4785 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5462,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u60 Z2642 60),Z6376,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z290,(R Z3978 u72 72),Z7515,Z290⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5058 u79 79),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2041,Z5620,Z2041,Z2041⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6564,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4246 u79 79),(R Z7746 u104 104),(R Z562 u76 76)⟩,⟨Z1410,(R Z5211 u79 79),Z1410,Z1410⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5966,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6741,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z927,Z4506,Z927,Z927⟩,⟨(R u29 Z1508 29),Z5331,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6132,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3439,Z6890,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,Z7252,(R u1 Z90 1)⟩,⟨Z1114,(R Z4807 u72 72),Z1114,Z1114⟩,⟨(R Z1842 u35 35),Z5508,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u113 Z2720 113),Z6412,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4014 u72 72),Z7548,(R Z325 u39 39)⟩,⟨Z1323,Z5093,Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z5671,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u106 Z2978 106),(R (R Z6626 u64 64) u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4319,(R Z7805 u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1427 12),(R Z5235 u79 79),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2315 109),Z6010,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z6778 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z971,Z4551,Z971,Z971⟩,⟨(R u29 Z1556 29),Z5358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6170,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z6952,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3800,(R Z7319 u64 64),(R u12 Z146 12)⟩,⟨(R u24 Z1149 24),(R Z4829 u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z1906 109),Z5536,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2772 120),(R Z6448 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R (R Z7611 u64 64) u104 104),(R u65 Z434 65)⟩,⟨Z1355,Z5127,Z1355,Z1355⟩,⟨(R u106 Z2183 106),Z5719,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3037,Z6660,Z3037,Z3037⟩⟩,⟨⟨(R Z745 u16 16),Z4379,Z7834,(R Z745 u16 16)⟩,⟨(R u29 Z1471 29),(R Z5259 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3305 120),Z6829,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u24 Z996 24),Z4675,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5388,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6220,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,Z7017,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z7122,(R u65 Z26 65)⟩,⟨Z1025,(R (R Z4769 u72 72) u79 79),Z1025,Z1025⟩,⟨(R u106 Z1752 106),Z5438,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2590 49),Z6288,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,Z7386,(R u65 Z239 65)⟩,⟨Z1200,(R Z4866 u72 72),Z1200,Z1200⟩,⟨(R Z1971 u104 104),Z5593,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6540 u104 104),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4206 u79 79),Z7716,(R u12 Z517 12)⟩,⟨Z1393,(R Z5195 u79 79),Z1393,Z1393⟩,⟨(R u99 Z2233 99),Z5809,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u60 Z3067 60),Z6714,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z901,Z4451,Z901,Z901⟩,⟨(R u93 Z1496 93),Z5314,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),(R Z6098 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3372,Z6866,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z7205,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R Z4789 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,Z5468,Z1829,Z1829⟩,⟨(R u120 Z2661 120),Z6384,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3985 u72 72),(R Z7523 u104 104),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R Z5068 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2052 u39 39),Z5641,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6602 u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z568 12),Z4254,(R Z7753 u64 64),(R u12 Z568 12)⟩,⟨Z1414,(R Z5217 u79 79),Z1414,Z1414⟩,⟨(R u106 Z2279 106),Z5978,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3181 u64 64),Z6750,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z933,Z4514,Z933,Z933⟩,⟨(R u93 Z1528 93),Z5339,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z6144,Z2473,Z2473⟩,⟨Z3455,Z6903,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R Z7266 u104 104),(R u1 Z102 1)⟩,⟨Z1131,(R Z4813 u72 72),Z1131,Z1131⟩,⟨(R u99 Z1848 99),Z5512,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2743,Z6424,Z2743,Z2743⟩⟩,⟨⟨Z354,(R Z4030 u72 72),(R Z7556 u64 64),Z354⟩,⟨Z1330,Z5101,Z1330,Z1330⟩,⟨(R u106 Z2170 106),Z5679,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2990,Z6634,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4330,(R Z7809 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5241 u79 79),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2319 109),Z6018,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,Z6799,Z3258,Z3258⟩⟩,⟨⟨Z983,Z4570,Z983,Z983⟩,⟨(R u29 Z1566 29),Z5364,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6184,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z6985,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z164,Z3816,(R Z7345 u104 104),Z164⟩,⟨(R u24 Z1155 24),(R Z4837 u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1927,Z5545,Z1927,Z1927⟩,⟨(R u120 Z2776 120),(R Z6504 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z455,Z4151,(R Z7622 u64 64),Z455⟩,⟨Z1359,Z5138,Z1359,Z1359⟩,⟨(R u106 Z2187 106),Z5742,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3043,(R Z6672 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z750,Z4397,Z7846,Z750⟩,⟨(R u29 Z1476 29),(R Z5268 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6062,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3317,Z6836,Z3317,Z3317⟩⟩,⟨⟨(R u24 Z1000 24),Z4702,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1645,Z5407,Z1645,Z1645⟩,⟨(R u113 Z2550 113),Z6238,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3574,Z7029,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7057,(R u1 Z4 1)⟩,⟨Z1005,Z4731,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5419,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6256,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3825,Z7356,(R Z190 u72 72)⟩,⟨Z1164,(R Z4844 u72 72),Z1164,Z1164⟩,⟨Z1945,Z5554,Z1945,Z1945⟩,⟨Z2785,Z6514,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z473 12),Z4182,Z7692,(R u12 Z473 12)⟩,⟨Z1376,Z5152,Z1376,Z1376⟩,⟨(R Z2211 u35 35),Z5759,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3048 u124 124),Z6684,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4415,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1485 93),(R Z5279 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6077,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3328,Z6842,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R Z7147 u104 104),Z35⟩,⟨(R Z1036 u88 88),(R (R Z4774 u72 72) u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1761 u97 97),Z5448,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2612 113),Z6358,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z3879,(R Z7493 u104 104),Z261⟩,⟨(R u24 Z1207 24),(R Z4875 u72 72),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5607,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2830 103),Z6550,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z524,(R Z4215 u79 79),Z7725,Z524⟩,⟨Z1401,(R Z5202 u79 79),Z1401,Z1401⟩,⟨(R u12 Z2249 12),Z5862,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6725,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z908,Z4471,Z908,Z908⟩,⟨(R u29 Z1501 29),Z5322,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z6114,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3385,(R Z6873 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R Z7219 u104 104),(R u65 Z67 65)⟩,⟨(R u24 Z1096 24),(R Z4798 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1834,Z5479,Z1834,Z1834⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨(R Z299 u72 72),(R Z3998 u72 72),(R Z7541 u104 104),(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),Z5078,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z6612 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4278,(R Z7765 u64 64),(R u12 Z579 12)⟩,⟨(R u60 Z1420 60),(R Z5224 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2300 45),Z5992,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3206,(R Z6763 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z958,Z4529,Z958,Z958⟩,⟨(R u93 Z1533 93),Z5347,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6154,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,Z6911,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,Z7278,(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R Z4820 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1859,Z5522,Z1859,Z1859⟩,⟨(R u120 Z2762 120),Z6434,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4047 u72 72),Z7582,(R u24 Z363 24)⟩,⟨Z1342,Z5110,Z1342,Z1342⟩,⟨(R u106 Z2175 106),Z5701,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z3000 60),Z6646,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4350,Z7820,(R Z693 u16 16)⟩,⟨Z1450,(R Z5248 u79 79),Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R Z6028 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3292 120),Z6807,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z989,Z4598,Z989,Z989⟩,⟨(R u93 Z1581 93),Z5373,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z6202 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R Z6991 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7087 u104 104),(R u1 Z18 1)⟩,⟨Z1009,(R Z4758 u72 72),Z1009,Z1009⟩,⟨(R Z1734 u42 42),Z5425,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2574,Z6272,Z2574,Z2574⟩⟩,⟨⟨Z194,Z3859,(R Z7371 u104 104),Z194⟩,⟨Z1191,(R Z4850 u72 72),Z1191,Z1191⟩,⟨Z1950,Z5575,Z1950,Z1950⟩,⟨(R (R Z2810 u39 39) u56 56),Z6522,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z502,(R Z4191 u79 79),(R Z7707 u104 104),Z502⟩,⟨Z1383,Z5163,Z1383,Z1383⟩,⟨(R Z2215 u35 35),Z5778,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3054 60),Z6694,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5298 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6084,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3339,(R Z6856 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z7154,(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),(R (R Z4782 u72 72) u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u99 Z1799 99),Z5455,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2616 113),(R Z6370 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z3883,Z7498,Z270⟩,⟨(R u24 Z1215 24),(R Z4896 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5615,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u120 Z2868 120),Z6558,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4231 u79 79),(R Z7741 u104 104),(R (R Z559 u76 76) u79 79)⟩,⟨Z1407,(R Z5208 u79 79),Z1407,Z1407⟩,⟨(R u60 Z2259 60),Z5958,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6732,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z923,Z4490,Z923,Z923⟩,⟨(R u29 Z1505 29),Z5328,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2457 u16 16),Z6126,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3433,(R Z6882 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R Z7249 u104 104),(R u65 Z71 65)⟩,⟨(R u24 Z1107 24),(R Z4802 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1838,Z5498,Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z6406,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,(R Z4007 u72 72),(R (R Z7545 u64 64) u104 104),Z308⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5666,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2946,(R Z6620 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4310,(R Z7801 u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨Z1424,(R Z5230 u79 79),Z1424,Z1424⟩,⟨(R u45 Z2312 45),Z6004,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z6772,Z3211,Z3211⟩⟩,⟨⟨Z968,Z4546,Z968,Z968⟩,⟨Z1553,Z5353,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6162,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R Z6931 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3793,Z7309,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1146,(R Z4826 u72 72),Z1146,Z1146⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨Z2769,Z6442,Z2769,Z2769⟩⟩,⟨⟨(R u24 Z372 24),Z4130,(R Z7606 u104 104),(R u24 Z372 24)⟩,⟨Z1349,Z5117,Z1349,Z1349⟩,⟨(R u106 Z2179 106),Z5712,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3007 60),Z6654,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4371,Z7830,(R u80 Z711 80)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5256 u79 79),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2329,Z6038,Z2329,Z2329⟩,⟨(R u120 Z3299 120),Z6813,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z993,Z4615,Z993,Z993⟩,⟨(R u93 Z1594 93),Z5381,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z6214,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3559,(R Z7011 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7106 u64 64),(R u65 Z22 65)⟩,⟨Z1019,(R Z4766 u72 72),Z1019,Z1019⟩,⟨(R u106 Z1749 106),Z5433,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2579 49),Z6280,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,Z7377,(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R Z4859 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,Z5586,Z1967,Z1967⟩,⟨(R u120 Z2818 120),(R Z6531 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4199 u79 79),Z7712,(R Z506 u76 76)⟩,⟨Z1389,Z5192,Z1389,Z1389⟩,⟨(R u99 Z2224 99),Z5802,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z3061 60),(R Z6708 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4446,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5306 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6092,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R (R Z6862 u64 64) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R Z7180 u104 104),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R Z4786 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5463,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u60 Z2648 60),Z6378,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z291,(R Z3979 u72 72),Z7516,Z291⟩,⟨(R (R u24 Z1226 24) u56 56),(R Z5061 u79 79),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2043,Z5623,Z2043,Z2043⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6566 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4247 u79 79),(R (R Z7747 u64 64) u104 104),(R (R Z563 u76 76) u79 79)⟩,⟨Z1411,(R Z5212 u79 79),Z1411,Z1411⟩,⟨(R u106 Z2269 106),Z5968,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3158,Z6743,Z3158,Z3158⟩⟩,⟨⟨Z930,Z4507,Z930,Z930⟩,⟨(R u29 Z1509 29),Z5334,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6138 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3451,(R Z6893 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,Z7253,(R u1 Z91 1)⟩,⟨Z1120,(R Z4808 u72 72),Z1120,Z1120⟩,⟨(R Z1843 u35 35),Z5509,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2731,(R Z6418 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z342 103),(R Z4015 u72 72),Z7550,(R u103 Z342 103)⟩,⟨Z1327,Z5096,Z1327,Z1327⟩,⟨(R u106 Z2164 106),Z5674,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2979,(R (R Z6628 u64 64) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z618,Z4322,(R Z7806 u104 104),Z618⟩,⟨(R u60 Z1428 60),(R Z5236 u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2316 109),Z6012,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),Z6793,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z979,Z4555,Z979,Z979⟩,⟨(R u29 Z1557 29),Z5361,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6178,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R Z6958 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3810,Z7330,(R u12 Z158 12)⟩,⟨(R u24 Z1151 24),(R Z4832 u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5537,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2773 120),Z6494,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,Z7612,(R u65 Z440 65)⟩,⟨Z1356,Z5128,Z1356,Z1356⟩,⟨(R u106 Z2184 106),Z5723,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3038,Z6664,Z3038,Z3038⟩⟩,⟨⟨(R Z746 u16 16),Z4382,Z7835,(R Z746 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5262 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),Z6052,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3306,(R Z6831 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z997,Z4686,Z997,Z997⟩,⟨(R u80 Z1638 80),Z5389,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),Z6224,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3568,Z7019,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7127 u64 64),(R u65 Z28 65)⟩,⟨Z1029,(R (R Z4770 u72 72) u79 79),Z1029,Z1029⟩,⟨(R u106 Z1753 106),Z5441,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2602 113),(R Z6290 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3875,(R Z7387 u64 64),Z244⟩,⟨(R u24 Z1202 24),(R Z4867 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z1972 u104 104),Z5597,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2822 120),Z6542,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4207 u79 79),(R Z7717 u64 64),(R u12 Z518 12)⟩,⟨Z1394,(R Z5196 u79 79),Z1394,Z1394⟩,⟨(R u99 Z2235 99),Z5810,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u60 Z3068 60),Z6720,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z904,Z4462,Z904,Z904⟩,⟨(R u93 Z1497 93),Z5316,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R Z6100 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3373,Z6867,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R Z7207 u104 104),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R Z4790 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5471,Z1830,Z1830⟩,⟨(R u120 Z2666 120),Z6386,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3986 u72 72),Z7524,(R Z295 u72 72)⟩,⟨Z1278,(R Z5071 u79 79),Z1278,Z1278⟩,⟨(R (R Z2053 u39 39) u56 56),Z5642,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6604 u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z569 12),Z4258,Z7757,(R u12 Z569 12)⟩,⟨(R u12 Z1416 12),(R Z5220 u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5980,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3182 u64 64),Z6751,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z934,Z4515,Z934,Z934⟩,⟨(R u93 Z1529 93),Z5341,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2474 80),Z6146,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3456,Z6906,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7267 u104 104),(R u65 Z115 65)⟩,⟨Z1138,(R Z4814 u72 72),Z1138,Z1138⟩,⟨(R u99 Z1852 99),Z5515,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2751,Z6426,Z2751,Z2751⟩⟩,⟨⟨(R u24 Z356 24),(R Z4031 u72 72),Z7559,(R u24 Z356 24)⟩,⟨Z1333,Z5102,Z1333,Z1333⟩,⟨(R u106 Z2171 106),Z5693,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2991 106),Z6636,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4331,(R Z7810 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5242 u79 79),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,Z6800,Z3259,Z3259⟩⟩,⟨⟨Z984,Z4571,Z984,Z984⟩,⟨(R u29 Z1567 29),Z5367,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6190,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,Z6986,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z177,Z3818,Z7346,Z177⟩,⟨(R u24 Z1156 24),(R Z4838 u72 72),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1936,Z5546,Z1936,Z1936⟩,⟨Z2777,Z6506,Z2777,Z2777⟩⟩,⟨⟨Z459,Z4155,Z7625,Z459⟩,⟨Z1360,Z5139,Z1360,Z1360⟩,⟨(R u106 Z2188 106),Z5745,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3044,Z6674,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z819 80),Z4401,(R Z7848 u64 64),(R u80 Z819 80)⟩,⟨(R u29 Z1477 29),(R Z5271 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z6064,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z6837,Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1001 24),Z4703,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u80 Z1648 80),Z5410,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2551 113),Z6242,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z7043,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R Z7060 u104 104),(R u1 Z8 1)⟩,⟨(R u24 Z1006 24),(R (R Z4751 u72 72) u79 79),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6262 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3830,Z7360,(R Z191 u76 76)⟩,⟨Z1167,(R Z4847 u72 72),Z1167,Z1167⟩,⟨Z1946,Z5557,Z1946,Z1946⟩,⟨Z2787,Z6516,Z2787,Z2787⟩⟩,⟨⟨Z491,Z4183,(R Z7696 u64 64),Z491⟩,⟨Z1380,Z5155,Z1380,Z1380⟩,⟨Z2212,Z5760,Z2212,Z2212⟩,⟨(R Z3049 u124 124),(R Z6688 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4418,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1486 93),(R Z5280 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6078,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3331,Z6843,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,(R Z7148 u104 104),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),(R (R Z4775 u72 72) u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5449,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6360,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z262,Z3880,Z7494,Z262⟩,⟨(R u24 Z1209 24),(R Z4889 u72 72),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5608,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2832 103),Z6552,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,(R Z4218 u79 79),Z7730,Z531⟩,⟨Z1403,(R Z5203 u79 79),Z1403,Z1403⟩,⟨(R u60 Z2250 60),Z5868,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6726,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z920,Z4477,Z920,Z920⟩,⟨(R u29 Z1502 29),Z5325,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6116,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3388,Z6876,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7240 u104 104),(R u65 Z68 65)⟩,⟨(R u24 Z1098 24),(R Z4799 u72 72),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1835,Z5480,Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6396,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R Z3999 u72 72),(R Z7542 u104 104),Z300⟩,⟨(R u93 Z1293 93),Z5079,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2107 u42 42),Z5657,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2928 113),(R Z6614 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4294,(R Z7797 u104 104),(R u12 Z580 12)⟩,⟨(R u12 Z1421 12),(R Z5225 u79 79),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2301 45),(R Z5998 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3207,Z6768,Z3207,Z3207⟩⟩,⟨⟨Z959,Z4530,Z959,Z959⟩,⟨(R u93 Z1534 93),Z5350,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),Z6156,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3464,Z6921,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R Z7282 u64 64),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R Z4821 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,Z5523,Z1860,Z1860⟩,⟨(R u120 Z2763 120),Z6436,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4122 u79 79),Z7586,(R u24 Z365 24)⟩,⟨Z1343,Z5113,Z1343,Z1343⟩,⟨(R u106 Z2176 106),Z5707,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3004 60),Z6648,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4362,Z7821,(R Z694 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5249 u79 79),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2325 109),Z6030,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,(R Z6810 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u24 Z990 24),Z4599,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 Z1583 93),Z5376,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6206,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,Z6994,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7088,(R u65 Z19 65)⟩,⟨Z1013,(R Z4759 u72 72),Z1013,Z1013⟩,⟨Z1735,Z5426,Z1735,Z1735⟩,⟨Z2575,Z6274,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R Z7372 u104 104),(R u1 Z195 1)⟩,⟨Z1193,(R Z4853 u72 72),Z1193,Z1193⟩,⟨Z1956,Z5576,Z1956,Z1956⟩,⟨(R u120 Z2815 120),Z6524,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4194 u79 79),(R Z7709 u104 104),(R u106 Z503 106)⟩,⟨Z1384,Z5164,Z1384,Z1384⟩,⟨(R u99 Z2217 99),Z5781,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3055 60),Z6696,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4427,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5301 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6086,Z2382,Z2382⟩,⟨Z3341,(R Z6857 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7158,(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),(R (R Z4783 u72 72) u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1800 99),Z5458,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6372 u104 104),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z281,Z3885,(R Z7500 u64 64),Z281⟩,⟨(R u24 Z1218 24),(R Z4897 u72 72),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5616,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 Z2871 120),Z6560,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4234 u79 79),(R Z7742 u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨Z1408,(R Z5209 u79 79),Z1408,Z1408⟩,⟨(R u12 Z2260 12),Z5960,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6737,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z924,Z4494,Z924,Z924⟩,⟨(R u29 Z1506 29),Z5329,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6128,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3434,(R Z6883 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7250,Z88⟩,⟨(R u24 Z1108 24),(R Z4803 u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1839 u35 35),Z5501,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2714 113),Z6408,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,(R Z4009 u72 72),Z7546,Z321⟩,⟨Z1321,Z5091,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5667,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2947 60),(R Z6622 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4314,(R (R Z7802 u64 64) u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1425 12),(R Z5233 u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),Z6773,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z969,Z4547,Z969,Z969⟩,⟨(R u29 Z1554 29),Z5354,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6164,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z6948,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3794,(R Z7312 u104 104),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1147 u88 88),(R Z4827 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5531,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,Z6444,Z2770,Z2770⟩⟩,⟨⟨(R Z375 u16 16),Z4134,(R Z7607 u104 104),(R Z375 u16 16)⟩,⟨Z1353,Z5121,Z1353,Z1353⟩,⟨(R u106 Z2180 106),Z5715,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3009 60),Z6656,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4374,(R Z7832 u64 64),(R u80 Z712 80)⟩,⟨(R u29 Z1468 29),(R Z5257 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6046,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,Z6815,Z3300,Z3300⟩⟩,⟨⟨(R u24 Z994 24),Z4618,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1604 u79 79),Z5384,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2528 49),Z6216,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3563,(R (R Z7015 u64 64) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7120 u104 104),(R u65 Z24 65)⟩,⟨Z1023,(R Z4767 u72 72),Z1023,Z1023⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6284,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,Z7381,(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R Z4862 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z5587,Z1968,Z1968⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6532 u64 64),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z512,(R Z4202 u79 79),Z7714,Z512⟩,⟨Z1391,(R Z5193 u79 79),Z1391,Z1391⟩,⟨Z2225,Z5805,Z2225,Z2225⟩,⟨(R u60 Z3062 60),(R Z6712 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z883,Z4447,Z883,Z883⟩,⟨(R u93 Z1494 93),(R Z5312 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6094,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,Z6863,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z7181,(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z4787 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5464,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2651 u56 56),Z6380,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z292,(R (R Z3982 u72 72) u79 79),Z7517,Z292⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z5063 u79 79),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2045,Z5624,Z2045,Z2045⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6568 u64 64),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4250 u79 79),Z7748,(R Z564 u79 79)⟩,⟨Z1412,(R Z5213 u79 79),Z1412,Z1412⟩,⟨(R u106 Z2270 106),Z5974,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3179 u64 64),(R Z6747 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z931,Z4510,Z931,Z931⟩,⟨(R u29 Z1510 29),Z5335,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2468 80),(R Z6140 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3452,Z6894,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R Z7256 u64 64),(R u1 Z99 1)⟩,⟨Z1127,(R Z4811 u72 72),Z1127,Z1127⟩,⟨(R u99 Z1846 99),Z5510,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2734,(R Z6420 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),(R Z4026 u72 72),(R Z7551 u64 64),(R u103 Z345 103)⟩,⟨Z1328,Z5097,Z1328,Z1328⟩,⟨(R u106 Z2165 106),Z5675,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2982 106),Z6630,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4326,(R (R Z7807 u64 64) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5237 u79 79),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2317 109),Z6014,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z6795,Z3237,Z3237⟩⟩,⟨⟨Z980,Z4566,Z980,Z980⟩,⟨(R u29 Z1564 29),Z5362,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6180,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z6982,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3811,(R Z7331 u64 64),(R u12 Z159 12)⟩,⟨(R u24 Z1153 24),(R Z4833 u72 72),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5541,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2774 120),Z6496,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4147,Z7614,(R u65 Z446 65)⟩,⟨Z1357,Z5132,Z1357,Z1357⟩,⟨(R u106 Z2185 106),Z5724,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3041,Z6668,Z3041,Z3041⟩⟩,⟨⟨(R Z747 u16 16),Z4385,Z7840,(R Z747 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5266 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),Z6058,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u120 Z3310 120),Z6832,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z998,Z4687,Z998,Z998⟩,⟨(R u80 Z1642 80),Z5403,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2532 49),(R Z6230 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3569,Z7020,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3652,(R Z7136 u64 64),(R u65 Z29 65)⟩,⟨Z1030,(R (R Z4771 u72 72) u79 79),Z1030,Z1030⟩,⟨(R u106 Z1755 106),Z5442,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2603 113),(R Z6292 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3876,Z7390,Z247⟩,⟨(R u24 Z1203 24),(R Z4870 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1974 u104 104),Z5598,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6544,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4210 u79 79),Z7720,(R u12 Z519 12)⟩,⟨Z1395,(R Z5197 u79 79),Z1395,Z1395⟩,⟨Z2238,Z5816,Z2238,Z2238⟩,⟨(R u60 Z3072 60),Z6721,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z905,Z4466,Z905,Z905⟩,⟨(R u93 Z1498 93),Z5317,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6102,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3375,(R Z6868 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z7209,(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),(R Z4793 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1831,Z5472,Z1831,Z1831⟩,⟨(R u120 Z2667 120),Z6388,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z296 u72 72),(R Z3990 u72 72),(R Z7530 u64 64),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5072 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5645,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2893,(R Z6606 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z573 12),Z4262,(R Z7758 u64 64),(R u12 Z573 12)⟩,⟨(R u60 Z1417 60),(R Z5221 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),Z5986,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,Z6753,Z3183,Z3183⟩⟩,⟨⟨Z936,Z4517,Z936,Z936⟩,⟨(R u93 Z1530 93),Z5342,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2477 80),Z6148,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3458,Z6907,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R (R Z7271 u64 64) u104 104),(R u65 Z116 65)⟩,⟨Z1139,(R Z4815 u72 72),Z1139,Z1139⟩,⟨(R u99 Z1853 99),Z5516,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2752,Z6428,Z2752,Z2752⟩⟩,⟨⟨Z357,(R Z4042 u72 72),(R Z7560 u64 64),Z357⟩,⟨Z1335,Z5105,Z1335,Z1335⟩,⟨(R u106 Z2172 106),Z5696,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2992 106),Z6638,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R (R Z7811 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R Z5245 u79 79),Z1440,Z1440⟩,⟨(R u109 Z2321 109),Z6022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,Z6801,Z3260,Z3260⟩⟩,⟨⟨Z985,Z4582,Z985,Z985⟩,⟨(R u29 Z1568 29),Z5368,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6192,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z6987,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z183,Z3820,Z7351,Z183⟩,⟨(R u24 Z1158 24),(R Z4839 u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,Z5549,Z1937,Z1937⟩,⟨Z2778,Z6508,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z460 12),Z4166,(R Z7689 u104 104),(R u12 Z460 12)⟩,⟨Z1368,Z5147,Z1368,Z1368⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨Z3045,Z6676,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4402,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1478 29),(R Z5272 u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2358 109),(R Z6070 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R Z6838 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1002 24),Z4706,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u80 Z1651 80),Z5411,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2552 113),Z6244,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,(R Z7045 u104 104),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3615,Z7066,(R u1 Z11 1)⟩,⟨(R u24 Z1007 24),(R Z4752 u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6264 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3854,(R Z7361 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨Z1186,(R Z4848 u72 72),Z1186,Z1186⟩,⟨Z1947,Z5558,Z1947,Z1947⟩,⟨Z2802,Z6518,Z2802,Z2802⟩⟩,⟨⟨(R u106 Z492 106),Z4187,(R Z7705 u104 104),(R u106 Z492 106)⟩,⟨Z1381,Z5156,Z1381,Z1381⟩,⟨(R Z2213 u35 35),Z5774,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R Z3050 u124 124),Z6690,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4419,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1487 93),(R Z5283 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),Z6080,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3333,Z6846,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R (R Z7151 u64 64) u104 104),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R (R Z4778 u72 72) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5453,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2614 113),Z6362,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3881,Z7495,Z263⟩,⟨(R u24 Z1212 24),(R Z4892 u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2019 103),Z5611,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2833 103),Z6554,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z554,(R Z4219 u79 79),(R Z7731 u64 64),Z554⟩,⟨Z1404,(R Z5206 u79 79),Z1404,Z1404⟩,⟨(R u12 Z2251 12),Z5954,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6730 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z921,Z4478,Z921,Z921⟩,⟨(R u29 Z1503 29),Z5326,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6118,Z2435,Z2435⟩,⟨Z3395,(R Z6877 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,Z7241,(R u65 Z69 65)⟩,⟨(R u24 Z1099 24),(R Z4800 u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1836,Z5494,Z1836,Z1836⟩,⟨(R u49 Z2694 49),(R Z6398 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z302,(R Z4002 u72 72),(R Z7543 u104 104),Z302⟩,⟨(R u93 Z1299 93),Z5086,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5662,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2933 113),(R Z6616 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4295,(R Z7798 u104 104),(R u12 Z581 12)⟩,⟨(R u60 Z1422 60),(R Z5226 u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2302 45),(R Z6000 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3208,Z6769,Z3208,Z3208⟩⟩,⟨⟨Z960,Z4531,Z960,Z960⟩,⟨(R u93 Z1535 93),Z5351,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z6158,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3465,(R Z6924 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3773,Z7285,(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1144 u88 88),(R Z4824 u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,Z5526,Z1864,Z1864⟩,⟨(R u120 Z2764 120),Z6438,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z366,(R Z4123 u79 79),(R Z7587 u64 64),Z366⟩,⟨Z1347,Z5114,Z1347,Z1347⟩,⟨(R u106 Z2177 106),Z5708,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3005 60),(R Z6650 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4366,(R Z7822 u64 64),(R Z695 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5252 u79 79),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2326 109),Z6034,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,Z6811,Z3294,Z3294⟩⟩,⟨⟨Z991,Z4603,Z991,Z991⟩,⟨(R u93 Z1590 93),Z5377,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6210,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,(R Z7000 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7099 u104 104),(R u65 Z20 65)⟩,⟨Z1017,(R Z4762 u72 72),Z1017,Z1017⟩,⟨(R Z1736 u42 42),Z5429,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2576 49),Z6276,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7375 u104 104),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R Z4854 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6528,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4195 u79 79),(R Z7710 u104 104),(R u106 Z504 106)⟩,⟨Z1385,Z5181,Z1385,Z1385⟩,⟨(R u99 Z2220 99),Z5782,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u60 Z3056 60),(R Z6700 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4430,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5302 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6088,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R Z6858 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7165,(R u1 Z41 1)⟩,⟨Z1042,(R Z4784 u72 72),Z1042,Z1042⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5459,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2628,Z6374,Z2628,Z2628⟩⟩,⟨⟨Z282,Z3886,(R Z7514 u104 104),Z282⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z4903 u72 72),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5619,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2877 120),Z6562,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4235 u79 79),(R Z7743 u104 104),(R (R Z561 u76 76) u79 79)⟩,⟨Z1409,(R Z5210 u79 79),Z1409,Z1409⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5962,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6740 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z926,Z4495,Z926,Z926⟩,⟨(R u29 Z1507 29),Z5330,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6130,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3437,Z6885,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,Z7251,(R u1 Z89 1)⟩,⟨(R u24 Z1111 24),(R Z4804 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1840 u35 35),Z5502,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2719 113),Z6410,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4013 u72 72),Z7547,(R Z323 u39 39)⟩,⟨Z1322,Z5092,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5670,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),(R Z6624 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4318,(R Z7803 u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u60 Z1426 60),(R Z5234 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6008,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),Z6777,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z970,Z4550,Z970,Z970⟩,⟨(R u29 Z1555 29),Z5357,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R Z6168 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R Z6951 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z7318,Z141⟩,⟨Z1148,(R Z4828 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z5532,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2771 120),(R Z6446 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z406,Z4138,(R Z7608 u104 104),Z406⟩,⟨Z1354,Z5126,Z1354,Z1354⟩,⟨(R u106 Z2182 106),Z5716,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3018,Z6658,Z3018,Z3018⟩⟩,⟨⟨Z722,Z4378,Z7833,Z722⟩,⟨(R u29 Z1469 29),(R Z5258 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z6048,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3304 120),(R Z6817 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u24 Z995 24),Z4619,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1606,Z5385,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z6218,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3564,Z7016,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7121,(R u65 Z25 65)⟩,⟨Z1024,(R (R Z4768 u72 72) u79 79),Z1024,Z1024⟩,⟨Z1751,Z5437,Z1751,Z1751⟩,⟨(R u49 Z2588 49),Z6286,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R Z7382 u64 64),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R Z4863 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z5588,Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R Z6538 u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4203 u79 79),Z7715,(R u12 Z513 12)⟩,⟨Z1392,(R Z5194 u79 79),Z1392,Z1392⟩,⟨(R u99 Z2230 99),Z5806,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u60 Z3066 60),Z6713,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R u93 Z1495 93),Z5313,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6096,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z7187 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R Z4788 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5467,Z1818,Z1818⟩,⟨(R u120 Z2660 120),Z6382,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z293,(R (R Z3983 u72 72) u79 79),Z7520,Z293⟩,⟨Z1254,(R Z5067 u79 79),Z1254,Z1254⟩,⟨Z2048,Z5638,Z2048,Z2048⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6601 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4251 u79 79),Z7749,(R u12 Z567 12)⟩,⟨Z1413,(R Z5216 u79 79),Z1413,Z1413⟩,⟨Z2273,Z5976,Z2273,Z2273⟩,⟨(R Z3180 u64 64),Z6748,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z932,Z4511,Z932,Z932⟩,⟨(R u93 Z1527 93),Z5338,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2471 80),Z6142,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3454,(R Z6900 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R Z7265 u104 104),(R u1 Z100 1)⟩,⟨Z1128,(R Z4812 u72 72),Z1128,Z1128⟩,⟨(R u99 Z1847 99),Z5511,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2742,Z6422,Z2742,Z2742⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4027 u72 72),Z7552,(R (R Z347 u72 72) u79 79)⟩,⟨Z1329,Z5100,Z1329,Z1329⟩,⟨(R u106 Z2166 106),Z5678,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2989 106),Z6632,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4327,(R Z7808 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1431 60),(R Z5238 u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),Z6016,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R Z6798 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z981,Z4567,Z981,Z981⟩,⟨(R u29 Z1565 29),Z5363,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6182,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,(R Z6984 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3813,Z7343,(R u12 Z161 12)⟩,⟨(R u24 Z1154 24),(R Z4836 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,Z5542,Z1924,Z1924⟩,⟨(R u120 Z2775 120),(R Z6502 u104 104),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4150,Z7618,(R u65 Z447 65)⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨(R u106 Z2186 106),Z5741,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3042,(R Z6670 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R Z748 u16 16),Z4386,Z7844,(R Z748 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5267 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),Z6060,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3313 u124 124),Z6833,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z999,Z4691,Z999,Z999⟩,⟨(R u80 Z1644 80),Z5406,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2549 113),(R Z6232 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,Z7024,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,(R Z7145 u104 104),(R u65 Z31 65)⟩,⟨Z1031,(R (R Z4772 u72 72) u79 79),Z1031,Z1031⟩,⟨(R u106 Z1756 106),Z5444,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6350,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z255,Z3877,(R Z7397 u64 64),Z255⟩,⟨(R u24 Z1204 24),(R Z4871 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1975,Z5599,Z1975,Z1975⟩,⟨(R u103 Z2827 103),Z6546,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4211 u79 79),Z7721,(R u12 Z520 12)⟩,⟨Z1396,(R Z5198 u79 79),Z1396,Z1396⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6723 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z906,Z4467,Z906,Z906⟩,⟨(R u93 Z1499 93),Z5318,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z6106,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3382,Z6869,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R Z7214 u64 64),(R u65 Z65 65)⟩,⟨Z1091,(R Z4794 u72 72),Z1091,Z1091⟩,⟨Z1832,Z5475,Z1832,Z1832⟩,⟨(R u120 Z2673 120),Z6390,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3991 u72 72),(R Z7539 u104 104),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),Z5073,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5646,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R Z6608 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z574 12),Z4266,Z7761,(R u12 Z574 12)⟩,⟨Z1418,(R Z5222 u79 79),Z1418,Z1418⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,(R Z6756 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z941,Z4518,Z941,Z941⟩,⟨(R u93 Z1531 93),Z5343,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),Z6150,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3460,(R Z6909 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7272,(R u65 Z117 65)⟩,⟨Z1140,(R Z4816 u72 72),Z1140,Z1140⟩,⟨(R u99 Z1854 99),Z5519,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2754,Z6430,Z2754,Z2754⟩⟩,⟨⟨(R u24 Z359 24),(R Z4043 u72 72),(R Z7565 u64 64),(R u24 Z359 24)⟩,⟨Z1337,Z5106,Z1337,Z1337⟩,⟨(R u106 Z2173 106),Z5697,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2994 u124 124),Z6640,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z671,Z4346,(R (R Z7814 u64 64) u104 104),Z671⟩,⟨Z1441,(R Z5246 u79 79),Z1441,Z1441⟩,⟨(R u109 Z2322 109),Z6024,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,Z6803,Z3261,Z3261⟩⟩,⟨⟨Z986,Z4583,Z986,Z986⟩,⟨(R u29 Z1569 29),Z5371,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6194,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3515,Z6989,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3821,(R Z7352 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨Z1160,(R Z4840 u72 72),Z1160,Z1160⟩,⟨Z1940,Z5550,Z1940,Z1940⟩,⟨Z2779,Z6510,Z2779,Z2779⟩⟩,⟨⟨Z465,Z4167,Z7690,Z465⟩,⟨Z1369,Z5148,Z1369,Z1369⟩,⟨Z2199,Z5755,Z2199,Z2199⟩,⟨(R Z3046 u124 124),Z6680,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4403,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1483 29),(R Z5275 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),(R Z6072 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,(R Z6840 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z1003,Z4707,Z1003,Z1003⟩,⟨(R Z1654 u88 88),Z5417,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),Z6252,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,Z7047,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40045 ok40045)
