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
private def s13468 : Store4 := (node (node (node (node (node (lf 57349) (lf 93696104730989123407855638) (lf 14093884496544365527102) (lf 100062001020958)) (node (lf 9346855575561) (lf 11953940559313576148996) (lf 3424599) (lf 1144008871808598060)) (node (lf 8412490009117514285188) (lf 1585320401457348696) (lf 10939367454) (lf 140754333827084)) (node (lf 7315234829) (lf 1648378493627318318) (lf 95660598870032) (lf 1130538762238869612))) (node (node (lf 2483134469) (lf 466999) (lf 3178761) (lf 6715389554328785485864)) (node (lf 1237015) (lf 12249124496039062568972) (lf 3342691) (lf 9371765743541136310324)) (node (lf 8486285992611741450374) (lf 7852597349) (lf 819749701120606252) (lf 1130522263792844822)) (node (lf 7449468967) (lf 16980549813) (lf 963865983540641808) (lf 7969669054559328321544))) (node (node (lf 2617319431) (lf 1564851) (lf 3227941) (lf 819747495990444072)) (node (lf 5973155863) (lf 12617996333166656897046) (lf 3375485) (lf 9372080996614564446262)) (node (lf 57728185999397) (lf 1892455) (lf 98966986031156) (lf 137999850258470)) (node (lf 3020234769) (lf 1144050111280365750) (lf 138546787385360) (lf 972878680487821326))) (node (node (lf 92368171745412) (lf 8523341855) (lf 3424567) (lf 7895990184446622285868)) (node (lf 417827) (lf 778333) (lf 100066497314832) (lf 1130484879457419272)) (node (lf 8560118005452542083208) (lf 128108541542568) (lf 6443073571) (lf 1130537660042870852)) (node (lf 134702322573477) (lf 2072827) (lf 1135001672419213342) (lf 1153051257985663012)))) (node (node (node (lf 1204357) (lf 135802102669479) (lf 1153061709118619838) (lf 138546787188766)) (node (lf 1224988445433233416) (lf 1761415) (lf 3539291) (lf 7896026214343152943150)) (node (lf 30239724216359) (lf 193520556818520) (lf 138549404860446) (lf 138004279394318)) (node (lf 130303739125901) (lf 2105577) (lf 6442696720) (lf 17181925486))) (node (node (lf 9463472261) (lf 466985) (lf 3457297) (lf 6641611585233067819048)) (node (lf 5838921751) (lf 16443400341) (lf 3244397) (lf 963869282746941492)) (node (lf 2751782949) (lf 7852564549) (lf 819750800632234030) (lf 140754333909014)) (node (lf 61026049810471) (lf 8523800691) (lf 98962489376784) (lf 7969822176946659196936))) (node (node (lf 10134560903) (lf 2056371) (lf 3227943) (lf 1134999473396187176)) (node (lf 1261056277933637640) (lf 14564384919) (lf 3473789) (lf 139646433230920)) (node (lf 57728185999369) (lf 7449927719) (lf 100066497495094) (lf 1130511270958104632)) (node (lf 92487031301390908245950482) (lf 7986913385) (lf 783718697226534942) (lf 1108015258624950286))) (node (node (lf 1006739467) (lf 12819292335) (lf 3350935) (lf 810742497369554988)) (node (lf 1466531) (lf 104576584825608356753915930) (lf 138546787147792) (lf 1130504670667014152)) (node (lf 3154485291) (lf 137454793089194) (lf 139646433067075) (lf 1130533263338471512)) (node (lf 134702591025301) (lf 2072701) (lf 95662612267038) (lf 9076861025044543668262)))) (node (node (node (lf 1335431) (lf 9076626847213796245654) (lf 17249067261) (lf 139646433067038)) (node (lf 945853788350218387) (lf 57729259970569) (lf 3440993) (lf 95663954690094)) (node (lf 100617059377319) (lf 1892581) (lf 783718705078321192) (lf 1130493676355878932)) (node (lf 129753983303820) (lf 16443662547) (lf 819747494782369808) (lf 630578715562180616))) (node (node (lf 10000375941) (lf 12416622761) (lf 3359007) (lf 7895990182247599030312)) (node (lf 117657878806662) (lf 16443285653) (lf 3285391) (lf 963870381587398710)) (node (lf 2751782921) (lf 15638241477) (lf 95668451147822) (lf 1130531060825522212)) (node (lf 104465350082726) (lf 7986667575) (lf 1144014369366392848) (lf 1153040260990173192))) (node (node (lf 1237127) (lf 8389107765) (lf 3178801) (lf 1134999473396219944)) (node (lf 1212556) (lf 1777753) (lf 3408255) (lf 138546787385420)) (node (lf 101716168335497) (lf 2023655) (lf 1135007172595253302) (lf 138001058218040)) (node (lf 12282388627) (lf 7986683961) (lf 1134999473395925022) (lf 1153011674626949142))) (node (node (lf 42334217707533) (lf 2105535) (lf 3375433) (lf 9371765739143089799212)) (node (lf 99517413531813) (lf 8389402717) (lf 92363473354782) (lf 1130533257969762312)) (node (lf 11745452171) (lf 68726792233005) (lf 138549404860512) (lf 140754334449752)) (node (lf 1098979476296204436) (lf 114852565098911132447113276) (lf 1144009971319816222) (lf 9076861052532334362712)))) (node (node (node (lf 1089541) (lf 3825655861) (lf 3219847) (lf 138546787385374)) (node (lf 1220755) (lf 1477237858288345096) (lf 3195235) (lf 1135002771931267118)) (node (lf 127005875314855) (lf 1990819) (lf 92365419733032) (lf 1130537656821645332)) (node (lf 3154468903) (lf 8389566517) (lf 1144006672784883728) (lf 1044909887320080392))) (node (node (lf 13221798021) (lf 1007679) (lf 3490079) (lf 6715425583125804515368)) (node (lf 1543675913) (lf 134154513055892) (lf 3424633) (lf 9298122883533751631926)) (node (lf 57727112241161) (lf 15906676901) (lf 1144009973803499566) (lf 1130511269750145062)) (node (lf 104465350082726) (lf 140204310323415) (lf 139646433067024) (lf 747680004065902606))) (node (node (lf 4899282953) (lf 4228309023) (lf 3391797) (lf 9371909852132142661672)) (node (lf 10551960982613777399822) (lf 6510288969) (lf 10938990608) (lf 9372081014206750490710)) (node (lf 128105521160357) (lf 7047258185) (lf 10939531336) (lf 1130522266879852612)) (node (lf 64325255864341) (lf 1693418338862694456) (lf 819749693805658142) (lf 9076770944255903072278))) (node (node (lf 17043571204107) (lf 614467) (lf 3391821) (lf 963864884700430380)) (node (lf 99517413499013) (lf 6510338079) (lf 98966985670686) (lf 140754333794312)) (node (lf 3020251173) (lf 16980484325) (lf 1144052854756982908) (lf 1130538761970434152)) (node (lf 65424767508503) (lf 139105000128748) (lf 1135006070465789982) (lf 9076897092324469669996))))) (node (node (node (node (lf 90117) (lf 101717107957927) (lf 115457101795695841518534718) (lf 1135007169977434142)) (node (lf 1140973581) (lf 11953940561512599404548) (lf 3539287) (lf 7896017207143898185774)) (node (lf 8412526037914533249156) (lf 1585320401457348696) (lf 5100822558) (lf 137999849668622)) (node (lf 59926403915789) (lf 17248919785) (lf 100059182252048) (lf 140754334613612))) (node (node (lf 4630618117) (lf 3825639465) (lf 3211529) (lf 7895981175048344272936)) (node (lf 2080563219) (lf 12249124504285601103884) (lf 3178857) (lf 98962489540660)) (node (lf 8486322021408760414342) (lf 7047258181) (lf 1135001675037114412) (lf 1130531059885998102)) (node (lf 4228243471) (lf 16443547829) (lf 95663954444304) (lf 1153011673687425032))) (node (node (lf 1543626759) (lf 1564843) (lf 3309861) (lf 819747497601056808)) (node (lf 5973155849) (lf 103367511432038939215151126) (lf 3391869) (lf 6443073608)) (node (lf 3825541129) (lf 7449944167) (lf 98962489499700) (lf 1130537658029604902)) (node (lf 1369119578441187344) (lf 1144050111280234678) (lf 139646433230864) (lf 1044936275599491086))) (node (node (lf 92368171745412) (lf 1564855) (lf 3359035) (lf 783720899605282860)) (node (lf 1351843) (lf 761939) (lf 5100822544) (lf 1130485978969063432)) (node (lf 1044936279962468488) (lf 7449976939) (lf 6443073603) (lf 1130538759554515012)) (node (lf 134702322573461) (lf 2089211) (lf 1144008871808172062) (lf 8560118003799113007142)))) (node (node (node (lf 1335429) (lf 7010591510958326464662) (lf 140754603163838) (lf 117653516156958)) (node (lf 1543675923) (lf 15436791942) (lf 3318163) (lf 819750796135940142)) (node (lf 88859811084653856798556166) (lf 193520556802136) (lf 138546787147806) (lf 16845225998)) (node (lf 130303739076749) (lf 1990771) (lf 138546786844688) (lf 1130538762775740532))) (node (node (lf 10000343173) (lf 12416639157) (lf 3375385) (lf 6715398561528040243240)) (node (lf 47832447049751) (lf 16443449541) (lf 3309933) (lf 9371909858729212428340)) (node (lf 31338833174565) (lf 7852564517) (lf 95668450983982) (lf 1130494776941264932)) (node (lf 61026049810447) (lf 8523800663) (lf 1144013269854748688) (lf 8560117987306438590472))) (node (node (lf 11208302727) (lf 2056363) (lf 3309863) (lf 1144006672785145896)) (node (lf 1261056277933621256) (lf 135804250415255) (lf 3506557) (lf 117654187327564)) (node (lf 101716168335525) (lf 16577798375) (lf 963870381587218467) (lf 1130522266074546232)) (node (lf 12282405043) (lf 7986913337) (lf 92364077334558) (lf 1153040261795479572))) (node (node (lf 11476770955) (lf 17114325175) (lf 3547567) (lf 9371756731943835041836)) (node (lf 29140078370853) (lf 2056403) (lf 139648916504592) (lf 1130511267736879112)) (node (lf 11745468587) (lf 1941613) (lf 117654187327555) (lf 138003205701720)) (node (lf 828761849185206420) (lf 14020088513050675347516) (lf 963865983540641822) (lf 8560262128882793775160)))) (node (node (node (lf 1204363) (lf 9076653869361651826838) (lf 2105599) (lf 117654187327518)) (node (lf 1220629) (lf 57730333745161) (lf 3473761) (lf 963865984212058158)) (node (lf 96218610196615) (lf 1876131) (lf 819747502097350696) (lf 1130504671472320532)) (node (lf 1062944631225090188) (lf 16443662515) (lf 92363808899088) (lf 7969624018563054534664))) (node (node (lf 11074117765) (lf 101717040857256) (lf 3408159) (lf 783718700582027304)) (node (lf 117659959222418) (lf 134154915823812) (lf 3342703) (lf 100062001201206)) (node (lf 7046766631) (lf 15638241445) (lf 95663954616366) (lf 1130537657895387172)) (node (lf 11745444006) (lf 69826975031351) (lf 6443040784) (lf 9076861008551869251592))) (node (node (lf 1368199) (lf 8389107757) (lf 3211569) (lf 1144006672785178664)) (node (lf 10551816850382935736334) (lf 6510288983) (lf 3441023) (lf 1144052852273938508)) (node (lf 128105521160359) (lf 16577781927) (lf 1135007169977540662) (lf 1130537659237564472)) (node (lf 8929043885775664726162) (lf 7852597337) (lf 1144006672784883742) (lf 9076545764274534137878))) (node (node (lf 11610988683) (lf 2105529) (lf 3424585) (lf 94564443029548)) (node (lf 95119098552453) (lf 8389369933) (lf 94568939094046) (lf 137997836992520)) (node (lf 15772016811) (lf 13429720636300764741676) (lf 138546787385411) (lf 1130533264412213352)) (node (lf 1499191) (lf 1153060609606975724) (lf 98961147199518) (lf 1153056759033544792)))) (node (node (node (lf 872488965) (lf 3825655861) (lf 3293443) (lf 139646433230878)) (node (lf 12147925125) (lf 59928551661581) (lf 3228003) (lf 1144009971320225838)) (node (lf 100617059360903) (lf 1089999768121016482) (lf 1144006675268616232) (lf 140754333892628)) (node (lf 3154468879) (lf 16980549875) (lf 963864884028997648) (lf 1062924286097997832))) (node (node (lf 1105927) (lf 417835) (lf 3522847) (lf 7896017203845363302440)) (node (lf 5972877333) (lf 134154915709076) (lf 3449251) (lf 9371909859828724056118)) (node (lf 3825541157) (lf 16443547845) (lf 819754099167117364) (lf 1130522264866586662)) (node (lf 3154485289) (lf 140204310323383) (lf 117654187327504) (lf 828744798566531086))) (node (node (lf 79791760605864921497911300) (lf 8523341879) (lf 3506485) (lf 1134999473396383784)) (node (lf 86441664369572064459407374) (lf 794713) (lf 4496539664) (lf 1144052852273938528)) (node (lf 128105521160329) (lf 7047028777) (lf 6443040835) (lf 1130531062973005892)) (node (lf 64324987297813) (lf 1693417238545760312) (lf 94563100622878) (lf 9076861016248450646038))) (node (node (lf 17043571204103) (lf 680003) (lf 3457357) (lf 9298122878036193493036)) (node (lf 125906229502117) (lf 8523604055) (lf 98960543219742) (lf 1130522263121756172)) (node (lf 7315234859) (lf 15906676909) (lf 1144052852273938499) (lf 140754334580840)) (node (lf 65424633159703) (lf 2089087) (lf 1144013269854748702) (lf 1153056760375722092))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105015777091751) (lf 140754603163894) (lf 1144014369366392862)) (node (lf 1140973577) (lf 15302434948) (lf 3359067) (lf 810743596881182766)) (node (lf 8412526040113556504708) (lf 1585320401457348696) (lf 10939531294) (lf 138001057775630)) (node (lf 90673421238057828838834188) (lf 1941737) (lf 5100519440) (lf 138005084799086))) (node (node (lf 4630683653) (lf 3825639465) (lf 3293449) (lf 774711501327269928)) (node (lf 3691241495) (lf 1761491) (lf 3211625) (lf 98962489573428)) (node (lf 8486322024707295297670) (lf 7047258149) (lf 1144008874291871788) (lf 137998776516630)) (node (lf 7449468943) (lf 1135041812513980596) (lf 1144009971319816208) (lf 6789149491433807593480))) (node (node (lf 2617368583) (lf 2056383) (lf 3162407) (lf 92364077596712)) (node (lf 1261038683465875464) (lf 14564384979) (lf 3416479) (lf 117654187327560)) (node (lf 7046897705) (lf 7047274535) (lf 1135006073083625524) (lf 1130538757541249062)) (node (lf 1466419) (lf 1144050110474928310) (lf 1144052852273938448) (lf 140749836845070))) (node (node (lf 11275411590) (lf 1564847) (lf 3391803) (lf 9371729710346070769708)) (node (lf 1368227) (lf 761931) (lf 10939531280) (lf 1130493675550572552)) (node (lf 1044936279962452104) (lf 7449960491) (lf 138549404860492) (lf 140754334285892)) (node (lf 101716973625493) (lf 2056435) (lf 810743593928343582) (lf 1153022670817132582)))) (node (node (node (lf 1138823) (lf 9076653869361651925158) (lf 140204511772862) (lf 6443073566)) (node (lf 10134659219) (lf 57730333745221) (lf 3375457) (lf 9371765740242601426990)) (node (lf 88859811120682653817520134) (lf 876645) (lf 139648916504606) (lf 138005084798990)) (node (lf 95119165653132) (lf 7986913395) (lf 139646432690192) (lf 140754334679156))) (node (node (lf 11074084997) (lf 101717107974313) (lf 3424537) (lf 783718698971414568)) (node (lf 118209782145171) (lf 14564237461) (lf 3162479) (lf 1144013269855109172)) (node (lf 57727112241189) (lf 6778560549) (lf 963865983540641827) (lf 1130504672546062372)) (node (lf 61026049777679) (lf 8523800631) (lf 963870381587218448) (lf 1153022668803866632))) (node (node (lf 1122439) (lf 137451705614506) (lf 3326247) (lf 963862685006004264)) (node (lf 253979) (lf 16577650839) (lf 3359103) (lf 1135024762163740748)) (node (lf 92919941079177) (lf 1908967) (lf 100066497658934) (lf 1130531062167699512)) (node (lf 12148170899) (lf 7986815065) (lf 963862685005709342) (lf 9076861015148939018260))) (node (node (lf 11409653899) (lf 17114325167) (lf 3195205) (lf 7896026213243641315372)) (node (lf 88255274378863047984037892) (lf 2048210) (lf 139646432993296) (lf 1130522262853320712)) (node (lf 11611234443) (lf 68726792478765) (lf 1135024762163740739) (lf 1130537661385048152)) (node (lf 1098979476296319140) (lf 14020088513050675216444) (lf 95663954444318) (lf 9076861034940148318264)))) (node (node (node (lf 1335443) (lf 9076653868811560468630) (lf 2105597) (lf 1135024762163740702)) (node (lf 3556941829) (lf 1477229061188648968) (lf 3490145) (lf 9298122879135705120814)) (node (lf 127005338443943) (lf 1990887) (lf 92369916100648) (lf 1130522263658627092)) (node (lf 129753983254668) (lf 16577880275) (lf 963862685005709328) (lf 882780298318823432))) (node (node (lf 13221601413) (lf 516157) (lf 3440927) (lf 9297942731852075089960)) (node (lf 963870385950048390) (lf 118761350267028) (lf 3482023) (lf 1144014369366573110)) (node (lf 31338833174537) (lf 16443613413) (lf 1135002774548742190) (lf 140754334023716)) (node (lf 12752117930) (lf 140204310421719) (lf 117653516156944) (lf 972854491231666188))) (node (node (lf 2751602697) (lf 1564735) (lf 3244337) (lf 963862685677174824)) (node (lf 10551960965571011592206) (lf 6510288983) (lf 3506559) (lf 1135024762163822678)) (node (lf 128104447402121) (lf 1892519) (lf 1144014371850010678) (lf 1130538758749208632)) (node (lf 31339638464533) (lf 7852597305) (lf 783720896249823262) (lf 9076626829067826954262))) (node (node (lf 11610988677) (lf 17181425848) (lf 3457353) (lf 94564443062316)) (node (lf 125905692598437) (lf 6510338135) (lf 94562496643102) (lf 1130537656016338952)) (node (lf 8633859947400709554314) (lf 16980484331) (lf 139648916504672) (lf 138004279443560)) (node (lf 31339772698647) (lf 140754468946164) (lf 963869282075574302) (lf 9076861061328427384936)))) (node (node (node (lf 2483101701) (lf 3825655849) (lf 3416479) (lf 1144052852273938462)) (node (lf 1220741) (lf 12249124504285601153092) (lf 3260771) (lf 9372080992216517935150)) (node (lf 127005875364007) (lf 1876069) (lf 783720904101576748) (lf 1130504671606538262)) (node (lf 4228243495) (lf 16443662517) (lf 94564442800144) (lf 74774172778504))) (node (node (lf 1006706695) (lf 417819) (lf 3178789) (lf 810740298346299432)) (node (lf 3825393673) (lf 1761367) (lf 3187075) (lf 1135007169977778230)) (node (lf 2751766537) (lf 16443547813) (lf 98966985867316) (lf 1130531060959739942)) (node (lf 3154485265) (lf 140204310192311) (lf 1135024762163740688) (lf 140747554865166))) (node (node (lf 92368171745412) (lf 4228243487) (lf 3359031) (lf 1144006672785342504)) (node (lf 303139) (lf 729161) (lf 94568939094032) (lf 1130480481410842632)) (node (lf 1044936279962468516) (lf 13282128667113555558440) (lf 139646433034307) (lf 1130533261996294212)) (node (lf 93091568025198314593337380) (lf 1024123) (lf 963864884028997662) (lf 1153056754604359702))) (node (node (lf 25840603766799) (lf 1613893) (lf 3359063) (lf 9371909854331165917228)) (node (lf 6641602578041397330052) (lf 6376054815) (lf 100060054863902) (lf 1130531059214909452)) (node (lf 3020201997) (lf 16980484269) (lf 92361661333520) (lf 138004547879020)) (node (lf 93694038668630720082395158) (lf 14093884496544902529086) (lf 100060658843678) (lf 93694038668630720082395158))))) (node (node (node (node (lf 1106053) (lf 101717107859607) (lf 1153061709118619838) (lf 6443040798)) (node (lf 1140957193) (lf 1892567) (lf 3391835) (lf 9371756733043346669614)) (node (lf 1368103) (lf 193520556818524) (lf 6442999838) (lf 138003205521422)) (node (lf 95119232770189) (lf 2105581) (lf 117653515780112) (lf 138005219033198))) (node (node (lf 4630814725) (lf 466997) (lf 3244303) (lf 9371720700947792756776)) (node (lf 5838725143) (lf 14430134419) (lf 3309929) (lf 1144013269854945332)) (node (lf 1384489) (lf 7315693637) (lf 810743601377476654) (lf 1130537656955863062)) (node (lf 25841409253391) (lf 2023543) (lf 963869282075574288) (lf 8560036922513145774088))) (node (node (lf 2617434119) (lf 1466539) (lf 3211559) (lf 92365419773992)) (node (lf 1261056277933637652) (lf 16577667287) (lf 3441021) (lf 138546787385416)) (node (lf 7046766601) (lf 7986864231) (lf 1144013272338382900) (lf 140754334040102)) (node (lf 3691421747) (lf 9372058511608756486326) (lf 774711497837576222) (lf 1044953867785797646))) (node (node (lf 11275411588) (lf 2089151) (lf 3522875) (lf 7896017206044386557996)) (node (lf 1400995) (lf 778267) (lf 6442999824) (lf 1130494775062216712)) (node (lf 1400875) (lf 15906726059) (lf 138546787221571) (lf 1130531064315183192)) (node (lf 134702591025317) (lf 2056427) (lf 819750793317302302) (lf 972868786359828518)))) (node (node (node (lf 1204359) (lf 9076653869361651925142) (lf 17249067261) (lf 138546787221534)) (node (lf 12013707411) (lf 48933166948361) (lf 3408225) (lf 95663954657326)) (node (lf 88859811120685952352403462) (lf 106994141370981130044981282) (lf 139646432993310) (lf 17181925390)) (node (lf 129753983303844) (lf 16577896691) (lf 783718697226534928) (lf 140754334695542))) (node (node (lf 13221568645) (lf 12416639145) (lf 3490073) (lf 783718699239850024)) (node (lf 100065692762246) (lf 16443449493) (lf 3211631) (lf 100062001168438)) (node (lf 3825541159) (lf 16443580645) (lf 95663954444323) (lf 1130522264732368932)) (node (lf 104465350082726) (lf 7986798679) (lf 100062001020944) (lf 8560262102494514708488))) (node (node (lf 11208417415) (lf 4094074925) (lf 3457325) (lf 92365419806760)) (node (lf 1220749) (lf 1108004270019068054) (lf 3383707) (lf 1144031961552699468)) (node (lf 128104447402149) (lf 15638257831) (lf 100062001127478) (lf 1130533261190987832)) (node (lf 16308936883) (lf 7986815033) (lf 92365419511838) (lf 9076536757075279380502))) (node (node (lf 1155085) (lf 1564857) (lf 3293509) (lf 819749696624312364)) (node (lf 88255274414891845003001860) (lf 6510321741) (lf 92369915805726) (lf 1130531058946473992)) (node (lf 15772000427) (lf 68726792429613) (lf 1144031961552699459) (lf 1130538760896692312)) (node (lf 1098979476296319124) (lf 14020088513050138345532) (lf 1135002771930857502) (lf 9076861041537218084932)))) (node (node (node (lf 729663413244969092) (lf 1515577) (lf 3195139) (lf 1144031961552699422)) (node (lf 12147925139) (lf 12101532535098123517960) (lf 3514795) (lf 9371909855430677545006)) (node (lf 100616656707719) (lf 1892515) (lf 92369916264488) (lf 1130531059751780372)) (node (lf 1433647) (lf 2007157) (lf 92365419511824) (lf 972852292208410632))) (node (node (lf 11074183301) (lf 499739) (lf 3473695) (lf 9371729708147047514152)) (node (lf 117659959222406) (lf 134154915823764) (lf 3252619) (lf 963870382258569270)) (node (lf 57728185999399) (lf 15906676933) (lf 1135002771931029550) (lf 1130504672680280102)) (node (lf 12752117926) (lf 140204310421687) (lf 6443073552) (lf 9076861010750892507148))) (node (node (lf 4899086345) (lf 4228309039) (lf 3277107) (lf 9298122875837170237480)) (node (lf 10551960982613777399830) (lf 729175) (lf 3539327) (lf 1144031961552781398)) (node (lf 101716168319113) (lf 1908841) (lf 5100863555) (lf 140754334187576)) (node (lf 64325255864357) (lf 7047159865) (lf 810742494416699422) (lf 1153022669743390742))) (node (node (lf 94567463469188) (lf 565315) (lf 3375437) (lf 1144008871808434220)) (node (lf 125906229469349) (lf 8523620447) (lf 95668450738206) (lf 1130538755527983112)) (node (lf 1417261) (lf 15906726061) (lf 139646433230915) (lf 1130537662458789992)) (node (lf 65424767508519) (lf 140754468946156) (lf 98962489376798) (lf 1108015258624966764)))) (node (node (node (lf 4630585349) (lf 3825655849) (lf 3449251) (lf 6641602578033813061672)) (node (lf 1482901) (lf 12249052438445024641036) (lf 3309923) (lf 819754094670823476)) (node (lf 6715398561535624495238) (lf 7315726437) (lf 810742501865848876) (lf 1130511268676403222)) (node (lf 3154436111) (lf 16980549861) (lf 1144008871808172048) (lf 6789077433839769534472))) (node (node (lf 1543577607) (lf 94905178124558540946620442) (lf 3195173) (lf 9371756729744811786280)) (node (lf 5972877321) (lf 12618104422856315822162) (lf 3219847) (lf 1144014369366736950)) (node (lf 7046766629) (lf 15369543845) (lf 963869282075697204) (lf 1130533259983028262)) (node (lf 3154452497) (lf 1144050111280365782) (lf 1144031961552699408) (lf 140748628738062))) (node (node (lf 9195012228) (lf 8523341871) (lf 3408183) (lf 9372080988917983051816)) (node (lf 319523) (lf 1777878) (lf 98966985670672) (lf 137997836206088)) (node (lf 1044928033423917192) (lf 15638257833) (lf 117653516156995) (lf 138001863524420)) (node (lf 93091568025198314593337364) (lf 1040507) (lf 94564442800158) (lf 9076861023945032040484))) (node (node (lf 9961448974183116652550) (lf 97926681079912863791333380) (lf 3408215) (lf 1135001672419639340)) (node (lf 8412526040113757855906) (lf 8523603999) (lf 4832387102) (lf 1130533258238197772)) (node (lf 7315234853) (lf 1135037413930598572) (lf 94560953024528) (lf 1130537662727225452)) (node (lf 93696104730989123407855654) (lf 14093884496544902398014) (lf 963870381587218462) (lf 93696104730989123407855654))))))
set_option maxRecDepth 524288 in
private def p13468 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa443f887ef006a0c44156880d02a10c36405815300321ecc3e4803d061a021402d430d8f921fdc3fd87f50686054c2108425095a129c186835c907b06b40c4480b80321ecc00e801f0fbe1fbc3e6c33f00691e061a4883c8657075c19580ee887f072c107415780b610fc085415382ae1e043fa80190f6604c40a1813d0fd21fb43ef8153006e05460a887da8f0300640a387b282430d54090415780321ecc0ab813d0fbd055e00c87b30f021fb40ab81310fd11e0600c81430f65055e09380190f66051c3fa833302a6040c3ed81e502a302e43e64019900e1edc03280190fda049c0ab815b02a21f7c3fa87e9064a008421e880109621f2200cc7fb10161fa402580190f021274162c2c505d9202e02687f510821edc0a288550f92011440548558ff61fd41a187f68ff70e243fd4021804205f4076484d86421fbc15587f8901701a4041849e88ab0ab43e64441867a040a02fc2a505d9006602f8019005e00b401487ef0fbe1edc426817d065a03b422087c908aa020c3fb81a50385017e205805e900f00a425b448b89161f1e40c84a506b9017e3ed87f1009a017c01580bb0f99133e19f810086cf009c1404189868a04e4085417583120d9c0ba44c584c609d225dc3050836123a186c30d097306941c0417580d605d2135c26b04990436023810c893f067c24f44b7809a017a25ac269100d00962508323004a12942368280896301140cf834502151286191835c893f01fc25b810a893b0d54145449b868a12e224bc31f10a912561f382ec891703743e342a387ba0a8a204c3e10811034e06680d281b3033406c43f187ba0fc2077c0dd01dd0a0e13b828281b7033406d40d7819a035a06ac0cd01a9043e06f810e8217037c08543fd87be0ff2201c3df08050ffe1ef83fe88d70f7440543ed87ba0fb21f7c3dd07dd10061ef8400887711ac21d4489892e1252217c497085d0016245800488f712d423d4475896a11d2214c4b5085111ce25d84728837131420d423f898a08fa23cc4c508f1115e267845688bb133c22e41c989620722187c4a1061d121e24f830e890b1274187446589360c3a174c48905d1115e24282e88837121c174423f88ca08fa0e4c4570391001620d8004905b038c416440587c61012161c3e305852036028880c82eb039c0ba412181ca0482082c0e30209040e071810281ff038c07f410181c6040208fc0e5023d0da61f3836887eb0f841fa43f387c20fca0e9c0e903a503f607180fc87f30f841fc42cd86a20b320a9c04f02a50e7e135839e824b014c092485b848e090c106485980d201fa25cc1330971215e0a8806484270b1c1094469866e00d2091c04b02a2048a226c469089921560a2835c821b04dc08642038406093225cc0df034212e2429c02f106d048e0728122821b037c1a2810c8007000c02d420781ca081a41ec0df1079204607282091021081e103881090a30c8c1a1835c909f021c02d412386a6048a413c2c9001d12fe02884be859b0144166828a86e70bdc4134063805e018a0c0c181064e0a6c1b94445888a070a259c381089a11a42594463899e118c11f484d824e0192425c0e510212126015805e908f12dc03f484582b60192421c02b00b91146014805c888b114422248418052017a086c1f5021900d601a828486e70d8c1b944bf869a2032140c2770501126625f8499061d20fe1a6836186620d82091c20902450d3e13b801f050105ce0b9824c82a70d3c0a9483d8342042a41dc27706520a021c7c38f06760c6a41cc1fb106110962458424906f0124031421386a201341454211842209041094835865e0d82418c0df106120ce016804d00c512de2248427896e109a418c345008e0432408c053102102de1368812816700a402e800d00ed003e05b800f016520be071803301f9113e25a844e905b0cfc082482b871e0e92414c38f06760e921e2c2690415023604680b08787027c0f7431587860c541e244d784ca2052233c4d7047e11ac23347198402134c230c4bb08c1130e073816d002d12f60e5824c887f2004210442380b610fc25f842288ab12dc22a44b986ba042c40084a288a312f4228441f8ea6075438c439586360f941ca82ec883b130c20e848f0609106620f84b884ff09dc13f40ed81ba03b2205c04900bd0fae1ee825107d50e461f2839105d910261d083f4873f0f8c1de84088737033412c80a501ad0b961cf839b06350a8e129837107dd0a8615082e505450b0e133840a80cf0b0c240843480cb019c0038064882f001420c8416904f0c1c200882586161232216c4bb0859208e16482de904309b4206415381ca081c0a981228f8f0c9407647c38396083205ac08d01691f063e187c7079e1f023e1c3d1079a1f0a206c3e30819207e0b5818c895b12f4256481d8e160bb240dc33f00720a12237c48b08dd206625f843e901b0b241454431901a10c240bc431099e123204cc09d0132005a40ac16b0369204e1f1840a824b03941aa8124895312dc25443f787c20fda236c4bf08d920461aa812288fb133c23e480f8ffe123a406c4cf0981120620f8480880f0f8c203480b873209441f6480982d606c2403c215048e06e2402c0e701d20932401c0f1031911662628458900312f422247ff898a130a3fec4cf0861133626a8439892e10e2185c4cf09990c2618582e10611) (q (ReplayFast.packedGroup 6 0xcf40f740d58ffa03523d6c1bd0d31190e32184cd04ea098c027837786ee06f41db46438c8609d23cfc7db09aa10e44324409882a10220d4c257061611740d484628c87099c131805c8a2f0d441e044cd84ce22521dbc68110fa1334438437784ba097c30d436984ce104c4094243848606f40df8624848718cc0e0866280cf0bf403341e1848e07840c7424184ca105413a411f85fe09840e5820d070603ee1d380a11109013e07d8265009d04260a1814702621f8a027c0fb04ce03ec137804e80bb1a6c34581c30bd9013e07d82430482145c07d826300ba047c437804f04c6042413883691112173c05287bc86d306fc2f683b70c65017607d82430482145c07d826300ba042634581bf0c8503e61bb83690635017607d82710f3e03ec13880f901f609c412081090bda087402a80a50fae01743d6479f9112173c32e87c90f7e07dc3e2451781e2225a261c26105fe220c200440787561ada07dc4d701f5087e10f865c8707072c105421f8b9e070c32141cd80ae0b7406440fb81f608ac10f81cd01f6087c13981bf0bda204c0e1869a843f08c411586330c86173c12b8407087213543f8865d04e6204a0e6c1bf0d1503ee07d851701e209d40e68165043e07ac06783830329087e07881cd043e05920e6c0f101ca012c44881cd1006091c2614517824203ea1ddc6e9028a1bba1dbc055043a02943cf40fb84ea03ec078815d01e221fc10fc38310c503ee10f81cb0416017407d863300aa08a437483b681f7087c0e5820d037e03ea1dbc1cb113503ee0e58881074e145c44485cf0f9219741f1886b07760edc1fe80fb10ee0cd40ca421f84ea019444e86330d1617b4209869b043e0eb43e480850f4a0e2409987aa913b06fc32188890b9e104c32e83ad0f912246078802b0052224244dc3fd10d922361a583c081570bf413082fb0156220a3f2c25f0fb503e610e87e480bb012402e80f91119226607c809b03d5073603a80cf00e607340f5489783d6033c4014895882609d2449c0a504012246401824703d5223e17f839a911b00ac0f5488b822a06ca43ec5df0476198a1fec87d049906a60d483fc911318cc03e85ce90e321c43374887848e06d2442c4551107133406b430d88aa0c3406b488187ce05bc12648718fe2177a11dc2ff10e107160e28462835308ec0d481fe81b3097406c486980fa0974434487f813e07aa43ec18706e521ee04b809b002d21e61cb83c290ef07b407d831a90eb1adc0538600839b073400b486b877621aa439c1cf049921c603e80d890df012c08f486d813e0342435c3b7063521a617e80d8880f01f4203486781e2218c0f544b181ee05921b9c0cf03d507261ef837282730d1409c4179849e05e206ac2fd01a9006e09f801a81c303840e4445585fe115217dc25b05f511460268450811b012404643f184a60fc20f1c1330961023e0f1808e899f00e4267449d80a61272416c0391059027604e80d088ab09841ff43c582220f1217dc2fb08a91bee37d82ec80cf019c06b486585fa029c06b4825860a20941ff420784d2081a431c24701e2063a3d9c7b303d9101e05280d284db09b420344c383d6025c261486181e20592047c08f02050626020818880c7012c0aa806290bf0b1c18a485d86460a3424d4855841e049224fc027065a03b2229c32303170d141ae410180660ce40c5810088470cb4013842301d9111617f80d882730c7c09c835c8243014c09041c385fe1fc4266839a8043008422981c2866f06842228780808b011424f402f866e00bc14247c985fe1f22427c0370571008609f8020909b0cdc14244ab83ee18e213fc4ab08de09fa229c81908a5211e17c884689670b1c107410b8966042a40ec1a11039122e09f848a81ab029c06a442985ee10a441283048853096c214484781b220f640b8304842304440d941b7822e08420d9c1b7048606ca151c2ef083a0a8a405c3a7080d1fee42d81b08ff3041c13281b0854f0bc42354091854e0242233c2cd093a0832200c26105fe1002201c3df075a071c23383fe8237044c08d823281b7100c26680da81ff0ce407f47f7847e117c0fe47f5867a0ce41fc442985ee10a21f8c37105e60fc20eec2f3054505e611d817903b90dde1bd837706351f6e17d87da8fe30bfc21b47ef820e07fa3f6c33b05091fa618584008fbf1ffc1f647db87560ffa3e4c26107fe133406c47c789a21ede3ff846a8f67091c0c744a187b21064269445587660ffa21bc25b08530eb41ff4421867a03fa1c9c4c708320f6a18ec03701f90c3605083a7041d081e08881ae83a710a421b4153806604020a8c24d02070e4c0e94021864a008200cc7f702a61fec3fa81510f6e0c3400c87df00370c941a187c70041006600c87f108aa006a00cc01b084220043fb815300321ecc08187e900821e02081c01b084a129c18687f70ff61fd41a1815309420d743f7831d06420f5c01c87f90fda079c0a58102807b052c103401b80321ecc00d803d0f91006e18680190f6605443db801b02a6213a22ac425094e0c343fb87fb0fea0d0c0a9835d09422132186c30d08aa1f6a186c1510f6e1fec3fa80190f660a4c3f8830d0fee20341aa87e90f9201040d68069108e20f222ac7fb0fea00643d982930fe20a443f780b908a90c3600c87b301021f220a8c7fb0fea00643d9830d0526) (ReplayFast.packedGroup 6 0x7963c0875f031720b401cc0390496162a03fc4d507ca0f8403f818b0082049c40d87810ebd062e022881b031612942368321069d062e1908127031505661f283e100ff079c234404580fe13540ac802d0dde1cf4093800380821dd438483490f0202142258045084a000a03fc4d502b200b4377873d0082049c0f2875b051e1d9c3ba81a10f0211242138709010a01fc03486fd0b22208c39145918172033c38b41e58b2213540ac873d005a1bbc09382eb066e20b40f3822d03ca209c15b459189aa056439e802d0dde049c3918337105a079405c87168b171f344268190866f0cfc19b80350df90cde3ba81770082021c19b42d388da0b4a26ac333005a058a199c0e306660f9c1f284d4896f0a441a744b187ce0e543b143c787aa1bd2167c3e707ca0f8c071831b067a125c25883c7058e0b3a258c3d50f150b3e1f283e305d60f041674497817a1c8a24ac68907561a32233c3e507c62232229c757079e1e3a016c02d096d0b2e16583be88070f3c1e6874a87fb0f9c1f280e3067e0c6a1d1c3a30e6e114c3a443a387ce038c1d1839507fa0f3c3b143fd90a20ede1e7878687671df4428875c87470ce419e83a3068a0f543a143a3892e0f543bf439d8e6e0f3c3a2439187ae0f343aa432186460c843b04061809600b40a680608707017c24e42d3803e0c9c14042c583ce0eda024c049108509fe14d802304fe060215dc04b10850a160528259102509c60e383b283e30bd4169830483c3097c097416f819e0ae20a9c25b0805047e028846680270bdc00983048213094c1f640d98fca1722058c07d01b1001e0038273071202c414284b102c60b7c152809f03e212541c880aa8163001c139838705be21b4152809f03e20e8c1ce80b1031e0a1c07c40b185be054c12482c4800f001c26b8271082a09cc1c4838708262184090810905b6188405880cf057616440f082eb07f9035640b83068163194408f40ab86aa0c6a003c273082609c404f886d082a0e2400480070b220a9424e80b103660e0c16d816306120354246848f06161ffc310858b02de02aa2c8c2b7056a0e8c01a411f8b22047c2cc46518ca21e5c04387b482df1f9c04287930f4103e618d816f01f11e4e31880a90c5507c60f882b88ca3020c042879280271fa424640098026002403b418f81c6063a15dc7b310360aea310c2f105de19422c7c05701910eee1be81ee82870eec0a181470e99063e073818e8b17163c2cc87e50b290dfe19c837e8aff21ec068411f823e15f20a2c58b0afd035606a8143028a1eba06ac7a9028e1faa055c0d5015617440ee85ca8b8f203c1f640ab8c42189c31180ab0b8d16462cc84290b2104be17b8824821304240978133028a1e92097c1090f4e04bc3d540d585f2211c182826104b2123406a86ba850b038c072816083e3206c0f8400b850a002c18d4817902e035a409c2f9107a035a135c3e3039609aa3f3c1a5033e1f9a401c35b07b5162e0ee858a852b0b6402b8294857f0bd415f41a784ba03340d347fb85ca0fd23e3c11d036507f63cf81c70f8e117a0d3c7fd08ba118c06981a703f9017602e88748fdf09643f1471984420322234c33d074910860528718813b01d404e423b84be08ea1f9c26908d103fe21080ff07e506a618581a905ce10da0ccc19903f90e561a883948fc710d4230879e8fb70b7406547d7911e10d423083ad0f3d1f1e0b4824f047d1f16179846a8f3f071c10c8892878b09843cf40fb84d2044413082ff078a03ec10640f581ea06523e0c37d082a0fda0d4c1c703511ef61d583d8876702a41d941a987be0eb40d444d3875a134a063c0a7018d0bf617e86d689a7096c10d81c7019a0bfc22a840309a6059c23087ef035d1eb6131822f04e913561a6831a887309a4088822f0f5a10e426a8455074e1fea3d6c22f04c20bfc06b80a10c87190c103471984b211740fe8107035d190e12383c48767096c1d9871905f502de20980b688d3221c1864431886211aa100c1c709a2134c22c84610832077c10080bb07b111163e387f088830cbc1d2440784ca09d21dbc033088100c6019803103d5003600684070d7d00361d683b10dad001e006800700ed090e20880b6843f0bfc13080d683df0e841fc41cf84c2111204bc1cb0135013e04b822b009d017605480a50c25013e04b82730462017402780b70f7905ce3ef8432812f025c0e583c300ba09940b980e701ca06c20b9c05d012e099402e81cb02e6013c1d1839d076e026e436809f02a5025e3d684cd009e190c02e8265012e03a40e78469043d025e266805d04ca05cc0f781ed0136025c07187c101ee090c0b880170227044c0d947c1809e1ef23d6c05d04ca221c3e0809f0f591f0602784cd0f7b190c10fc1c1043d1eb602e826502e61ef40f580e3073a0eda121c2430362045418d46438bbe19bc0e1868088d3221c0b981ed01ee0ede445831a82e70f9c0b9424387ca21ca02ec05d009e08c41214377854a11a415c405d80ba1054321405d8c86104c02e41538f7a054c0f5430d85fe0984186405d809e0edc02e83770f5a19fa1bbc1cb009e090c1bb81bd0bda1a6c348826105fe0774260830d8ffa0c2c18643778396013c33185df0d0201f408f87c9074e0eac107867910da033c0f5814f05921f0202ec37700b90ede12a8263076e06f402e47bd83d6))) (q (ReplayFast.packedGroup 6 0x1d9401787890f061c3c1b181ad021500e600087350006007c37c81230e8e04b419282cd0e520c843b883d301ee1e340f988310176111c38d846d05620d9c3b2401f859a1ca419080bf0ee1000e0018757003e119c3c783cb07a21e340808770803f1d5c00083e507c20f8c124877b00720f5422987710f1a055c1e04003803e0d5400186f90eae02f40618729101a1dc200fc24504920834166820a80070134060801f02b20bac080816f00c60554001416f87ca09141f18249041a082c1a582ca820300041f283e1049204020acc01f018200041f283e104920564080c10108810566233878f0eae0f2c3c6415786220404415401f8182084c00f40c18ee21d5c0ab80c10e51055e3b88757059a0f443c7413d824e000439a813d02521be415d8746829f099c2064021827e05f4010414384c6050a07ec26701f9052e17b8306829310441614143845610fa09cc2f1021104d6139816482670e5c098c1cb04560f0a090c41d07dd040615781ea81fb104413a40ed860611ec24940df85aa029c40940d58f6e123a05ac22b0989021e132880880ff05fc24f405b85f2096406a405985b60c12029c205040501460bf813b01d901161a8838e80731d5c1eb877a80470f54011876c800300e4000403b8ed20f5c3a7402d88060e443b7401f88a61dea001c8430571000600080030666014437740038666000401d802d0496091400f807f00061cf200fc333026204d439e400180021d7c000801f00a21bca00fc001003e00ec016804502b21e14029874100b204e2029c84b0412079a022c00100b60d5c01d802d048a09243a8814900a62034022820b0e4a19040fc82ce80b700043b580c30ea1014e1a883b680470f4c1eb8752800301441a1801f063e00ec016824b048a0004375814706ba128c400802300fe1ce2011c1a10311000600f831f007600b413f802300b61b7416286f5000211b4252885100a60f2405a86f6800300ec016883b0792000437b849b10221b9a02dc03b028e214402cc2d30949008e01d83570286214425184ad0686007c1b1802d00460e040cb81a102421b9a011c02d0076007c4288593010a128c256834306c6092c1228381036a06840908702803f00ec01683e707ca038c199801f0eb61dcc08083390dfa02ac18d80230e7a0d043ba81a100b204c4043804102ad007e016824b048a007c03f8053805a04cc0a388330dcd007e02d8053003e037c3be401f807600b442884a508da037c07e801f00461bc422886fe81fb0c8c01d828080b7038c3ae833900b612c2029c03b07ce038c07e83b310a20ce4055839507461e1c0ac805281fb128c40080e301fa1df419c80ab0e82078c38540fd8946200407e8135805a043e125824500fd03f6016824b048a06c407e838703221cfc22881a103121bc207ec03b005a1d1c0d0862c81bf0f9c1f0837e816b0f941f1835304120f0201ec3c90f1900ee01d8051007900ee01d8333016a1d6c19980e3067e02ac39e802d099e04c419b40b580760a4c05a8039805a00e426740b587ca0f8c3ac805b03161d8a02dc3cf07921d240ac876080a70f243c2403d8076206c375403b81c60f941f3803b06360e54055803d052200b4125824507c6014437386f70de60a1c0dc86df035a04cc31883ab0c6d01460168832807700f41468291067a0ce4191827700b600ec0288053009a1b8c37386ed0de21bd436f83450de60d8c0d680b506421bda05ac0df071a07ec187844d021d016e19e827d05d6213c19c827d005a092c071805b00da15fc0c880fc80b70cf4175816e807b00b4199803d00b320cc377403d851e00b43b3805b007a02d402c411f834218aa02cc72306421de4425873d03f6092c122877503721c240d680590c5502d6190802d04960914124821500ff06d4090403d86421de40ac8777071a0ca413b827d005a014440682c9007a0d0439e87750e12037c02081ad00fe07cc08784470892126421383630ee6040437e808110b101fe17580b50571016e016824b048a09243a683c7059a2034164877906aa047c3ba873d03721c2409a81f7035a18aa022c84b09661272016c24b048a09240168045029e052c02d8355093a0ff40f2834f0dde0a3c03f8766869f12741aa824b048a0924148828d00fe1bb20f2c49d06aa092c12282490dd61d6c149875900ff06d440682c710a9016e071804501560cf41aa834f03ca01fc0a58127077e016c022814f029601fc07180ab067a07941aa83bf078f125c3a6405b878e1c7401f805b10a21d421e3c3d5017a1c9a1dfc2eb101a0aca1a7c1e500fe01140a5874906aa02f4061871f101a1d620f2c04501c607921a4c75307a61d2a0f2c33f01570f9c1f280aa80ff01140a5814f005a0f9c1f280e30dde1ba41aa831b067a0f1a02dc01f094e109402d80850e09011626a804500fe079439d81590e860c841e4874486430f941f1818a83cb0f9c07183cd0e8a0e5419e83d30e8503de1f283e30a2d01fe016807f008a03dc37a83d30dda0f941f183c90dee062e1a882c7077d03de0ac84d480ff01fc223846d008a135407b881b02b20c8425b876107a61d6207bc4d501ee08c40c540f789aa056403f844708da011419084b707c61d841e48763045e217a03fc041008a1354093807f052205640f280f70082038c3c083e70f0a0e540f3c3c90f0d) (q (ReplayFast.packedGroup 6 0xf04023801904ca09540728011002a013411880af003e0bfc0288511075a02943e9819f0342036a028c0e501c60eb405287cf02521f4a026c0e3003203a443f40478032012413180e901c6148402680470a2501361318265037614a200cc0490032099427b84f3037a136200cc0190092099c132804b8a4a14e40de84ea803300640248265009601241318255009a14840de84e0809b01340de87d70a3d01361ef80cd09be13741d681fc8097147413182650a52149c1ef80cd014a012c219821e8097098c13285290432071c127825508b205e411f403f834a06843df401980320e5c20a83f480330124132826304ce00fc025801906d6099c1318253009a01441cc854705fe10dc26887ff07de0bc4022401984ce098c132801880a30e6429d404d873213e200cc319062e0f04025804d06e200641cc8547075a14ea026c3990a79012e2bc85450a12154429a824f019a0bfc0b481528093000c4024047846221fa022c541073215c2021c25b0fc6223a020c0570fb500fe28f83990a4500f61de88208077098c402402f84d22052016c5c3075a16ba013c04f0b65008e124800110fd00861dc83b50635006e17c80b080170e841bb81ee8007002c001802f06ae0084000824b048a05740d780270046006c38181a50e81008e1d38021005e002c023800305a200041f083e3049218dc31a8023008207b431483990075008e010802f0016011c1f0863507c618dc1d3802300060b4401683d5007718cc01ac2f105ee04bc18282350b8d00b63a4829100ca1ba2013c24b048a06bc000835702ba011c16883e107c60924106839d003618cc31b86350c560bc42144023801600bc1ab802100020574010802f0016011c32383e3004200bc00580470c960f84324800305a2091412482f100460e9c10684290c81008e1f18021005e002c023864b00060b441f0864905e2092c12281e1037218b200ec2f105ee0482005c0210006092424e82c7048a0d54406820f024a092c12281b4800700bc01083e7003a0394001802d008a008a001c035003a039401780210002000c397874b0eb20504055800b094a21443b5400b80021cbc013874b02820c9440c849f01de010c19a817f0ed1000e01780210002000c1eb872c800700d40178021000600ec3a4875106860e1c005874e80770f5c0174035804200bc00e8035072e008a01ac0e5006a1d2c3a9828d01560cec3a4403587ae0394000872f0eda0c9401a87590156009c19a876b0e0e1da41a18363097212bc40c8050806b03941f383e506760c6c1a9802c803b00bc1ab8021000600041258249008e01240b0803b007a00fc00e804d0dca1bb437a828d0dd60cec1588387006a07ac37086f10dba064c025404d8002092c12482eb05260a44397876d0eb20cec1588387006a07ac38a876903261bec025c1d50306187a01fc74b05261ba201ec6e705261cea00ec00104920e5c0f6835702c2011c122801d0dca075c01f82cd04161b8c0fa8638803b0004124839703da011c149872f003a010c195803d087a0b34400810d0e4100ee0178021000201241f08003049200b4011803b00830ac40f588288047008c1a4403b800201041eb872f0e761d641a2800b070e00ea020c74b0dd21cdc3a4804110ba1d42023c0010096011c396404b8002050409b872a809300bc01082450492012410580f700590126000835702ba0bac02488530569011e0a0812d0e6d010e3a581d70ed900f61248245041a1d2c39d803d0edd00fe37b80010dca1ba412282490dce083401ec12b095500e600080390e5a1ccc0ec87108073107c0eb81db0e2500be0178389000500be0108001005e00e40ae804b007a2104068403d805e000401c815d0096212201cc065005f00040b286ef048a092401c810f005e083201cc00102ca1bbc3a6884b005e1cf43bc81f700020594398874d0276092c12281070eea06c408f402f8e9a0b3424b402184e6000a00fc4ef09ee06ec279401b85d6067c40e400b864e009c0bf848a8007000439a8003001604fc3bd400b800604f409382eb069a20d41b082b88007000c00587710036007c3bd834d097e0ab41b087290e36056c05c86f8803f002c3b8801b003e1e3c155803c8037002c3b8801f0f1e1d94010801b0df200bc3bd803910461ca201cc0b90e360abc01e402f80021cd425f8729070a1c3c01f8783010a05fc211401b804200bc3bd804d00021cd4420878900361c02010c76500021cd401c877b05221be4026878910821c0402183550e8e0684010870e80870134005877100062104380801f0f1e000439a802704ee037440687290e1e010c424871b011601a420b84471072215c3a340218106008201cc0010e6a1d94196802700161dc425f8729005e1be41c2878300fe110c23780b90e360a0c14d80cf0e0100be1a6800305d601340ad8843106a0ae2005c00b0eca007c3c78003079a1dec017828f108a1be2017c01f0f1e002c1e6877b069a0f9c1f28039005e0c6a01cc2d105d60cbc159400b803e002c1a680390f1d002e00f878f001600e61e6877a80170f9c1f28331001500be16d8558803f000c1908351059a1dc4394801f0ef600bc01c883e805f1dc4001802f0073056c05f86f8805f0bac41a82b2803f0b34394800306421dc40008735003e1be40918747025a0d140238039051a) (ReplayFast.packedGroup 6 0x1a0a003c01305ee17ac12f860b004e123418583ff074e02bc0088263007a02d411581cb000e050c44c87c3011a20dc0a681ea80c7004430a869504761ff424680270d99004e00980110c26018c06081c30d6d030633c843903821952031c679002206f4349401d85b6211a009c0630022030406180d501b6070c005825305e209842a582db108e004c097801d068e0ea41b6836f093212bc25c40db83861ae206ac1c30cd9030e21c80c30456025a061c0d50382195c31d86210185035633d866705e2030e06a804681830bdc30a85dd007a02fc16d82f104620c14214848f0bfe1ffc0e583c3072e04e205fc5dd03821732031c063002102be1d685fe807b18542fa82db05e200f2031c00b07be0244066826100c614b434a8661008e0b6c1788253091a123c4098013025e00743ff80a3068e0ea41b6817b06de11ac242846303860382031c1bd00c619ec055c48d008d026604c8661038218c204cc1bd037e188a048c5dd037a17aa041c66d037a1a22040c433086a08fc230819880b31fbc1cd403d883a11aa008c58706d216fc01e85a105fe033403180110b4e01642cd824f037605a42ca80810b7a10543d681530b59016602c87c10b79004601e85a10b7e018c008859b010210242de4081898207742da40118776004202cc5b505e616fc01e85a100c6123417f80590b7500f62df801101021f042d3859b049e105404183f70b6a16ec2ca80ff06ea0bbc075803d0b5a003c05287d0807b098416d8813025e02841d384b5023a0192008c5bf0b7a00442d385bb05e200f2045c1cb045a03ea008c5bb05e20042041c2650872020a01ec46b0ffe00f2041c4d30b59020620a8081080d004616d82610852204c09780110b59020611581c30b5900f624780470b7500461d380a10285002e008800b05ba156a008c2db0017004401e800b05e20bdc1ef80e305e20c14249847504ee136c14a84fe8017022c005856d007a00442af82f707be0304049809f010614fa005c011007a0bdc1ef80910132002c27d82270a06030404980808133026427182770186155a04cc3df05de038a048c50b0ace0044066803d05ee0f7c13d827905de12ea041c22701030bbc13b827b04f20c04246848f08ae116423c8237047a0a7405581de807b0044045856b007a089c05f403d8a0e139c0278543007a006c2a7403d89ce141c13082ff019a0f7c13d8279010200f422b8083012211c421980b9047614cc21c85190ab609dc1ad82968103139c283803d019a0f7c17f80830866073c13c827b08ae10ac065847704ee020414f8562807b02642b9801f87c2017a008c08b003e00f42b9856b002215da005c09f0016034201ec0dd007a0bbc00f80af0ad2004620783f700220fd2057c2ef0acd00f606e801f01b615ec28584e901c60a1411c8553108e00f405740db8292143c276827705f20c1406d849281bb022c00f856f029215b200fc0dd06d2007c28740e384f609e406682f90975036e23a82950ab9030e14a830908e6124200fc2f9003d0306177827704f2030c068409985e20bcc2b1401f819a09e413d83dd05e2106c247801e80970bc4025846a8117036c04c80a9014e028417a827704f2136c27e80e310da034427d80930a060bbc060830500e2123c04584f508f201440b6829d06d60642071c2f500de0304281408b84f61234248847d085a0afc04583a709e208bc0db40c184ee09e417780c08133036c04c827b05ea0b042408491060a0bbc28140bd872e0eac05e409984f60bd416084830876033406b823901320bbc178821f0ad205242b340db81b603761b4857681b70f1428340c380de0306076829e817f150c02784e6817b089c1ec409984f60262057c07d0a6d004619a837500221012055c36b072e0fe204cc08308fe0b02048c0cd04f609e4174843b01ad022e02a82230195021e436809f0136061c0f540638ffa0c2c031408384f209ec20d407f82260142013c2ef0295008601386a2802300440104069802203e2032c0110ff5016e008886a80a3004404c404d80220b9200bc011002d01160e88090807f0864138403b80021cd201cc21b0401006e12c87d6803309643cf40158c420bbc32282d9061212343fe801b0c5e005413082430ca500561f0886500be1932008c01900ca063c1be818f06d601a407380e3031a013400885350a4e14e4295825105e60fbc2658489029614c2008c01100760c4c03480e50632033c1d28039002a1394282804500fa1c3201cc19d03461c0a00ac31306320e941b5807f007e06fc01c8515002a14f201fc4df09d6094416d801c807303940df803f0a8e146c00ac22f0071004603480e500220054057805100b615542a4854d04be00fa02dc0e504ae01fc02d85010a1a00fc282407f81ca15e42b28571007f0bbc01f405b814a01fc178805a80ff0394272857500fa130c0d087b880a314d4295852900a214c427b82f300b5013607380e3031a01a403f808301ce038c0c680e5019e01341378273100a1d1c0cf870e810714a429c81c309ed01fe07480e304560dca034c0e701d20f8c133824c807f07241c3803e80cb0064072808680c7073c0d28400800f001c027405189ee0294294404d81d2038c0f5404b901e07c2024c2db0851011e17c82db003f0bc4182401980920994133804b063201241338263062e)))) (q (q (ReplayFast.packedGroup 6 0x12843f24025886208ea001c369004a00cc01382f10da6000c36782d505c61844053803f006a1ad201fc2590762019a01ac4150f821eb433b80b90b7100ce0198003004a001c2048035078a17cc01f85fc806b1f0420a87ad078a02d2019c025004e0bc4171860f0006009436682d5014e09841d58066804f009c20a8033004a1f0433b80030d9e07c417a85b9017e1842019c027004a000c019800703e2123418580cf0092105411587e5080e17a2019c0250006001c16a80cf03e217cc2488415083202f41fa4027804a009c369802500661a9c00180250d9e07c424787ff05aa184402380df039608ac11a887907d900ce001802500961b3a013c0250006001c16a81f1019e123c3ff860f0756023401a402586d2009c0128003000e0114019840905aa0bbc17a8303092210b402a848f0ffe020c03f8285015a084432f82a30c4d009600180070066011402d82ef082a0fd41fb839706d60dd401287ad001e0264031402585aa0bbc17a8303092210b402a8419091e11e4313863f0ba601c411380a701520a841ec83db0b1e0ebc0124055838201542f18229014e032202dc2ef05aa0bd4181848f0ffe12442168091012e0bbc16a82f50606123c3ff808f00fe084403940458066000c1778045000e0b5417a82ef060a123c3ff8409010901162d582270b3e000c00382d505ea0c1402d804b092217142168419082a02241fa87ad016620bc1cb859907b603ac06340338006001c02282ef006601d405782ef001e135c03140af8456135c0e580af01e221fa057c6370182174a03ac2f505aa0c14248842d00aa08a406480a709ae06fc2f840338f8200cc03a86c100961a8203ac2f505aa0c1424787ff050a01d2019c2d505ea0c1424787ff092210b40488097091a1ff403a886900661a740258686812f18fc025865e8123015411480c9014e01d2022c2ef00060114003408981a2024c054858c808b163406084d70b49009e00180070112009c24684910832011417780cf05aa1f0420a83f5072e001c1858091080e085c3de4091818603540e087ad01b1022600182ef000e0b54067804505ee0c14003841507ea0e5c246830b05f6124420c85830f5a15f41d5822907b101161778003000e033c17b82d5060a123418582fb01ba01140488491085a123c3ff8089015e08ac108809681130bbc06782f705aa0c14246830b018602240de85ee808b000c26b82ef05ee001c16a8305091e1ffc246830b019e03541d587e50bde0114099803481bb0bbc17b8003000e0b54182848f0ffe033c0a28003000e0b5417780cf000e0bbc17b8305091a0c2c3f284d70b01031e0a387a281530b54063407f85de01fc041407380e61872031c2d500c6030430280a9062a08841d880db8fba09cc3ea40d585f61f942f3407f818201fa067c26101bd030e3f285d48183097406f40bf891a1ff41cd86b50f5a02e60e08652816b16142ed81c10b95012602485fc815f0bdc17780af054607042fc85d1044e08bc32180a10b1e1822057c5e108d6175a056c6c1011219c2055c265036a092c1c181b28133101c0d984150812019408e8115046502462ec80890c05023e0ee846b0cd500060b5881f0002014a046c39708520a9c2fe81310be5021e209839e810b17140ee859e810718740ee85e280ff1a740ee866480eb187423585fa80e70a1436040638d1a0a142f8405f848e021a01bc263097900ce0b582068053041401b803301a1005e014801680b7163414285b08007000c02f40478c220a1435a40458bde0a9c2f2403d8022033c015c0ad0089005e01580d0802b01d40798194802301cc00b4007800e10541fb837506f21f04008803d013202fc0578047019e02cc031805b05be0b6c00a80550f61005616d8659002a098440987cb01721ec2031c415013202ac20340478022001c3e080af082a0fd404c840701a20abc02382db0ca20042029c0530361011e0f48843023606ca01ec007082a0fd43e083e100221eb40078063080e08c403f8009011e01ac03b83690052023416f82db008e00f435d86b104c20bbc3d88085108d00f618a8259014a1f6440982ef0079011e18a80470fe501fe003841500c609943d683f507c201fc0684063800e10543d6800f07ee0fd43e083e1002202440418221014a02d40048175011e1eec07e807d062a018c3ea40b587c2034415482ec815f19540e0867881571024119409b822a057a047c26f0462054202dc05b04d901fe047824d02e201fa046c6d70d52184c00d86b6802f01d400b408985e20c1c40781dc80c71a5c1d68494808f02bc30b403d8d9e0eb4358400b8952002c232401d8016121a002c00b0009004e0e781d30111001e009800706d21b5a009c007003a004c01e801106d20be4031865900aa011c35d80a50736087421a842d05b60322023c06305e2011c24787ff08d61aac11581cb09ae026a031c2f105b60a1402386bb091e08bc3ff846b0d56135c0e5867d10f2042201ec0b70c2d0076003803d00c60234178801100fa097400e408d86d21a5a031c3690c2d00f6003801386d21b62003c0110026001c36a803d09ae1a4a01ec04f0d52184c11d84330ffe11ac17986ca800f004c26b801100c6001c01e808d0ffa02aa046c23b111e1a2201ec2f1008e123424787fd06161ffc11d821f08aa11ac05083a70286) (q (ReplayFast.packedGroup 6 0x6f401980288037000403e8790802b0da400c803700020da400c80ab000a002412883dd003600e2009c001015600641b48807000a01f4009801507ba094400d801c802b000401283690012098c3d6822f070e105400a810d013200ec06f401d80020da400e803981f601cc080401d80020da413187ad045e0e1c00a808f047606f4219803101b100560c88195002a091c030840b0415004e000807d003200941b480e501d208ec0098071086a03b42168039020a1f243d6822f074e0e1c0c8819500c2216a00dc1c704320072002c09100aa00143d6801b001100ee0388012807302940018718806f041408e80f0806b03cc00c80f10136002400bc3ad0732094400b403381b203b4018c7ff0f8900b606181c101b900a606f81bd0382044c12080ad013210e4060402380460152001c2dd0005007612b803e802f007417082e707da005c260402580ae000a011c01b022500660278001804a025c0778001003208ac011805f0052022c08f4029800221b40358019039608ac018805f013e065c0ba886700ed008e00080190456008c01b402580020064135822b008a017a00cc01908260b0c00cc09701de070c090400181ce00640778263019a000408f825d06d2025c01283df01c6093c0b4802d01660e64019822f007200a2019c001023e009407181bb017100b60128001003210543d68032804b039c3e080b3004a11ac1798108804b039c3e080b304a20f741b4809701de000408f825d019a006413184c10ffa0c2c2008025017208bc03181ce804b1f0407380b304a2042400182f305ba012a000c019000200bc071400181ce000420a80b30732104c04b801901de00941f9802989820fc4084402584e6000600c826301de0da42038097078a001c000802501c500060008809023600f2012c0e7004a02cc1cc80190f5a02e4203817701d6016c01d80290fc20dc4084402984a20dac1f580530992059c0b8844f0366061408d806f003d009600c83f707ea0dd43e3804c803f0144068401d84b600d2001c0030102099407b8089003a007c40a807e803f021402783e900860fc426087fd0616007c05b808c803b02a400484150f821eb400e807e800702140448003037a01fa001c0f7010a01f4001825d0f8202a4179802901fe00b405380f9010e0094046402d8862034a014c003014a1114069808d086a099c20984610245007600e8084803f0bfc04280b101021fc40d980ff022200760e080b480370da40488115023e070c083801b000a1eb200dc11501220bfc1308399019e007400d84c1098e1ff420c80d701760124040401d823e006c263842d00820202002c059022a1054089825105fe09841ef80cd021e070c08382630036130426387fd061610b423981cf01ae100422a8081015e01ec03c80a3068e0ea402b82dd00820a64179804b012a0d640678005045e00741b28038803711ac17980ae802f0eb412d83df0436071c22e806708c607fc08a81670ff1002600d8009082a02b2004c01b015a10243e0801b01ba03cc00d80f1003600641fa8029003e00240818017037a045200bc3e104ca09340b88077002e0fdc1ba81c10186011c032401f87ea0e5c1278219038e034404981df08b610bc02080f6803703f40638409024a007c17f83fb005a1f0400d8107037a038200dc221003500b6090802d01cd006e17f839b086a10b4052801b039a000a092c40907ee0dd412082331116019200fc36901f6025c027801f01c9031e0638369013104760e180e481fb104c20a8099018f070c07e408384b2033423181670841012e1cc804b07d9010e04183990151008602181bd004101660278054806700cc05c80cf037a031a019c03301c606ec08f4033837e00ca021c0cf0067070408e401f8086007c019404380320e6c21a842d0432029400d81cd0119006609080e7003202cc077801b0292025a016c02d00b10066077812101ce006404b802d0085006609080e7073203bc128814f074e006402c845f05c21f7a091c80b0031023e0de808e804306fc063400380060082016c00300590176001805c8243000c2d7411f8006168a08ec0030cc5045600185ec8227000c34c410f800614ba086c0030da1042e00185608213000c2db410780061a2a082c0030d3d040600186b281ff000c35740fd80061af207dc0030d7d03e600186c481ef000c30340f580061832079c0030c0103c600185f681df000c2c440ed800619a2074c0030d49039e00185a881cb000c35640e380061672070c0030cdd037e001867e81bb000c2ef40d9800619d206ac0030c79033e0018632818f000c31240c38006173a060c0030cb502fe001865c817b000c32740b98006165a05ac0030c8d02ce00185c0815f000c34840ad80061862054c0030d8d026e001861a8133000c36d40978006170a048c0030d35023e0018680811b000c364408980061b0a042c0030b65020e00186a28103000c347407f800619ca03ac37b01e901ce128839905e605cc11d404f8006013a033c21b03510036001800c8083089c0204063835600e202dc82f063a0342019c2f900650156001868480a709a4029404b86b608941c94049844a200a023c35f0135011611884cc807f0334052808101a6067c0cd87f680730714186403580720ffa013c2d7004d00ce17f82fc80531fd401440278756) (ReplayFast.packedGroup 3 0x13c0d3802304ca020a007c009009e00dc079810101f60bcc23584c10ffa08ec26b8106801b013c00a82bd00ba003c006831501b5005e00b809a802b089c110810480270fa420a87c100121eb4005c02d000b00040558005004202ac00c87c1004600041b48005001606fc05f400b800a000400c823b037e10cc05e80d500620302002c0ab000200641b48013002a08bc00287ad071210540b1811702320074145803d002600040128369003202ac00a800500fa1eb41c3822f0712058c20a801d0f361e741b1813510361e543cc83230686046400d807500d20e2c14d81810216002a00ec00100320da4047823b0866))) (q (ReplayFast.packedGroup 2 0xf6406480cb074e0284049820f0056091c144801100da007a006c0090026013c0178023037e0024009804f005e008c06180c101aa02f403980be80130da4004804f006e003c00b8009009e00dc00781c7001a001c1288025002a029400c842b018a032404982d1013a0a9415b87ed0569006605283e907ba) (q (ReplayFast.packedGroup 1 0xe1b480090026013c0178023001a0014078809b01ea02b41cc8227004e1f1400384c7085a106402780f10012089c00980ad073208bc01282630006) (ReplayFast.packedGroup 0 0x20014001800a800b001400180dd06d206f408a82110069)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13468 : (runProg 6 (evenMask 217) (s13468,get4 s13468 0) p13468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u101 := (R u104 (R u103 (R u99 Z2004 99) 103) 104)
  have u111 := (R u104 (R u103 (R u99 Z2008 99) 103) 104)
  have u119 := (R u104 (R u103 (R u99 Z2009 99) 103) 104)
  have u71 := (R u104 (R u103 (R u99 Z2010 99) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s13468 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1383,(R Z3235 u64 64),(R (R Z5253 u79 79) u112 112)⟩,⟨Z354,(R Z1736 u42 42),Z3719,(R Z5502 u112 112)⟩,⟨Z932,(R (R Z2456 u40 40) u64 64),(R (R Z4218 u79 79) u102 102),(R Z6100 u64 64)⟩,⟨(R u24 Z1111 24),(R (R Z2810 u39 39) u56 56),(R (R Z4770 u72 72) u79 79),Z6684⟩⟩,⟨⟨(R u1 Z41 1),(R u60 (R u12 Z1423 12) 60),Z3351,Z5315⟩,⟨Z512,(R Z1947 u40 40),Z3774,Z5597⟩,⟨Z985,(R u49 Z2524 49),Z4322,Z6268⟩,⟨(R u24 Z1155 24),(R u106 Z2991 106),(R Z4820 u72 72),Z6772⟩⟩,⟨⟨(R u1 Z91 1),(R u93 Z1489 93),Z3491,(R Z5353 u100 100)⟩,⟨(R u12 Z575 12),(R Z2211 u35 35),Z3873,Z5707⟩,⟨Z1004,Z2575,(R Z4450 u112 112),(R Z6436 u119 119)⟩,⟨(R u24 Z1213 24),(R Z3047 u124 124),(R (R Z4896 u72 72) u112 112),(R Z7121 u71 71)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R u29 Z1569 29),Z3575,Z5425⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2297 45),(R Z4002 u72 72),Z5964⟩,⟨Z1039,(R (R Z2678 u100 100) u124 124),(R (R Z4601 u102 102) u112 112),Z6560⟩,⟨Z1342,(R u109 (R u93 Z3141 93) 109),(R Z5220 u79 79),(R Z7560 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1395,(R Z3260 u111 111),(R (R Z5275 u79 79) u100 100)⟩,⟨(R (R Z375 u16 16) u40 40),(R u103 (R u99 Z1809 99) 103),Z3741,Z5526⟩,⟨Z941,(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z4246 u79 79),(R Z6148 u71 71)⟩,⟨Z1131,(R u120 (R u104 Z2883 104) 120),(R (R (R Z4779 u72 72) u79 79) u112 112),(R (R Z6700 u64 64) u119 119)⟩⟩,⟨⟨(R u65 Z62 65),(R u60 (R u12 Z1433 12) 60),Z3395,Z5327⟩,⟨(R u12 Z522 12),(R u106 Z2172 106),Z3813,(R Z5638 u112 112)⟩,⟨(R u24 Z990 24),(R u49 Z2530 49),Z4374,(R Z6292 u64 64)⟩,⟨Z1161,(R u60 Z3000 60),(R (R Z4833 u72 72) u112 112),Z6832⟩⟩,⟨⟨(R u65 Z116 65),(R u93 Z1495 93),Z3501,(R Z5380 u100 100)⟩,⟨(R (R u12 Z590 12) u16 16),(R u99 Z2224 99),Z3877,(R (R Z5782 u100 100) u112 112)⟩,⟨Z1009,(R u49 Z2588 49),(R Z4478 u102 102),Z6496⟩,⟨Z1278,(R u60 Z3054 60),(R Z5194 u79 79),(R Z7165 u71 71)⟩⟩,⟨⟨(R u1 Z195 1),(R u93 Z1590 93),Z3613,(R Z5438 u112 112)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2312 45),(R Z4043 u72 72),Z5988⟩,⟨(R u29 Z1044 29),(R (R Z2731 u101 101) u119 119),(R Z4619 u102 102),Z6636⟩,⟨Z1349,Z3158,(R (R Z5226 u79 79) u102 102),Z7625⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1410,(R u96 Z3294 96),(R (R Z5284 u79 79) u102 102)⟩,⟨(R Z455 u77 77),Z1834,Z3760,(R (R Z5554 u102 102) u112 112)⟩,⟨Z967,(R u113 Z2506 113),Z4258,Z6180⟩,⟨(R (R Z1145 u88 88) u94 94),(R u113 Z2927 113),(R Z4787 u72 72),(R Z6713 u71 71)⟩⟩,⟨⟨(R u65 Z66 65),(R u96 Z1450 96),Z3460,Z5334⟩,⟨(R (R Z560 u76 76) u79 79),(R u106 Z2182 106),Z3823,(R Z5674 u102 102)⟩,⟨(R u24 Z995 24),(R u113 Z2551 113),(R Z4402 u112 112),Z6380⟩,⟨(R (R Z1196 u88 88) u119 119),(R u60 Z3009 60),(R Z4848 u72 72),(R Z6868 u64 64)⟩⟩,⟨⟨(R u99 (R u65 Z129 65) 99),(R u29 Z1507 29),Z3545,(R Z5388 u102 102)⟩,⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z2242,Z3882,(R (R Z5809 u102 102) u112 112)⟩,⟨Z1023,(R u113 (R u99 Z2615 99) 113),Z4506,(R Z6520 u119 119)⟩,⟨(R u93 Z1292 93),(R u60 Z3062 60),(R Z5206 u79 79),(R Z7319 u64 64)⟩⟩,⟨⟨Z263,(R u96 (R u80 Z1642 80) 96),Z3652,Z5453⟩,⟨Z920,(R u45 Z2332 45),(R Z4191 u79 79),Z6012⟩,⟨(R u93 Z1082 93),Z2754,(R Z4702 u112 112),(R Z6652 u64 64)⟩,⟨(R Z1359 u94 94),Z3183,(R Z5234 u79 79),Z7825⟩⟩⟩,⟨⟨⟨Z35,(R u12 Z1416 12),Z3320,(R (R Z5305 u79 79) u112 112)⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R Z1843 u35 35) u40 40),Z3767,(R Z5579 u112 112)⟩,⟨Z971,(R u113 Z2519 113),(R Z4295 u112 112),Z6224⟩,⟨(R u24 Z1149 24),(R u60 Z2959 60),(R Z4798 u72 72),(R Z6742 u71 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u29 Z1476 29),Z3465,Z5340⟩,⟨(R u12 Z567 12),(R (R u106 Z2187 106) u110 110),Z3860,Z5696⟩,⟨Z999,(R u113 Z2555 113),Z4418,Z6412⟩,⟨(R (R Z1200 u71 71) u119 119),Z3042,(R (R Z4875 u72 72) u102 102),(R Z7055 u71 71)⟩⟩,⟨⟨(R u12 Z161 12),(R u29 Z1565 29),Z3564,Z5407⟩,⟨(R Z748 u16 16),(R u12 Z2260 12),(R (R Z3982 u72 72) u79 79),Z5862⟩,⟨Z1030,(R u60 Z2642 60),(R (R Z4570 u100 100) u112 112),Z6544⟩,⟨Z1323,(R (R u60 Z3075 60) u64 64),(R Z5210 u79 79),Z7381⟩⟩,⟨⟨Z302,(R u49 (R u1 Z1678 1) 49),Z3672,(R Z5494 u112 112)⟩,⟨Z926,(R u45 Z2386 45),(R Z4202 u79 79),(R Z6028 u64 64)⟩,⟨(R u24 Z1096 24),(R u120 Z2771 120),Z4730,Z6668⟩,⟨Z1370,(R (R Z3209 u94 94) u110 110),(R Z5245 u79 79),Z7846⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1388,Z3237,(R Z5256 u79 79)⟩,⟨(R u24 Z356 24),(R Z1737 u42 42),Z3724,Z5515⟩,⟨Z933,(R (R Z2457 u16 16) u40 40),(R (R Z4219 u79 79) u102 102),(R Z6120 u71 71)⟩,⟨Z1114,(R u120 Z2877 120),(R (R Z4772 u72 72) u79 79),(R Z6688 u64 64)⟩⟩,⟨⟨(R u1 Z42 1),(R u12 Z1427 12),Z3352,Z5321⟩,⟨(R u12 Z513 12),(R Z1950 u40 40),Z3793,(R (R Z5612 u100 100) u112 112)⟩,⟨Z986,(R u49 Z2525 49),Z4362,Z6272⟩,⟨(R u24 Z1156 24),(R u106 Z2992 106),(R (R Z4821 u72 72) u112 112),(R Z6805 u64 64)⟩⟩,⟨⟨(R u1 Z99 1),(R u93 Z1490 93),Z3495,(R Z5358 u112 112)⟩,⟨(R u12 Z585 12),Z2212,Z3874,(R (R (R Z5756 u100 100) u102 102) u112 112)⟩,⟨(R u24 Z1006 24),(R u49 Z2576 49),(R Z4451 u112 112),Z6440⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z3048 u124 124),(R (R Z4897 u72 72) u112 112),(R Z7122 u71 71)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u96 (R u93 Z1580 93) 96),Z3589,(R Z5426 u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2298 45),(R (R Z4015 u72 72) u102 102),Z5968⟩,⟨(R Z1040 u88 88),(R u49 Z2682 49),(R (R Z4603 u102 102) u112 112),Z6564⟩,⟨Z1343,(R u109 (R u93 Z3147 93) 109),(R Z5221 u79 79),Z7582⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1407,(R (R Z3261 u111 111) u119 119),(R (R Z5279 u79 79) u102 102)⟩,⟨(R u1 Z408 1),(R (R u99 (R Z1815 u97 97) 99) u100 100),Z3756,(R Z5527 u112 112)⟩,⟨Z959,(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z4247 u79 79),(R (R Z6156 u71 71) u119 119)⟩,⟨Z1140,Z2893,(R (R Z4782 u72 72) u79 79),Z6704⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1440 96),Z3432,Z5328⟩,⟨Z531,(R u106 Z2176 106),Z3816,Z5642⟩,⟨Z991,(R u49 Z2531 49),(R Z4386 u102 102),Z6352⟩,⟨Z1164,(R u60 Z3005 60),(R Z4837 u72 72),Z6833⟩⟩,⟨⟨(R u65 Z117 65),(R u93 Z1497 93),Z3505,(R Z5381 u100 100)⟩,⟨(R (R u12 Z591 12) u16 16),Z2225,Z3878,(R (R Z5802 u102 102) u112 112)⟩,⟨Z1017,(R u113 Z2603 113),Z4489,Z6508⟩,⟨(R u93 Z1281 93),(R u60 Z3056 60),(R (R Z5199 u79 79) u102 102),(R Z7277 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R u93 Z1592 93),Z3620,Z5442⟩,⟨Z894,(R u109 Z2323 109),(R Z4046 u72 72),Z5992⟩,⟨(R u93 Z1070 93),Z2734,(R Z4675 u112 112),(R Z6640 u119 119)⟩,⟨(R Z1354 u94 94),(R Z3180 u64 64),(R Z5229 u79 79),Z7712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1411,(R u120 (R u96 Z3299 96) 120),(R (R Z5298 u79 79) u112 112)⟩,⟨Z459,Z1838,Z3761,(R Z5572 u112 112)⟩,⟨Z968,(R u113 Z2510 113),Z4266,Z6192⟩,⟨(R Z1146 u94 94),(R u113 Z2928 113),(R (R Z4789 u72 72) u100 100),Z6724⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1463 u76 76) u124 124),Z3462,(R Z5335 u112 112)⟩,⟨(R (R Z561 u76 76) u79 79),(R (R u106 Z2183 106) u110 110),Z3825,(R (R Z5675 u102 102) u112 112)⟩,⟨(R u24 Z996 24),(R u113 Z2552 113),(R Z4403 u112 112),Z6392⟩,⟨(R (R (R Z1197 u71 71) u88 88) u119 119),Z3018,(R (R (R Z4863 u72 72) u100 100) u112 112),Z6876⟩⟩,⟨⟨(R u99 (R u65 Z130 65) 99),(R u29 Z1509 29),Z3546,(R Z5389 u102 102)⟩,⟨(R Z745 u16 16),(R u60 Z2248 60),Z3883,(R Z5816 u102 102)⟩,⟨Z1024,(R u113 Z2616 113),Z4507,Z6524⟩,⟨Z1304,(R u60 Z3066 60),(R Z5207 u79 79),Z7330⟩⟩,⟨⟨(R u78 Z281 78),(R u96 (R u80 Z1651 80) 96),Z3654,(R (R Z5468 u100 100) u112 112)⟩,⟨Z921,(R u45 Z2337 45),(R Z4194 u79 79),(R Z6016 u119 119)⟩,⟨(R u93 Z1083 93),(R Z2757 u56 56),(R Z4703 u112 112),Z6656⟩,⟨Z1360,(R Z3206 u94 94),(R (R Z5238 u79 79) u102 102),(R Z7832 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z1417 60),Z3325,(R (R Z5306 u79 79) u112 112)⟩,⟨(R u78 Z502 78),Z1943,Z3769,(R Z5580 u112 112)⟩,⟨Z979,(R u113 (R Z2521 u97 97) 113),Z4310,(R Z6232 u64 64)⟩,⟨(R u24 Z1151 24),(R u106 Z2978 106),(R Z4807 u72 72),(R Z6743 u71 71)⟩⟩,⟨⟨Z88,(R u29 Z1477 29),Z3467,Z5346⟩,⟨(R u12 Z569 12),(R (R u106 Z2188 106) u110 110),Z3861,Z5697⟩,⟨(R u24 Z1000 24),(R u113 Z2556 113),Z4422,Z6424⟩,⟨(R u24 Z1202 24),Z3043,(R (R Z4889 u72 72) u112 112),(R Z7057 u71 71)⟩⟩,⟨⟨Z164,(R u29 Z1566 29),Z3569,(R Z5410 u112 112)⟩,⟨Z750,(R u60 (R u12 Z2261 12) 60),(R (R Z3983 u72 72) u79 79),(R Z5868 u112 112)⟩,⟨Z1035,(R u60 Z2648 60),(R (R Z4571 u100 100) u112 112),Z6548⟩,⟨Z1327,(R (R u60 Z3078 60) u64 64),(R (R Z5213 u79 79) u102 102),Z7390⟩⟩,⟨⟨Z305,(R u49 (R u1 Z1679 1) 49),Z3675,Z5497⟩,⟨Z927,(R u45 Z2394 45),(R Z4203 u79 79),Z6076⟩,⟨(R u24 Z1099 24),(R u120 Z2773 120),Z4731,(R Z6672 u64 64)⟩,⟨Z1380,Z3211,(R Z5246 u79 79),(R Z7848 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1391,(R (R Z3258 u111 111) u119 119),(R Z5257 u79 79)⟩,⟨(R u24 Z359 24),(R (R (R Z1761 u97 97) u100 100) u102 102),Z3733,(R Z5516 u112 112)⟩,⟨Z934,(R (R Z2458 u16 16) u64 64),(R (R Z4234 u79 79) u112 112),(R Z6128 u71 71)⟩,⟨Z1120,(R u120 (R u104 Z2878 104) 120),(R (R (R Z4775 u72 72) u79 79) u102 102),(R Z6692 u119 119)⟩⟩,⟨⟨(R u1 Z44 1),(R u60 Z1428 60),Z3357,(R Z5322 u112 112)⟩,⟨(R u12 Z518 12),(R u109 (R u106 Z2110 106) 109),Z3794,(R (R Z5620 u102 102) u112 112)⟩,⟨Z988,(R u49 Z2526 49),Z4366,(R Z6280 u119 119)⟩,⟨(R u24 Z1158 24),(R Z2994 u124 124),(R Z4825 u72 72),Z6807⟩⟩,⟨⟨(R u1 Z100 1),(R u93 Z1492 93),Z3498,(R (R Z5373 u100 100) u102 102)⟩,⟨(R (R u12 Z586 12) u16 16),(R u99 Z2217 99),Z3875,(R (R Z5774 u100 100) u112 112)⟩,⟨(R u24 Z1007 24),(R u49 Z2579 49),Z4462,Z6444⟩,⟨Z1254,(R Z3050 u124 124),(R Z4903 u72 72),(R (R Z7127 u64 64) u71 71)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R u96 (R u93 Z1581 93) 96),Z3591,Z5430⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2299 45),(R (R Z4030 u72 72) u112 112),Z5976⟩,⟨(R Z1041 u88 88),(R u49 Z2694 49),(R Z4614 u102 102),(R Z6568 u64 64)⟩,⟨Z1347,(R u109 (R u93 Z3150 93) 109),(R Z5222 u79 79),(R Z7587 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1408,(R (R Z3263 u111 111) u119 119),(R (R (R Z5280 u79 79) u102 102) u112 112)⟩,⟨(R u65 Z434 65),Z1832,Z3758,Z5531⟩,⟨Z960,(R u49 Z2491 49),(R Z4250 u79 79),(R Z6160 u71 71)⟩,⟨(R (R Z1142 u88 88) u94 94),(R u49 Z2895 49),(R (R Z4783 u72 72) u79 79),(R Z6708 u64 64)⟩⟩,⟨⟨(R u65 Z64 65),Z1441,Z3434,(R Z5330 u100 100)⟩,⟨Z554,(R u106 Z2177 106),Z3818,(R Z5646 u112 112)⟩,⟨Z993,(R u49 Z2532 49),Z4397,Z6360⟩,⟨Z1167,(R u60 Z3006 60),(R Z4843 u72 72),(R Z6838 u64 64)⟩⟩,⟨⟨(R u99 (R u65 Z118 65) 99),(R (R u93 (R Z1499 u77 77) 93) u94 94),Z3506,(R Z5384 u102 102)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u99 Z2235 99),Z3880,(R Z5805 u102 102)⟩,⟨Z1018,(R u113 (R u99 Z2604 99) 113),(R Z4494 u112 112),Z6512⟩,⟨(R u93 Z1286 93),(R u60 Z3060 60),(R Z5202 u79 79),Z7285⟩⟩,⟨⟨(R (R (R Z244 u71 71) u77 77) u101 101),(R u93 Z1594 93),Z3633,Z5448⟩,⟨Z906,(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u111 111),(R Z4047 u72 72),Z6004⟩,⟨(R u93 Z1076 93),Z2743,Z4687,Z6644⟩,⟨(R Z1355 u94 94),(R Z3181 u64 64),(R (R Z5230 u79 79) u112 112),Z7725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1412,(R u120 (R u96 Z3305 96) 120),(R Z5301 u79 79)⟩,⟨(R u12 Z473 12),(R (R Z1840 u35 35) u40 40),Z3762,Z5575⟩,⟨Z969,(R u113 Z2512 113),(R Z4278 u102 102),Z6208⟩,⟨(R (R Z1147 u88 88) u94 94),(R u113 Z2933 113),(R Z4793 u72 72),(R Z6738 u71 71)⟩⟩,⟨⟨(R u65 Z68 65),(R u29 Z1468 29),Z3463,Z5338⟩,⟨(R Z562 u76 76),(R (R u106 Z2184 106) u110 110),Z3830,(R Z5679 u102 102)⟩,⟨Z997,(R u113 Z2553 113),Z4414,(R Z6400 u64 64)⟩,⟨(R (R (R Z1198 u71 71) u88 88) u119 119),Z3037,(R (R Z4870 u72 72) u102 102),(R Z6894 u71 71)⟩⟩,⟨⟨(R u12 Z158 12),Z1553,Z3547,(R Z5403 u112 112)⟩,⟨(R Z746 u16 16),(R u12 Z2249 12),Z3885,(R Z5855 u112 112)⟩,⟨Z1025,(R u113 (R u99 Z2617 99) 113),Z4510,Z6528⟩,⟨Z1321,(R u60 Z3067 60),(R Z5208 u79 79),Z7351⟩⟩,⟨⟨(R u78 Z290 78),(R u96 (R (R Z1654 u88 88) u94 94) 96),Z3656,(R (R Z5476 u102 102) u112 112)⟩,⟨Z922,(R u45 Z2383 45),(R Z4195 u79 79),Z6020⟩,⟨Z1091,(R u120 Z2762 120),(R Z4706 u112 112),(R Z6660 u119 119)⟩,⟨Z1368,(R (R Z3207 u94 94) u110 110),(R Z5241 u79 79),Z7835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u12 Z1421 12),Z3331,(R Z5312 u79 79)⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1945 u40 40),Z3771,Z5586⟩,⟨Z980,Z2522,Z4314,Z6252⟩,⟨(R u24 Z1153 24),(R u106 Z2982 106),(R (R Z4808 u72 72) u112 112),(R (R Z6744 u71 71) u119 119)⟩⟩,⟨⟨(R u1 Z89 1),(R u29 Z1478 29),Z3488,(R Z5347 u112 112)⟩,⟨(R u12 Z573 12),Z2189,Z3866,(R Z5700 u112 112)⟩,⟨(R u24 Z1001 24),(R u113 Z2557 113),(R Z4434 u102 102),Z6428⟩,⟨(R u24 Z1204 24),Z3044,(R Z4892 u72 72),(R (R Z7067 u64 64) u71 71)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R u29 Z1567 29),Z3572,(R Z5411 u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u60 (R u12 Z2262 12) 60),(R Z3990 u72 72),Z5956⟩,⟨(R Z1037 u88 88),(R Z2651 u56 56),(R Z4587 u100 100),Z6552⟩,⟨Z1329,(R u45 (R u29 Z3115 29) 45),(R Z5216 u79 79),(R Z7397 u64 64)⟩⟩,⟨⟨Z308,Z1712,Z3716,Z5498⟩,⟨Z930,(R u45 Z2395 45),(R Z4207 u79 79),Z6080⟩,⟨(R u24 Z1107 24),(R u120 Z2775 120),(R (R Z4768 u72 72) u79 79),(R Z6676 u119 119)⟩,⟨Z1381,(R Z3233 u64 64),(R (R Z5249 u79 79) u102 102),Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1394,(R Z3259 u119 119),(R (R (R Z5272 u79 79) u100 100) u112 112)⟩,⟨(R u24 Z365 24),(R u103 (R u99 Z1808 99) 103),Z3735,Z5520⟩,⟨Z936,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z4235 u79 79) u112 112),(R Z6144 u71 71)⟩,⟨Z1127,(R u120 (R u104 Z2880 104) 120),(R (R Z4778 u72 72) u79 79),(R Z6696 u119 119)⟩⟩,⟨⟨(R u1 Z45 1),(R u60 (R u12 Z1429 12) 60),Z3385,Z5326⟩,⟨(R u12 Z519 12),(R u109 Z2122 109),Z3799,(R Z5624 u102 102)⟩,⟨Z989,(R u49 Z2528 49),Z4370,Z6284⟩,⟨Z1160,Z2999,(R Z4832 u72 72),Z6812⟩⟩,⟨⟨(R u1 Z102 1),(R u93 Z1493 93),Z3500,(R (R Z5377 u100 100) u112 112)⟩,⟨(R (R u12 Z588 12) u16 16),(R u99 Z2223 99),Z3876,(R (R Z5781 u100 100) u112 112)⟩,⟨(R u24 Z1008 24),(R u49 Z2586 49),Z4466,(R Z6448 u64 64)⟩,⟨(R u29 Z1255 29),Z3051,(R Z5193 u79 79),(R Z7152 u71 71)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R u96 (R u93 Z1583 93) 96),Z3596,Z5437⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2305 45),(R (R Z4031 u72 72) u112 112),Z5980⟩,⟨Z1042,(R u113 Z2714 113),(R Z4615 u102 102),Z6632⟩,⟨Z1348,(R u109 (R u93 Z3151 93) 109),(R Z5223 u79 79),(R Z7614 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1409,(R u120 Z3292 120),(R (R Z5283 u79 79) u102 102)⟩,⟨(R u65 Z440 65),Z1833,Z3759,(R (R Z5546 u100 100) u112 112)⟩,⟨Z962,(R u49 Z2505 49),(R Z4251 u79 79),(R (R Z6168 u64 64) u71 71)⟩,⟨(R (R Z1143 u88 88) u94 94),(R u113 Z2921 113),(R Z4785 u72 72),(R Z6712 u64 64)⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1444 96),Z3437,(R Z5331 u102 102)⟩,⟨(R (R Z559 u76 76) u79 79),(R u106 Z2178 106),Z3820,(R (R Z5667 u100 100) u112 112)⟩,⟨(R u24 Z994 24),(R u113 Z2550 113),(R Z4401 u112 112),Z6376⟩,⟨(R (R Z1195 u71 71) u88 88),(R u60 Z3007 60),(R (R Z4844 u72 72) u112 112),Z6863⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1505 29),Z3531,(R (R Z5385 u102 102) u112 112)⟩,⟨(R u80 (R u78 Z708 78) 80),(R Z2238 u111 111),Z3881,(R Z5806 u102 102)⟩,⟨Z1019,(R u113 Z2605 113),(R Z4495 u112 112),Z6516⟩,⟨(R u93 Z1287 93),(R u60 Z3061 60),(R (R Z5203 u79 79) u112 112),Z7318⟩⟩,⟨⟨Z247,(R u96 (R u80 Z1638 80) 96),Z3639,(R Z5449 u112 112)⟩,⟨Z907,(R u45 Z2331 45),(R Z4190 u79 79),Z6008⟩,⟨(R u93 Z1077 93),Z2752,Z4691,Z6648⟩,⟨(R Z1356 u94 94),(R Z3182 u64 64),(R Z5233 u79 79),Z7761⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z1413,Z3319,(R Z5302 u79 79)⟩,⟨(R u78 Z491 78),(R Z1842 u35 35),Z3763,Z5576⟩,⟨Z970,(R u113 Z2514 113),(R Z4294 u112 112),Z6212⟩,⟨Z1148,Z2946,(R (R Z4794 u72 72) u112 112),(R Z6741 u71 71)⟩⟩,⟨⟨(R u65 Z69 65),(R u29 Z1471 29),Z3464,Z5339⟩,⟨(R (R Z563 u76 76) u79 79),(R (R u106 Z2185 106) u110 110),Z3854,(R Z5693 u112 112)⟩,⟨Z998,(R u113 Z2554 113),Z4415,Z6408⟩,⟨(R (R (R Z1199 u71 71) u88 88) u119 119),Z3038,(R (R (R Z4871 u72 72) u102 102) u112 112),Z7029⟩⟩,⟨⟨(R u12 Z159 12),(R u29 Z1564 29),Z3559,Z5406⟩,⟨(R Z747 u16 16),(R u60 (R u12 Z2252 12) 60),Z3886,(R Z5856 u112 112)⟩,⟨Z1029,Z2628,(R (R Z4555 u100 100) u102 102),(R Z6532 u64 64)⟩,⟨Z1322,(R u60 Z3072 60),(R Z5209 u79 79),(R Z7352 u64 64)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R u49 (R u1 Z1669 1) 49),Z3671,(R Z5480 u102 102)⟩,⟨Z924,(R u45 Z2385 45),(R Z4198 u79 79),Z6024⟩,⟨Z1095,(R u120 Z2764 120),(R Z4707 u112 112),Z6664⟩,⟨Z1369,(R (R Z3208 u94 94) u110 110),(R (R Z5242 u79 79) u112 112),(R Z7844 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z1422 60),Z3333,Z5314⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1946 u40 40),Z3773,(R Z5593 u112 112)⟩,⟨Z983,(R u49 Z2523 49),Z4318,Z6256⟩,⟨(R u24 Z1154 24),(R u106 Z2989 106),(R Z4812 u72 72),Z6768⟩⟩,⟨⟨(R u1 Z90 1),(R u29 Z1483 29),Z3489,Z5351⟩,⟨(R u12 Z574 12),(R Z2210 u35 35),Z3868,(R Z5701 u112 112)⟩,⟨(R u24 Z1002 24),(R u113 Z2558 113),Z4447,Z6432⟩,⟨(R u24 Z1207 24),(R Z3046 u124 124),(R Z4893 u72 72),(R (R Z7106 u64 64) u71 71)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R u29 Z1568 29),Z3574,Z5417⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z3998 u72 72),(R Z5960 u71 71)⟩,⟨(R Z1038 u88 88),(R u120 Z2661 120),(R Z4599 u102 102),(R Z6556 u119 119)⟩,⟨Z1330,(R u45 (R u29 Z3121 29) 45),(R (R Z5217 u79 79) u112 112),Z7559⟩⟩,⟨⟨(R Z323 u39 39),Z1735,Z3718,(R Z5501 u112 112)⟩,⟨Z931,(R u45 Z2398 45),(R (R Z4215 u79 79) u100 100),Z6084⟩,⟨(R u24 Z1108 24),(R Z2785 u102 102),(R (R Z4769 u72 72) u79 79),Z6680⟩,⟨Z1382,(R Z3234 u64 64),(R Z5252 u79 79),Z1382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13468 ok13468)
