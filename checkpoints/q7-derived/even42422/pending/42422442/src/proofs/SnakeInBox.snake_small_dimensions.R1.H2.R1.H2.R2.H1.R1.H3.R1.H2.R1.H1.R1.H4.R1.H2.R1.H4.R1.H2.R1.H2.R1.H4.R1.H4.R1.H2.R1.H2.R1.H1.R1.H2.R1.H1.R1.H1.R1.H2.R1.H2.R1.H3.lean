import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 17180262408) (lf 57349)) (node (lf 1466531) (lf 1135014321366990912) (lf 140748628820006) (lf 1466531)) (node (lf 8389107741) (lf 774711500119310376) (lf 8389107741) (lf 8389107741)) (node (lf 2056415) (lf 1130533258238197772) (lf 2056415) (lf 2056415))) (node (node (lf 42334217805837) (lf 3473751) (lf 7969732107153134878732) (lf 42334217805837)) (node (lf 1044936279962468516) (lf 6641539518842936737816) (lf 140753461166128) (lf 1044936279962468516)) (node (lf 98531217821735768159698950) (lf 954857684640268332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 137999849750566) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235091) (lf 107212584894488) (lf 8560117990604973473806) (lf 117108257235091)) (node (lf 12148170899) (lf 6346436651858344083484) (lf 8707908146763358076998) (lf 12148170899)) (node (lf 61028331806791) (lf 112162266251316) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484331) (lf 1130533262130511942) (lf 16980484331) (lf 16980484331))) (node (node (lf 5972893705) (lf 878300894658461736) (lf 1098960780235505686) (lf 5972893705)) (node (lf 35737953558569) (lf 8264898036627138740254) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215052822) (lf 138552156323916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805189939383) (lf 882783596853706760) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1098986069003108360) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1597512) (lf 9076770953051996094502) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 7527082322370501181480) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1062934733740933134) (lf 6241755165) (lf 6241755165))) (node (node (lf 5301854223) (lf 3309923) (lf 8560172032700990390284) (lf 5301854223)) (node (lf 59926672416805) (lf 6420241640352802766872) (lf 9002947957855609290808) (lf 59926672416805)) (node (lf 57729259986953) (lf 9297969756748374245422) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 138001863180336) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957683957892) (lf 774708756574732316) (lf 1153035863346249742) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 6715425576528734748700) (lf 1153049061915164752) (lf 101716973740197)) (node (lf 12396644407632502292552) (lf 12214403126) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 61030076637231) (lf 1044953871208480856) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1286299) (lf 1008900880973979692) (lf 7969930271034297679894) (lf 1286299)) (node (lf 106115288719541) (lf 7822203200455068467230) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 85221546491912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7047159865) (lf 1044916484389896200) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 882795696851353733) (lf 3522881) (lf 1107999865461932040) (lf 882795696851353733)) (node (lf 6715398561535624495238) (lf 1008922871206674499) (lf 891820483057057840) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 954855485617012776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054815) (lf 140754333892628) (lf 6376054815) (lf 6376054815))) (node (node (lf 3288457225) (lf 3449251) (lf 1153051256375050252) (lf 3288457225)) (node (lf 1062952877763625100) (lf 98966247473176) (lf 8707755023276515573828) (lf 1062952877763625100)) (node (lf 15772262603) (lf 1135002771931070510) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 1130511270958104632) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782161559) (lf 963877533110681628) (lf 738671705970737172) (lf 118209782161559)) (node (lf 1499191) (lf 7822284264148849655836) (lf 9076897090125446414440) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 12885540928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130857723298000) (lf 1099008061853302892) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 86441664369572064459407374) (lf 864790095440904244) (lf 8707610890496253411364) (lf 86441664369572064459407374)) (node (lf 499739) (lf 8264961087021922041886) (lf 499739) (lf 499739)) (node (lf 6510288981) (lf 107762541953032) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 747687700647411720) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 891803995751956615) (lf 3391821) (lf 140753863868424) (lf 891803995751956615)) (node (lf 31339370061861) (lf 16913031292) (lf 1071971067906097200) (lf 31339370061861)) (node (lf 97926090784102505085681668) (lf 7527055302971760164908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 90170355744804) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1543675923) (lf 734173610880778264) (lf 7969741115451901263886) (lf 1543675923)) (node (lf 1071952929991475342) (lf 9298113859841822457880) (lf 1153049061109858372) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 8264961099116549947444) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282128667113555558440) (lf 1044942876092203076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13745439023113) (lf 86866250981406) (lf 8560226080294565445652) (lf 13745439023113)) (node (lf 101717107859607) (lf 112160655638556) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1135023662652096584) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 747674506507681800) (lf 8389566517) (lf 8389566517))) (node (node (lf 6510092319) (lf 12215148598) (lf 1153030367264423972) (lf 6510092319)) (node (lf 1466539) (lf 1134993975838097438) (lf 1466539) (lf 1466539)) (node (lf 123159866687640) (lf 138005219033096) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211529) (lf 936839987327189000) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 972878680487821320) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 112161125400648) (lf 7674728331454972461094) (lf 88255274414891845003001860)) (node (lf 16980123837) (lf 6715398561528040243240) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 140754333827084) (lf 2056395) (lf 2056395))) (node (node (lf 95118293049477) (lf 3391835) (lf 828739301008605196) (lf 95118293049477)) (node (lf 127555698237604) (lf 8264852997332330070040) (lf 7305793459875714990136) (lf 127555698237604)) (node (lf 126457193447558) (lf 7896125292435443646508) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315726437) (lf 1130517866820010022) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 7969876223440722624526) (lf 99516339658901)) (node (lf 16308920467) (lf 7527028272577902870556) (lf 1153051260267364422) (lf 16308920467)) (node (lf 100948774286038799349235726) (lf 9298113875234985246772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 140750777180230) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 101715094462613) (lf 1135014319756378152) (lf 7674674279463350894614) (lf 101715094462613)) (node (lf 3825655849) (lf 7084324430306089467934) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881991) (lf 15033172046) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 1044913185854963720) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 972886377069330440) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1008918473160097859) (lf 1153052357631524902) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 98967321215016) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 1130485979774369812) (lf 16980386013) (lf 16980386013))) (node (node (lf 96217938911367) (lf 3309929) (lf 8707754992490189996044) (lf 96217938911367)) (node (lf 90673421238059478307651596) (lf 6641611576436974796824) (lf 9002983986652628320312) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 8264961095818015064110) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 138002668585008) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836387863) (lf 878300893853155356) (lf 9076770939857856561166) (lf 47830836387863)) (node (lf 103916265447573) (lf 9297969746852769595420) (lf 9076897076931306881104) (lf 103916265447573)) (node (lf 5839167571) (lf 116560447045686) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 1130534362850115672) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286173) (lf 11544059948) (lf 1153035863883120662) (lf 1286173)) (node (lf 106115288719513) (lf 95668115193886) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 85222083428360) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 747680004065902600) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 1098997064119549960) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 1098986069003108400) (lf 8486322024707295297670)) (node (lf 140750441906360) (lf 11274879016) (lf 140750441906360) (lf 140750441906360)) (node (lf 14967038111) (lf 1130504671606538262) (lf 14967038111) (lf 14967038111))) (node (node (lf 5436219407) (lf 3219847) (lf 7305586271203111387150) (lf 5436219407)) (node (lf 61026184060967) (lf 864774696171208728) (lf 7969930296323065118788) (lf 61026184060967)) (node (lf 59928551710789) (lf 963865983540903982) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 1130531062167699512) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488007) (lf 10940022812) (lf 972858889278455828) (lf 100615985488007)) (node (lf 65424633159703) (lf 105563585773596) (lf 1153056760509939822) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 8265105220901695832128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 1130538762373087342) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552459926) (lf 954862087988478004) (lf 882795691481890852) (lf 999903581552459926)) (node (lf 352283) (lf 7822284265248361283614) (lf 352283) (lf 352283)) (node (lf 5973385241) (lf 114359611817992) (lf 5973385241) (lf 5973385241)) (node (lf 9335178535360133824700) (lf 891802890870751240) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 639588116121894924) (lf 40134926082057)) (node (lf 57728185999397) (lf 6420169582758764707864) (lf 1044953867785797680) (lf 57728185999397)) (node (lf 125908377247941) (lf 7084360466799689891884) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1130512369127571492) (lf 1892581) (lf 1892581))) (node (node (lf 12013723795) (lf 774708756306296856) (lf 1153012773601722382) (lf 12013723795)) (node (lf 26941189365801) (lf 123155503644696) (lf 7969930297422576746566) (lf 26941189365801)) (node (lf 130306155323589) (lf 7822284277342989189172) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410071) (lf 107212987547678) (lf 8707836061681529323540) (lf 3825410071)) (node (lf 135801968320663) (lf 8265096193911231774748) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 15033172040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 891789696731021320) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 532509) (lf 918839888039215168) (lf 8707908128071660404772) (lf 532509)) (node (lf 2056363) (lf 9298113863140357341214) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 1130493675819008012) (lf 761883) (lf 761883)) (node (lf 3277079) (lf 1098969576328445960) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 1107986671322202120) (lf 1335431)) (node (lf 99517145063557) (lf 116553870278723) (lf 8560226090190170095654) (lf 99517145063557)) (node (lf 12684992669) (lf 783718699374067752) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 882790748645785614) (lf 6510321749) (lf 6510321749))) (node (node (lf 774704907278172292) (lf 3318163) (lf 972854491231944716) (lf 774704907278172292)) (node (lf 15772000427) (lf 6641584554839210524696) (lf 9076680890955053170744) (lf 15772000427)) (node (lf 48933166964805) (lf 116559775957036) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1062940781927301158) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136316053) (lf 1134990677303123992) (lf 7969885230639977381902) (lf 117110136316053)) (node (lf 31339638464533) (lf 774704902646890524) (lf 8560262142076933308496) (lf 31339638464533)) (node (lf 5436465229) (lf 123157382692916) (lf 5436465229) (lf 5436465229)) (node (lf 16980484301) (lf 1044949473161969744) (lf 16980484301) (lf 16980484301))) (node (node (lf 101165338640532) (lf 810742501865848876) (lf 7305793441184017317910) (lf 101165338640532)) (node (lf 4362543157) (lf 7895981169550786134046) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 123159530176596) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913369) (lf 140747017928712) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1098987168514752520) (lf 4630683653)) (node (lf 96218610196615) (lf 13691805772) (lf 891813885987192880) (lf 96218610196615)) (node (lf 864796144030826654) (lf 8264961092519480180776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 1130511268542185492) (lf 14832803997) (lf 14832803997))) (node (node (lf 95668115988618) (lf 3244399) (lf 8707800028486463782924) (lf 95668115988618)) (node (lf 103915460010125) (lf 7822203197156533583896) (lf 9076843020541638803512) (lf 103915460010125)) (node (lf 48933703852041) (lf 7822284274044454305838) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 129752774836272) (lf 1892455) (lf 1892455))) (node (node (lf 87421443301523) (lf 85766739353628) (lf 1153052356020912142) (lf 87421443301523)) (node (lf 134702591025301) (lf 7822239228152575868956) (lf 9003056061838852423768) (lf 134702591025301)) (node (lf 16309215443) (lf 954868679756546112) (lf 16309215443) (lf 16309215443)) (node (lf 17248936169) (lf 1062977065811017832) (lf 17248936169) (lf 17248936169))) (node (node (lf 121506572181645) (lf 819750800632234030) (lf 8707908120375079010326) (lf 121506572181645)) (node (lf 101716973658265) (lf 7822230222052832739358) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106603545) (lf 90170355646472) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 891795194289242120) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 1099005860212703240) (lf 4764917767)) (node (lf 22542605918217) (lf 1135030262339436640) (lf 972886377069330480) (lf 22542605918217)) (node (lf 680003) (lf 7896161319033439420456) (lf 680003) (lf 680003)) (node (lf 141302345490649) (lf 1130522263792844822) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 401421) (lf 3441021) (lf 6125057700878335901710) (lf 401421)) (node (lf 91276186993368266130636814) (lf 1008889885857742872) (lf 9076734940747651481668) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 116559910174766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 1130538758749208632) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 783715955963707422) (lf 7969822183543728963604) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 1008892084880998428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 138551351017536) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 1130538762775740532) (lf 16443662515) (lf 16443662515))) (node (node (lf 253981) (lf 1135006073083625524) (lf 1044925280483147812) (lf 253981)) (node (lf 1548467) (lf 10603790366) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 127553751547912) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248821441) (lf 1062939679260966920) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13624254603) (lf 3375445) (lf 7969633027961332547596) (lf 13624254603)) (node (lf 57727649128457) (lf 702645109988229144) (lf 1108004263508508720) (lf 57727649128457)) (node (lf 1026932878448541828) (lf 98967589650476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 1062939682415673380) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 819744752580083736) (lf 936826793187737614) (lf 29139004497941)) (node (lf 4362477615) (lf 6420178592157042720796) (lf 9002947965552190685254) (lf 4362477615)) (node (lf 121509793800333) (lf 954862082686779444) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 140750642962500) (lf 16040943819) (lf 16040943819))) (node (node (lf 48932092846103) (lf 1008913529518686238) (lf 9076843000750429503508) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 117658213859356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 1008918473160114252) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 1062926485121237000) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 794649) (lf 954868685058244672) (lf 1153055656032239652) (lf 794649)) (node (lf 4362575925) (lf 9298167906335885885470) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1130504670935449612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440927) (lf 108856349163528) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3178801) (lf 972885277557686280) (lf 1597579)) (node (lf 6641602578041397330052) (lf 138546787188803) (lf 1153035864956862502) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 95668786282536) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 936833944174329870) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980775231620) (lf 3490145) (lf 140746883989516) (lf 7527046286980775231620)) (node (lf 1417261) (lf 7822176175558769311768) (lf 8560181064089500958776) (lf 1417261)) (node (lf 57729796874311) (lf 123156845821996) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1130538757541249062) (lf 6778560549) (lf 6778560549))) (node (node (lf 6641530511650192507012) (lf 13087473688) (lf 8560226076996030562318) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 1153040265822011472) (lf 93089501971846011145191444)) (node (lf 53331750395977) (lf 9298023804341949300790) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1130534362313244752) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118759605084310) (lf 107213927022636) (lf 1153029266813255702) (lf 118759605084310)) (node (lf 35737953443865) (lf 6715398556030482104350) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804653068487) (lf 138552827412566) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986683961) (lf 882786895388639240) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 1044949469739221000) (lf 13221601413)) (node (lf 100617059360903) (lf 138551552344142) (lf 1062950674377408560) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 8265006128515753967656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826911) (lf 1062934734143586324) (lf 1826911) (lf 1826911))) (node (node (lf 122893) (lf 3482023) (lf 9002983962463372509196) (lf 122893)) (node (lf 1062952877763674276) (lf 7084360455804573614104) (lf 1153056756886061112) (lf 1062952877763674276)) (node (lf 99135164195684672269221896) (lf 95662746697774) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 138005219033136) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985504407) (lf 918841536836894748) (lf 6789077440436839301140) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 100066027552796) (lf 1153055659521900632) (lf 9002857885867424759956)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 15906709713) (lf 1130537662458789992) (lf 15906709713) (lf 15906709713))) (node (node (lf 990895282651873420) (lf 1135002774548742190) (lf 6789149506826970382372) (lf 990895282651873420)) (node (lf 864792845495992472) (lf 98966650126366) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401673) (lf 10402267144) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675216444) (lf 1062931982679457800) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 1108015258624950280) (lf 13355835527)) (node (lf 57727649128487) (lf 15033172035) (lf 140750776483888) (lf 57727649128487)) (node (lf 1728707) (lf 117659019165736) (lf 1728707) (lf 1728707)) (node (lf 141302345441489) (lf 1130537656955863062) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 663561) (lf 3383707) (lf 8781388847497343172622) (lf 663561)) (node (lf 131403384971407) (lf 963853888912998424) (lf 9076770969544670511172) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 123156980039726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 936856485035114564) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900678) (lf 819744752982736926) (lf 9002893894868871446548) (lf 7896026205551489900678)) (node (lf 135802102669491) (lf 7822338307344378200092) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 117653516173384) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 639588113840177160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362330137) (lf 13087703092) (lf 8560118002699601379364) (lf 4362330137)) (node (lf 1564851) (lf 112160789856286) (lf 1564851) (lf 1564851)) (node (lf 123159866687700) (lf 130852286480392) (lf 123159866687700) (lf 123159866687700)) (node (lf 3482023) (lf 91262686642184) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 3539285) (lf 5534689831825006821388) (lf 1155085)) (node (lf 128104447402149) (lf 9297861658262689251352) (lf 140753058463792) (lf 128104447402149)) (node (lf 47834058006599) (lf 7822284272944942678060) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515))) (node (node (lf 46732801122309) (lf 107212584845336) (lf 1107963581577953294) (lf 46732801122309)) (node (lf 11215908654132681343016) (lf 7822131141761518780444) (lf 8707836089169320017990) (lf 11215908654132681343016)) (node (lf 8707800064226900869260) (lf 918833285265195060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 1130522267014070342) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 31337759285257) (lf 10603749406) (lf 7305658333195195957270) (lf 31337759285257)) (node (lf 35737953558581) (lf 6346436652957855711262) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 9298113888429124780108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 738668406630367240) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 1008911876090257472) (lf 972868784883105830) (lf 319523)) (node (lf 4094074909) (lf 6641602578033813061672) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 972862741059141644) (lf 2056413) (lf 2056413)) (node (lf 3227941) (lf 129749620228104) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1106053) (lf 3260711) (lf 882806686598234120) (lf 1106053)) (node (lf 29140078370853) (lf 12886237248) (lf 8560118003799113007142) (lf 29140078370853)) (node (lf 12953559221) (lf 7895981175048344272936) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1130534357749841932) (lf 1728715) (lf 1728715))) (node (node (lf 95118293049483) (lf 3490135) (lf 747674507178983436) (lf 95118293049483)) (node (lf 127554691580068) (lf 7084261376612771282968) (lf 1108019656671526960) (lf 127554691580068)) (node (lf 127008023044231) (lf 1008900880974020652) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 1130504672680280102) (lf 1990819) (lf 1990819))) (node (node (lf 99516339626131) (lf 954852741401444376) (lf 9076626824669780443150) (lf 99516339626131)) (node (lf 16308936883) (lf 6641584557038233780252) (lf 9003056051943247773766) (lf 16308936883)) (node (lf 44535523106831) (lf 1008905279020580916) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726093) (lf 1130534361642156102) (lf 15906726093) (lf 15906726093))) (node (node (lf 5973155865) (lf 107213658587176) (lf 1107967979624464406) (lf 5973155865)) (node (lf 35737953558553) (lf 92369580261406) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748167) (lf 14227767374) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259798) (lf 891790796242665480) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 872488965) (lf 3473717) (lf 1107993268392067080) (lf 872488965)) (node (lf 1368103) (lf 112155421147203) (lf 8707908129171172032550) (lf 1368103)) (node (lf 4228243487) (lf 7822230227550390878248) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 140747018821646) (lf 8389369885) (lf 8389369885))) (node (node (lf 5301985295) (lf 3342691) (lf 1153029266142167052) (lf 5301985295)) (node (lf 59926672416781) (lf 6641602569237720039448) (lf 9076734934150581715000) (lf 59926672416781)) (node (lf 48933703852101) (lf 98967723868206) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 108862053597232) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309060) (lf 878296495806578716) (lf 8560262105793049591822) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 810733699665920028) (lf 9003074071839315427408) (lf 101716973740181)) (node (lf 15101206733) (lf 8265060179407863906358) (lf 15101206733) (lf 15101206733)) (node (lf 13503516619794991923246) (lf 1130531064315183192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302683) (lf 1008913530458210348) (lf 8707800033984021921814) (lf 1302683)) (node (lf 101717107974313) (lf 7895990176750040891422) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076770979996205891734) (lf 137998104625160) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338862694456) (lf 1062930883167813640) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1105927) (lf 3547567) (lf 140751447654408) (lf 1105927)) (node (lf 8486322024707362447522) (lf 1135023665269669972) (lf 936856480001851440) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 963862685005971496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6375989279) (lf 82466593529878) (lf 6375989279) (lf 6375989279))) (node (node (lf 5435940873) (lf 3506553) (lf 1153055654421626892) (lf 5435940873)) (node (lf 1433647) (lf 7084369463003828371480) (lf 9002902928456405270596) (lf 1433647)) (node (lf 13758980235) (lf 11677532206) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 1130512370469748792) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488019) (lf 1008913529384468508) (lf 1153011674492731412) (lf 100615985488019)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 1153055660595642472) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 8265096213702441074752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753462198480) (lf 1130537662727225452) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 122606218043535) (lf 864790088998453300) (lf 9002758795676143108132) (lf 122606218043535)) (node (lf 516147) (lf 100066161770526) (lf 516147) (lf 516147)) (node (lf 53332287332377) (lf 138001863180296) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345131196) (lf 90163174998024) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2751668233) (lf 3440973) (lf 140753998102536) (lf 2751668233)) (node (lf 26940786647049) (lf 5829873772398985314328) (lf 1098992666072973360) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 7895990184446622285868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564909264) (lf 137999715532836) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10134659219) (lf 711652308504789016) (lf 8560036925811680657422) (lf 10134659219)) (node (lf 1071961176664260750) (lf 116558433779736) (lf 1153051260133146692) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 100067638165556) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 1130531062973005892) (lf 15638257833) (lf 15638257833))) (node (node (lf 31337759301653) (lf 107212987498526) (lf 8707800032884510294036) (lf 31337759301653)) (node (lf 135802102669479) (lf 1008892084881047580) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 14227767368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852433461) (lf 76969035268104) (lf 7852433461) (lf 7852433461))) (node (node (lf 237593) (lf 12214362166) (lf 8560262117887677497380) (lf 237593)) (node (lf 1466523) (lf 10603839518) (lf 1466523) (lf 1466523)) (node (lf 123159866671256) (lf 17181138952) (lf 123159866671256) (lf 123159866671256)) (node (lf 3293449) (lf 972868784883023880) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1044936275599491080) (lf 1597573)) (node (lf 99517413531813) (lf 112155286896707) (lf 9002893904764476096550) (lf 99517413531813)) (node (lf 12685058221) (lf 7084333443002902364200) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 85221681004558) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093893) (lf 3440987) (lf 882782497342357516) (lf 112710479093893)) (node (lf 3154485291) (lf 9297870665461944008728) (lf 7674728341350577111096) (lf 3154485291)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 1130522264866586662) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108525703317) (lf 1008895936929988632) (lf 8560172033800502018062) (lf 117108525703317)) (node (lf 8929043885775664726162) (lf 7822176177757792567324) (lf 9076897071433748742214) (lf 8929043885775664726162)) (node (lf 1712209) (lf 116560312827956) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 140754334302278) (lf 16980484325) (lf 16980484325))) (node (node (lf 119307280507029) (lf 11275624488) (lf 7969822184643240591382) (lf 119307280507029)) (node (lf 3825655833) (lf 774706002158518302) (lf 3825655833) (lf 3825655833)) (node (lf 135804653084887) (lf 16912449614) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805122822326) (lf 1062927584632881160) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 1044943972181000200) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 9076897053841562697766) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 7084369471799921393704) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989))) (node (node (lf 783713206178758790) (lf 3195245) (lf 1153030365653811212) (lf 783713206178758790)) (node (lf 90673421238059478307602444) (lf 6715398552731947221016) (lf 9076770962947600744504) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 100067235512366) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 138003205521456) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 878301993364799516) (lf 8707908115977032499214) (lf 47832447000599)) (node (lf 134702859493557) (lf 98966515908636) (lf 1153055658985029712) (lf 134702859493557)) (node (lf 14430150867) (lf 9298167919530025418806) (lf 14430150867) (lf 14430150867)) (node (lf 16040960233) (lf 1130537661385048152) (lf 16040960233) (lf 16040960233))) (node (node (lf 1946329101) (lf 11543273516) (lf 8707836062781040951318) (lf 1946329101)) (node (lf 101717107875993) (lf 7084360459103108497438) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287348821) (lf 137998641561608) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 82466593488904) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 1108004263508508680) (lf 2617368583)) (node (lf 1384489) (lf 14228676692) (lf 1107993268392067120) (lf 1384489)) (node (lf 565315) (lf 8265060171711282511912) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297))) (node (node (lf 106505) (lf 3375485) (lf 7969669057857863204878) (lf 106505)) (node (lf 61026184060943) (lf 8265006119719660945432) (lf 8560226106682844512324) (lf 61026184060943)) (node (lf 59928820162629) (lf 1008901980485697582) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 1130533261190987832) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532423) (lf 10469531676) (lf 1098959680723877908) (lf 118208171532423)) (node (lf 93694038668630720082395158) (lf 918820090991411228) (lf 1153056760912593012) (lf 93694038668630720082395158)) (node (lf 119311307530437) (lf 117660629778496) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 140754334629998) (lf 7986913395) (lf 7986913395))) (node (node (lf 999903581552459918) (lf 954870335466537012) (lf 891802890870849572) (lf 999903581552459918)) (node (lf 1007659) (lf 8265006123018195828766) (lf 1007659) (lf 1007659)) (node (lf 6510288969) (lf 138002668584968) (lf 6510288969) (lf 6510288969)) (node (lf 17249050849) (lf 936838887815544840) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79791760605869319544422404) (lf 3408207) (lf 7231763265011608305676) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 6715317487938654404632) (lf 1062968266563715120) (lf 57727112224777)) (node (lf 117111747289221) (lf 810742495758942252) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 1130522264732368932) (lf 1925349) (lf 1925349))) (node (node (lf 14161207443) (lf 878296495538143256) (lf 828740400520232974) (lf 14161207443)) (node (lf 35737416622125) (lf 138548666662936) (lf 8560226107782356140102) (lf 35737416622125)) (node (lf 114912724033677) (lf 8265006135112823734324) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 1130537660042870852) (lf 16040960235) (lf 16040960235))) (node (node (lf 5972893719) (lf 954849988058832926) (lf 9002983966861419020308) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 9298113862040845713436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 16912449608) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 936825693675814920) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 794653) (lf 918839882200670272) (lf 9003056033251550101540) (lf 794653)) (node (lf 2056347) (lf 116558836432926) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 1130494775330652172) (lf 778323) (lf 778323)) (node (lf 3522841) (lf 140748628738056) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 140749836845064) (lf 1597575)) (node (lf 125906229469349) (lf 116561319460936) (lf 8707800042780114944038) (lf 125906229469349)) (node (lf 16980091053) (lf 7822203205952626606120) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 882783600545136654) (lf 6510321741) (lf 6510321741))) (node (node (lf 918820095354028164) (lf 3375457) (lf 1044912086343614476) (lf 918820095354028164)) (node (lf 11745452171) (lf 6715371531134182948888) (lf 1153029269094957112) (lf 11745452171)) (node (lf 57729259987013) (lf 8265105209906579554348) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1130533259983028262) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339626117) (lf 1135014318682636312) (lf 8560181040999756775438) (lf 99516339626117)) (node (lf 64325255864357) (lf 7895981168451274506268) (lf 8707836094666878156880) (lf 64325255864357)) (node (lf 53331750412361) (lf 138550545711156) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 1130531063778312272) (lf 16980484269) (lf 16980484269))) (node (node (lf 118757524684948) (lf 864785690951942188) (lf 7674728322658879438870) (lf 118757524684948)) (node (lf 31339638497305) (lf 8264916051025648255006) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415255) (lf 138552693194836) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913337) (lf 675621309442588680) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 1107994367903711240) (lf 4630814725)) (node (lf 127005338443943) (lf 117653516173379) (lf 936849882931986480) (lf 127005338443943)) (node (lf 1581121) (lf 100066832859176) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 1130517865612050452) (lf 16980353229) (lf 16980353229))) (node (node (lf 95668115988614) (lf 3285391) (lf 9076734909961325903884) (lf 95668115988614)) (node (lf 130304812884133) (lf 9297942723055982067736) (lf 1153049060304551992) (lf 130304812884133)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 138004547862576) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615582834835) (lf 107212853280796) (lf 1153055654555844622) (lf 100615582834835)) (node (lf 134702322458773) (lf 7896026204447548293148) (lf 9076843038133824847960) (lf 134702322458773)) (node (lf 14430134419) (lf 1008911876090298432) (lf 14430134419) (lf 14430134419)) (node (lf 16040927441) (lf 1130533264412213352) (lf 16040927441) (lf 16040927441))) (node (node (lf 846763051944411276) (lf 864786796906020910) (lf 9076843001849941131286) (lf 846763051944411276)) (node (lf 106115288604825) (lf 7896017198347805163550) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348809) (lf 137999715434504) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 936831191234035720) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 1108013059601661960) (lf 4765048839)) (node (lf 57727112241189) (lf 1135030259721961539) (lf 1044943972181000240) (lf 57727112241189)) (node (lf 1614019) (lf 8265096200508301541416) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 1130531059885998102) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 663565) (lf 3473789) (lf 738668407435853838) (lf 663565)) (node (lf 91277957943850287122169894) (lf 10201137176) (lf 1153035866970128452) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 8265105211006091182126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 140754334187576) (lf 16040911015) (lf 16040911015))) (node (node (lf 7895918115861830975622) (lf 810737553727979550) (lf 1153022669609173012) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 1134992876326420508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007239381) (lf 112155421147208) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880275) (lf 140754334679156) (lf 16577880275) (lf 16577880275))) (node (node (lf 4362330141) (lf 1135014320561684532) (lf 1098968476816900132) (lf 4362330141)) (node (lf 1548459) (lf 7896125284738862252062) (lf 1548459) (lf 1548459)) (node (lf 119311441764505) (lf 138004279394312) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304157438144) (lf 1098968476816801800) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11476787339) (lf 3391829) (lf 8559928838321111941132) (lf 11476787339)) (node (lf 57728185999369) (lf 7822122132363240767512) (lf 140751984590896) (lf 57728185999369)) (node (lf 1026937276495052932) (lf 8264961094718503436332) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 1130533259848810532) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 864780748853870616) (lf 972855590743572494) (lf 46731190542357)) (node (lf 3288703017) (lf 7084261378811794538524) (lf 9076734941847163109446) (lf 3288703017)) (node (lf 130305886822541) (lf 1008905279020531764) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 140754334285892) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677893641) (lf 1134993975838007326) (lf 1153051256911921172) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1135019264605536332) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 1098955282677071880) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6510092313) (lf 954868679756505152) (lf 828753594659766310) (lf 6510092313)) (node (lf 4362575917) (lf 123155906297886) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1130511268005314572) (lf 1827037) (lf 1827037)) (node (lf 3473695) (lf 114354578391048) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1044942872669356040) (lf 1335443)) (node (lf 8412526040113757855906) (lf 138551552344136) (lf 8560262118987189125158) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 6715425583125804515368) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 1130517865209397262) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828892453707908) (lf 3514795) (lf 7674674273965792755724) (lf 918828892453707908)) (node (lf 26941055131685) (lf 7895963151853741735960) (lf 9076689898154307928120) (lf 26941055131685)) (node (lf 44535120453641) (lf 138550008840236) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 140754334040102) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822122132367603810436) (lf 878288799225069596) (lf 8707800029585975410702) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 7895990175650529263644) (lf 8707908152260916215888) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 105565330604086) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 1130537660848177232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118759605084308) (lf 918828892922937388) (lf 7674737329858134196246) (lf 118759605084308)) (node (lf 4362543145) (lf 7084333437505344225310) (lf 4362543145) (lf 4362543145)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597337) (lf 891794094777597960) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 1062963868517138440) (lf 11074183301)) (node (lf 127005875364007) (lf 639043) (lf 1098979471933243440) (lf 127005875364007)) (node (lf 141300197744825) (lf 9298023796645367906344) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338135) (lf 1130534358286712852) (lf 6510338135) (lf 6510338135))) (node (node (lf 3288457229) (lf 3252619) (lf 8707908114877520871436) (lf 3288457229)) (node (lf 1062944631225090188) (lf 7527082313574408159256) (lf 7674737355146901635140) (lf 1062944631225090188)) (node (lf 99135754527527676485877768) (lf 954858784151896110) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986864231) (lf 17180262427) (lf 7986864231) (lf 7986864231))) (node (node (lf 118208171548823) (lf 85767142006812) (lf 7674521155976508391444) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 864776895194464284) (lf 1153056759033544792) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 112163071557696) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248919761) (lf 1130538761970434152) (lf 17248919761) (lf 17248919761))) (node (node (lf 8117414155484147122316) (lf 11678277678) (lf 7305658340891777351716) (lf 8117414155484147122316)) (node (lf 833265998702641304) (lf 7084369466302363254814) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48934106505241) (lf 16844718088) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050138345532) (lf 1098960780235292680) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 140753326931976) (lf 11208417415)) (node (lf 31338833174537) (lf 15033983072) (lf 972891874627551280) (lf 31338833174537)) (node (lf 1613893) (lf 123156577386536) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 140754333909014) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5436219401) (lf 116561319460899) (lf 1153011674090078222) (lf 5436219401)) (node (lf 131403384938639) (lf 10201186328) (lf 1153040265016705092) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 138550143057966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 1130517868833275972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 7674737328758622568468) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 7896125283639350624284) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 123151745400904) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 666609712007053320) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 864791194952532022) (lf 8707691955289546227748) (lf 6509813785)) (node (lf 1564843) (lf 954849988058923038) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638552) (lf 138004682096648) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3547567) (lf 828753594659684360) (lf 3547567) (lf 3547567)))) (node (node (node (lf 3020136461) (lf 3359063) (lf 1153002877862707212) (lf 3020136461)) (node (lf 128105521160359) (lf 85772107743256) (lf 1099008059235991600) (lf 128105521160359)) (node (lf 98530627489893313900199942) (lf 8265006130714777223212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 140748495478820) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 918817891968114712) (lf 140747018207246) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 7895918118056491204636) (lf 8781623065464292442182) (lf 1466419)) (node (lf 8707854109071898132620) (lf 7822338320538517733428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 1044943975603830854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945329673) (lf 13087522846) (lf 828744798566744086) (lf 48929945329673)) (node (lf 31339772813353) (lf 6420223629252828135454) (lf 31339772813353) (lf 31339772813353)) (node (lf 103366625961301253300994070) (lf 116561923440716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 747675606019325960) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1044926379994775590) (lf 1351843)) (node (lf 8389107765) (lf 7084324435803647606824) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 1130522263121756172) (lf 1810587) (lf 1810587)) (node (lf 3260709) (lf 130849266073608) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 1138821) (lf 3309863) (lf 891813885987192840) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 12885450816) (lf 9076626837863919976486) (lf 88253503491431971867082756)) (node (lf 12953559213) (lf 8264916056523206393896) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1130537656284774412) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093899) (lf 3539287) (lf 8560036924712169029644) (lf 112710479093899)) (node (lf 1044936279962468516) (lf 711652309242986520) (lf 140753863868464) (lf 1044936279962468516)) (node (lf 126458200121538) (lf 11543314476) (lf 126458200121538) (lf 126458200121538)) (node (lf 8929278100447367282850) (lf 1130511269750145062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525670547) (lf 954846689523949592) (lf 7305793436785970806798) (lf 117108525670547)) (node (lf 12282388627) (lf 7084306414808068325404) (lf 9076843028238220197958) (lf 12282388627)) (node (lf 61028331806735) (lf 12080234548) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726061) (lf 1130537660177088582) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846089) (lf 1008898686447255592) (lf 140747555078166) (lf 48932092846089)) (node (lf 4362543159) (lf 6420241643651337650206) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415315) (lf 14362001486) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805928259766) (lf 936826793187459080) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 140750642249736) (lf 1409359877)) (node (lf 30239724216359) (lf 112163272900684) (lf 9003056034351061729318) (lf 30239724216359)) (node (lf 12953575607) (lf 8264952085320225423400) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 140754333843470) (lf 15101305045) (lf 15101305045))) (node (node (lf 43433863667727) (lf 3178857) (lf 7674737324360576057356) (lf 43433863667727)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 1153035866164822072) (lf 59926403915789)) (node (lf 57729796874309) (lf 819750794525327406) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 138001997414448) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 783715955829489692) (lf 8707836058382994440206) (lf 1237015)) (node (lf 134702591025331) (lf 7527082315773431414812) (lf 1153051260938453072) (lf 134702591025331)) (node (lf 15034097868) (lf 112162400469046) (lf 15034097868) (lf 15034097868)) (node (lf 16040943791) (lf 1062968269717995608) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269907) (lf 1135001675037114412) (lf 9002947939163911618582) (lf 1269907)) (node (lf 101717107974297) (lf 8264925058224903012382) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061472918) (lf 85221680726024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338057388088) (lf 1098959680723648520) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1044953867785797640) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 1135023662652096579) (lf 972885277557686320) (lf 8486285992611741450374)) (node (lf 140750441922748) (lf 1008898681950765096) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101321431) (lf 82471626866710) (lf 15101321431) (lf 15101321431))) (node (node (lf 401423) (lf 3539321) (lf 1153056753933271052) (lf 401423)) (node (lf 26941189349415) (lf 8264961083723387158552) (lf 9076689904751377694788) (lf 26941189349415)) (node (lf 1053954476615417994) (lf 8265060175009817395246) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 1130517868027969592) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 1134992876326379548) (lf 828743699055116308) (lf 118208171532435)) (node (lf 65424767508519) (lf 8265006121918684200988) (lf 1153056760107286632) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 9298113881832055013440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753462165712) (lf 140754334613612) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 855771350710796430) (lf 918833285130903604) (lf 1153012775078117412) (lf 855771350710796430)) (node (lf 516139) (lf 7527136360068471586846) (lf 516139) (lf 516139)) (node (lf 5973385289) (lf 108862053597192) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 828752495148040200) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4899151881) (lf 3457357) (lf 6051171644292049518604) (lf 4899151881)) (node (lf 57727649128485) (lf 6198808653873847435288) (lf 1107999865461932080) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 8264925065921484406828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214430691536) (lf 1130504672546062372) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 8781397854696597929998) (lf 12013707411)) (node (lf 1071961176664227982) (lf 117657945423896) (lf 1153055658179723332) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 7527136372163099492404) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241449) (lf 1062957274601717828) (lf 15638241449) (lf 15638241449))) (node (node (lf 48929945346069) (lf 918821190502998046) (lf 9002947938064399990804) (lf 48929945346069)) (node (lf 135802102669463) (lf 10469621788) (lf 135802102669463) (lf 135802102669463)) (node (lf 8117540287063797563540) (lf 14362001480) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 828739301008310280) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4362313753) (lf 13087719478) (lf 8707836070477622345764) (lf 4362313753)) (node (lf 2056371) (lf 7896161313535881281566) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 17181925384) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 1044926379994693640) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3522857) (lf 1071957873766367240) (lf 1138823)) (node (lf 95119098552453) (lf 112163272884296) (lf 7674737338654227218470) (lf 95119098552453)) (node (lf 12685058205) (lf 783718698971414568) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 137998239137806) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552835717) (lf 3473755) (lf 891789696731316236) (lf 112711552835717)) (node (lf 11745468587) (lf 86871619387416) (lf 7969876246530466807864) (lf 11745468587)) (node (lf 1035945575395639430) (lf 112161729380396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1044926383417786406) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190661) (lf 1008913529116033048) (lf 8707745986390446866446) (lf 99516071190661)) (node (lf 1482805) (lf 8264898035527627112476) (lf 1153055658313941062) (lf 1482805)) (node (lf 44535523156041) (lf 117659824472116) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 972891879123910736) (lf 15906676941) (lf 15906676941))) (node (node (lf 119309428007063) (lf 13087604776) (lf 9076626829067826954262) (lf 119309428007063)) (node (lf 35737953542185) (lf 7527046288075924013086) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610110881943) (lf 117661971955796) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 1098956382188716040) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 1062958370958917640) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1135019264605519939) (lf 1153055656166457382) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 819747495990444072) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 137998641790996) (lf 14832804045) (lf 14832804045))) (node (node (lf 86871016292486) (lf 3244397) (lf 7969930265536739541004) (lf 86871016292486)) (node (lf 95119232770189) (lf 7084333434206809341976) (lf 1153040264211398712) (lf 95119232770189)) (node (lf 57729259970569) (lf 7527136368864564609070) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 127553751547952) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447049751) (lf 864780749122306076) (lf 9076842997451894620174) (lf 47832447049751)) (node (lf 101716973625493) (lf 7084369465202851627036) (lf 1153056758496673872) (lf 101716973625493)) (node (lf 16309199059) (lf 123157516910646) (lf 16309199059) (lf 16309199059)) (node (lf 17248936173) (lf 1130538760896692312) (lf 17248936173) (lf 17248936173))) (node (node (lf 85837127663780156267462668) (lf 13087637548) (lf 9076770944255903072278) (lf 85837127663780156267462668)) (node (lf 106115288703145) (lf 7527082316872943042590) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106603593) (lf 85222217662472) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072827) (lf 828744798566531080) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 140751984590856) (lf 4764852231)) (node (lf 26940786663461) (lf 14362001475) (lf 140750642249776) (lf 26940786663461)) (node (lf 581699) (lf 112161460944936) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1130512368188047382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3288440841) (lf 3391869) (lf 9076473702282449567758) (lf 3288440841)) (node (lf 61026049810471) (lf 105563317338136) (lf 8707800059272789360708) (lf 61026049810471)) (node (lf 44535388872717) (lf 11677581358) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 1130534360702631992) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782210711) (lf 13087506460) (lf 140747420860436) (lf 118209782210711)) (node (lf 93696104730989123407855654) (lf 954848888547246108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 9298167925027583557696) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 1108019656671526939) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 1008905283517022260) (lf 936838887815643172) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 105563719991326) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288921) (lf 118757658394632) (lf 6510288921) (lf 6510288921)) (node (lf 17249050817) (lf 972867685371379720) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597722763) (lf 3457359) (lf 7305550241306580729868) (lf 9597722763)) (node (lf 31339370061833) (lf 7084252369413516525592) (lf 1071975465952673840) (lf 31339370061833)) (node (lf 1026937276964839618) (lf 7822230229749414133804) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885))) (node (node (lf 7748434236364146507923) (lf 783715955561054232) (lf 882783596853985294) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 6198817663272125448220) (lf 8707800060372300988486) (lf 3288719405)) (node (lf 130306155323533) (lf 9298023803242437673012) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 1107993270875504708) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301641) (lf 954870333990141982) (lf 1153040261795479572) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 116558702215196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 954875276826361932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 972854491231649800) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6510092317) (lf 918841539252813888) (lf 1153049058962374692) (lf 6510092317)) (node (lf 9224227824150015983770) (lf 8265105202209998159902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 85221546786828) (lf 778315) (lf 778315)) (node (lf 3522845) (lf 101158828245000) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 891820483057057800) (lf 1204363)) (node (lf 99517413499013) (lf 117660831105096) (lf 8781587019075087368230) (lf 99517413499013)) (node (lf 16980091037) (lf 7895990182247599030312) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 1130511268139532302) (lf 8389402717) (lf 8389402717))) (node (node (lf 918828891447050372) (lf 3408225) (lf 1062926485121531916) (lf 918828891447050372)) (node (lf 15772016811) (lf 7084306412609045069848) (lf 7674737348549831868472) (lf 15772016811)) (node (lf 40136939708425) (lf 117659287601196) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1130534359494672422) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108525670533) (lf 10939990040) (lf 9076689875064563744782) (lf 117108525670533)) (node (lf 64325255864341) (lf 8264916049926136627228) (lf 9002983999846767853648) (lf 64325255864341)) (node (lf 5436465225) (lf 7822284278442500816950) (lf 5436465225) (lf 5436465225)) (node (lf 15906480301) (lf 1062963871671484496) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850667668) (lf 878307491996762156) (lf 8707745990788493377558) (lf 972878684850667668)) (node (lf 3825639465) (lf 94568603549726) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815065) (lf 81367081844744) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 140750776483848) (lf 10000375941)) (node (lf 100616656707719) (lf 123151745400899) (lf 972878680487821360) (lf 100616656707719)) (node (lf 4362575921) (lf 7527136365566029725736) (lf 4362575921) (lf 4362575921)) (node (lf 14832738461) (lf 1130522263658627092) (lf 14832738461) (lf 14832738461))) (node (node (lf 783713206178758790) (lf 3309935) (lf 1153035863212032012) (lf 783713206178758790)) (node (lf 130303739076749) (lf 95667712540696) (lf 9076897063737167347768) (lf 130303739076749)) (node (lf 57730333745161) (lf 105564793733166) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 138004682096688) (lf 7986815079) (lf 7986815079))) (node (node (lf 118207768879251) (lf 918823944650850332) (lf 1153056754067488782) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 8264961085922410414108) (lf 1153049062452035672) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 12885491776) (lf 16309182611) (lf 16309182611)) (node (lf 17248936145) (lf 1130534363923857512) (lf 17248936145) (lf 17248936145))) (node (node (lf 990878240020267148) (lf 107214061289518) (lf 1153049058022850582) (lf 990878240020267148)) (node (lf 7084382990303170461848) (lf 8264952079822667284510) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510288983) (lf 91269867290632) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347548) (lf 972859988789870600) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 140753058463752) (lf 10134610055)) (node (lf 31339370061863) (lf 1135030264486920288) (lf 1098987168514752560) (lf 31339370061863)) (node (lf 1630403) (lf 9298113868637915480104) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 1062934734277804054) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5436219405) (lf 3506557) (lf 7305649321597894688782) (lf 5436219405)) (node (lf 96218744414351) (lf 918817892102406168) (lf 8560262135479863541828) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 117659421818926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781959) (lf 891820488761327684) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900690) (lf 810734798842003486) (lf 7305793440084505690132) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 10469572636) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 954875276826345544) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880243) (lf 140753998143606) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509813789) (lf 12080930868) (lf 1107975676205858852) (lf 6509813789)) (node (lf 1548443) (lf 8265060166213724373022) (lf 1548443) (lf 1548443)) (node (lf 123709622509721) (lf 129752774836232) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 1107975676205760520) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624270987) (lf 3424597) (lf 8707502790911056789516) (lf 13624270987)) (node (lf 89464347826477860678565896) (lf 7895909108658213191704) (lf 1062977062656868400) (lf 89464347826477860678565896)) (node (lf 8412670172895966150788) (lf 100067101294636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 1130534359360454692) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 878307490654584856) (lf 1044913185855242254) (lf 46732801155093)) (node (lf 4362477613) (lf 7526983236581629083676) (lf 1153035867104346182) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 1135006070465953844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 936857584546742342) (lf 15772246187) (lf 15772246187))) (node (node (lf 3825410069) (lf 1135014319085289502) (lf 1153055654958497812) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 123155772080156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 13690847308) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 1107962482066030600) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 794689) (lf 963877535526600768) (lf 891803990382477350) (lf 794689)) (node (lf 8389140541) (lf 138549069316126) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 1130512367516958732) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 118753161773064) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 1062957271447273480) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1335368) (lf 8707836071577133973542) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 7084360464600666636328) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 1044920335231418382) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3162467) (lf 8707691942095406694412) (lf 1171471)) (node (lf 59926403964965) (lf 8264898033328603856920) (lf 1153030368606601272) (lf 59926403964965)) (node (lf 57730333745223) (lf 810743595270570030) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 138001057775664) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309074) (lf 756694358065217564) (lf 9002947934765865107470) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 8264925057125391384604) (lf 9003056057440805912656) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 963870381587365942) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 1130538760359821392) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 237595) (lf 918841537910636588) (lf 9076689879462610255894) (lf 237595)) (node (lf 4362543129) (lf 7527055295275178770462) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571270) (lf 16844718107) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597305) (lf 936830091722391560) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 1071971067906097160) (lf 13221666949)) (node (lf 127005338427527) (lf 1597518) (lf 1107986671322202160) (lf 127005338427527)) (node (lf 141300197728441) (lf 105564391079976) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510338127) (lf 1130537656821645332) (lf 6510338127) (lf 6510338127))) (node (node (lf 5435940877) (lf 3375481) (lf 1153049057351761932) (lf 5435940877)) (node (lf 1062952877763674252) (lf 810731501045317656) (lf 7969885260326791331908) (lf 1062952877763674252)) (node (lf 1663051) (lf 963865983540854830) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 17181138992) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834823) (lf 107212853329948) (lf 7969669061156398088212) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 7527136358968959959068) (lf 9003074085033454960744) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 1008911876090347584) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248886993) (lf 140754334580840) (lf 17248886993) (lf 17248886993))) (node (node (lf 1302559) (lf 11677491246) (lf 7969741127546529169444) (lf 1302559)) (node (lf 864792845495894168) (lf 7527091324072197799966) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973401625) (lf 101165472088072) (lf 5973401625) (lf 5973401625)) (node (lf 114852565098911132447113276) (lf 1107967979624251400) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3490121) (lf 1108016358136594440) (lf 13355901063)) (node (lf 57728185999399) (lf 16912769148) (lf 1044949469739221040) (lf 57728185999399)) (node (lf 46734412161093) (lf 138549740404776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 747687708499165220) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 663601) (lf 702645109250031640) (lf 747675606690611214) (lf 663601)) (node (lf 855780147877691534) (lf 7896161310237346398232) (lf 8707908145663846449220) (lf 855780147877691534)) (node (lf 114912724082885) (lf 7084369478396991160372) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 972885282054144068) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 864777994370547742) (lf 8560181044298291658772) (lf 1253401)) (node (lf 105015777091735) (lf 8265060165114212745244) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206597) (lf 639048) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566579) (lf 675616911396012040) (lf 8389566579) (lf 8389566579))) (node (node (lf 532511) (lf 107214598111286) (lf 8560181053094384680996) (lf 532511)) (node (lf 1564827) (lf 963857187447881758) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638552) (lf 138005084798984) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3383707) (lf 882796790993436680) (lf 3383707) (lf 3383707)))) (node (node (node (lf 5167620109) (lf 3408215) (lf 738667307924226060) (lf 5167620109)) (node (lf 128105521160357) (lf 6198817661073102192664) (lf 1108015258624950320) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 105564659515436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 140754334023716) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657363) (lf 918841536568459288) (lf 7674674275065304383502) (lf 86321931657363)) (node (lf 3691421747) (lf 8264852999531353325596) (lf 9076770970644182138950) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 8265060178308352278580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 1130531063107223622) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 48932092846101) (lf 774711505823563816) (lf 891795194289455126) (lf 48932092846101)) (node (lf 31339772813337) (lf 7084306415907579953182) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151126) (lf 117661435084876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 78068546912264) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 1135012670153392192) (lf 1098969576328527910) (lf 1368227)) (node (lf 4094009373) (lf 774711499716657192) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 1130531059214909452) (lf 1827027) (lf 1827027)) (node (lf 3309861) (lf 134148203610120) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1204357) (lf 3326247) (lf 936849882931986440) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 13087801408) (lf 7305793449980110340134) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 94569274638376) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 1130538755796418572) (lf 1728667) (lf 1728667))) (node (node (lf 112711552835723) (lf 3359067) (lf 8707610877302113878028) (lf 112711552835723)) (node (lf 127555698237606) (lf 7895918115857467949080) (lf 140753998102576) (lf 127555698237606)) (node (lf 117661100425350) (lf 7822338316140471222316) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657349) (lf 954870333587488792) (lf 7674728318260832927758) (lf 86321931657349)) (node (lf 16308953267) (lf 756690504137375772) (lf 1153049061244076102) (lf 16308953267)) (node (lf 61028197523471) (lf 8265096207105371308084) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 1130538759688732742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84628054252196339615170568) (lf 1134999476013858856) (lf 7305739397988488773654) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 6641602572536254922782) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441748119) (lf 1135030259721961550) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928128694) (lf 972855590743293960) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 936857579513495560) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 954875276826345539) (lf 1153049059096592422) (lf 88858040197222780681601030)) (node (lf 12953575599) (lf 9297969753449839362088) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 698140415546802196) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938911371) (lf 3211625) (lf 7969885229540465754124) (lf 96217938911371)) (node (lf 90671650296583557193433100) (lf 94568200896536) (lf 8560262128882793775160) (lf 90671650296583557193433100)) (node (lf 44535120437257) (lf 819750794927980590) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 114359611818032) (lf 15906676901) (lf 15906676901))) (node (node (lf 30238650343447) (lf 878297595318222876) (lf 8781623034677966864398) (lf 30238650343447)) (node (lf 103916265447589) (lf 8264952078723155656732) (lf 9076870055333542608976) (lf 103916265447589)) (node (lf 1728595) (lf 12214452278) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1130533263338471512) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 1135001672419401772) (lf 9076734915458884042774) (lf 1269899)) (node (lf 106115288719529) (lf 9297942726354516951070) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 137998238859272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693417238545760312) (lf 140747420631048) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 1062968266563715080) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 1135023667417153620) (lf 1044942872669356080) (lf 8486322021408760414342)) (node (lf 140750441922744) (lf 1134999473396187176) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101321375) (lf 137998776008726) (lf 15101321375) (lf 15101321375))) (node (node (lf 663567) (lf 3187075) (lf 675618012652552206) (lf 663567)) (node (lf 26941189316623) (lf 100065759117336) (lf 1153030369411907652) (lf 26941189316623)) (node (lf 1679437) (lf 954858784151945262) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 1130522266074546232) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145171) (lf 1135014318951071772) (lf 891794094777827348) (lf 118209782145171)) (node (lf 65424767508503) (lf 9298023790048298139676) (lf 9076897093423981297774) (lf 65424767508503)) (node (lf 102762974708232082422267924) (lf 116561118134336) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753327947984) (lf 1130537662861443182) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 999886538786652302) (lf 98961281540148) (lf 828752495148138532) (lf 999886538786652302)) (node (lf 417835) (lf 864777995108745246) (lf 417835) (lf 417835)) (node (lf 48933972287513) (lf 138001997414408) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445872513899808129212) (lf 882795691481792520) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4899282953) (lf 3490125) (lf 6124958620587021942796) (lf 4899282953)) (node (lf 31338833158153) (lf 6346382606463792283672) (lf 140751447654448) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 95669054717996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1130511269615927332) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161191059) (lf 756694357796782104) (lf 9076545759876487626766) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 9298167903037351002136) (lf 1153056757691367492) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 864790089736650804) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108541542568) (lf 1130533261996294212) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1677910025) (lf 918841536971112478) (lf 1153035863748902932) (lf 1677910025)) (node (lf 135801968418967) (lf 7896161312436369653788) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406036) (lf 1135030259721961544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 882782497342062600) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6509797401) (lf 107215269199936) (lf 9076770951952484466724) (lf 6509797401)) (node (lf 1400987) (lf 8265096195010743402526) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 698136016963354636) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 1062940778772611080) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1098979471933243400) (lf 1204359)) (node (lf 125905692598437) (lf 5235081283) (lf 8560181054193896308774) (lf 125905692598437)) (node (lf 16980091061) (lf 7527055300772736909352) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1130504671069667342) (lf 1810525) (lf 1810525))) (node (node (lf 112711552966797) (lf 3490139) (lf 936825693676109836) (lf 112711552966797)) (node (lf 11611234443) (lf 6420223625954293252120) (lf 8560172056890246201400) (lf 11611234443)) (node (lf 44535120453701) (lf 1008900880974069804) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 1130531060959739942) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235077) (lf 1134996726496591896) (lf 7674737325460087685134) (lf 117108257235077)) (node (lf 29140480991253) (lf 92369446043676) (lf 1153056757825585222) (lf 29140480991253)) (node (lf 53331750412365) (lf 9298167918430513791028) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 1130522267685158992) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007061) (lf 783720904101576748) (lf 1153022669743390742) (lf 119309428007061)) (node (lf 35737953542169) (lf 7822194193255813709854) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415303) (lf 9298167936022699835476) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913385) (lf 1107963581577674760) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 1071965570347876360) (lf 2483200005)) (node (lf 100617059377319) (lf 13690830915) (lf 882806686598234160) (lf 100617059377319)) (node (lf 12819226783) (lf 7896026211044618059816) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 1130504671472320532) (lf 16980353237) (lf 16980353237))) (node (node (lf 95667109314694) (lf 3309933) (lf 8560226075896518934540) (lf 95667109314694)) (node (lf 130303739125901) (lf 783709903281045528) (lf 9003056044246666379320) (lf 130303739125901)) (node (lf 57730333810761) (lf 864786791201767470) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 138004279394352) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84023517546404981246148614) (lf 878307490923020316) (lf 9076870019049658892302) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 819740898920677404) (lf 8707908156658962727000) (lf 134702591025317)) (node (lf 14295916691) (lf 138550679928886) (lf 14295916691) (lf 14295916691)) (node (lf 16040960209) (lf 140754334449752) (lf 16040960209) (lf 16040960209))) (node (node (lf 103914386137229) (lf 810743601377476654) (lf 1153040261929697302) (lf 103914386137229)) (node (lf 106115288703129) (lf 810734799580200990) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401685) (lf 137998775795720) (lf 5973401685) (lf 5973401685)) (node (lf 2056435) (lf 882787994900283400) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 1062977062656868360) (lf 2617434119)) (node (lf 31338833174565) (lf 14362894422) (lf 936857579513495600) (lf 31338833174565)) (node (lf 614467) (lf 11274928168) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 1130517865746268182) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435924489) (lf 3416479) (lf 1153003977508569102) (lf 5435924489)) (node (lf 61026049777679) (lf 954846689523990552) (lf 9002947964452679057476) (lf 61026049777679)) (node (lf 59928551661581) (lf 8265096203806836424750) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 1130537659237564472) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145159) (lf 756694358199435294) (lf 7674674278363839266836) (lf 118209782145159)) (node (lf 93696104730989123407855638) (lf 963856087936204828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 123158187999296) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 1108019657007087732) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080612377) (lf 1008905279020490804) (lf 972867685371478052) (lf 2080612377)) (node (lf 1564861) (lf 1008893184392626206) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 138003205521416) (lf 5973286937) (lf 5973286937)) (node (lf 141304224555201) (lf 1044925280483049480) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11476770955) (lf 3244369) (lf 7674485122781442850828) (lf 11476770955)) (node (lf 57728186064937) (lf 702645109585575960) (lf 1098997064119550000) (lf 57728186064937)) (node (lf 954875284410613892) (lf 8264952087519248678956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876163) (lf 1130531060825522212) (lf 1876163) (lf 1876163))) (node (node (lf 1220629) (lf 810737553325326360) (lf 891790796242944014) (lf 1220629)) (node (lf 3288719401) (lf 6346391615862070296604) (lf 8781587036667273412678) (lf 3288719401)) (node (lf 130306960629957) (lf 105565196386356) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1130538759554515012) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346057) (lf 1008895937332641822) (lf 8707908119275567382548) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 8265105201110486532124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 963882476215320652) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 1044912086343319560) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 532505) (lf 107215269249088) (lf 9076897052742051069988) (lf 532505)) (node (lf 1548349) (lf 117658348077086) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 137998104920076) (lf 680011) (lf 680011)) (node (lf 3408159) (lf 107756703318024) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 936856480001851400) (lf 1335435)) (node (lf 125906229502117) (lf 123156241842248) (lf 9002947947960004640806) (lf 125906229502117)) (node (lf 1564735) (lf 8264925063722461151272) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1130512367651176462) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828892453707914) (lf 3473761) (lf 1098955282677366796) (lf 918828892453707914)) (node (lf 8633859947400709554314) (lf 756688305114120216) (lf 7969885253729721565240) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 9298167914032467279916) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1130537658029604902) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136348821) (lf 10201096216) (lf 7969930266636251168782) (lf 117110136348821)) (node (lf 64324987297813) (lf 94568469331996) (lf 9076770976141740277840) (lf 64324987297813)) (node (lf 6510223439) (lf 8265006136212335362102) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 1130533262801600592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972878684850667668) (lf 94568939323436) (lf 9002893895968383074326) (lf 972878684850667668)) (node (lf 3825639449) (lf 6641611579735509680158) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 123159664394326) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986815033) (lf 828743699054886920) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 972891874627551240) (lf 11074117765)) (node (lf 127004935774343) (lf 138546787237955) (lf 1044936275599491120) (lf 127004935774343)) (node (lf 4362543153) (lf 7822284270745919422504) (lf 4362543153) (lf 4362543153)) (node (lf 16980353181) (lf 1130531059751780372) (lf 16980353181) (lf 16980353181))) (node (node (lf 1006739465) (lf 3342703) (lf 8707836057283482812428) (lf 1006739465)) (node (lf 846771849111306380) (lf 6715425574329711493144) (lf 1153055657374416952) (lf 846771849111306380)) (node (lf 99135754527527676485877828) (lf 918829986596061230) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 138005084799024) (lf 7047274567) (lf 7047274567))) (node (node (lf 87421443301511) (lf 918820090991370268) (lf 675621311187435540) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 9297978754052024352796) (lf 9076897081329353392216) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 918839882334961728) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248919785) (lf 1099005862830047336) (lf 17248919785) (lf 17248919785))) (node (node (lf 990895282651873428) (lf 1008901984982138926) (lf 747687701318516772) (lf 990895282651873428)) (node (lf 864792845495992488) (lf 9297969747952281223198) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348761) (lf 137999849668616) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347516) (lf 1044917583901540360) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 1099008059235991560) (lf 11208351879)) (node (lf 26940786663433) (lf 15033720928) (lf 1107994367903711280) (lf 26940786663433)) (node (lf 1663171) (lf 8265105207707556298792) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 1130534358420930582) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 401417) (lf 3539325) (lf 8560027918612425900046) (lf 401417)) (node (lf 131403384971431) (lf 112160387203096) (lf 8707836088069808390212) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 9298167915131978907694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1130512371275055172) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026202252887867526) (lf 878300893987373086) (lf 7674728321559367811092) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 918820091125661724) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 13690830920) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 140754334695542) (lf 16309182643) (lf 16309182643))) (node (node (lf 253977) (lf 12080144436) (lf 140748494602276) (lf 253977)) (node (lf 2056381) (lf 9298077834343338311710) (lf 2056381) (lf 2056381)) (node (lf 123709622493337) (lf 138004547862536) (lf 123709622493337) (lf 123709622493337)) (node (lf 3449251) (lf 140748494503944) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7453250302387237781643) (lf 3473749) (lf 8781289767206029213708) (lf 7453250302387237781643)) (node (lf 101716168335525) (lf 8264843990133075312664) (lf 1099005860212703280) (lf 101716168335525)) (node (lf 1630279) (lf 7527136367765052981292) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1130537657895387172) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 83567716098072) (lf 1098956382188994574) (lf 46732801187861)) (node (lf 4362477609) (lf 711654508266242076) (lf 8560262136579375169606) (lf 4362477609)) (node (lf 8117504253868195217548) (lf 12080185396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613))) (node (node (lf 5972893717) (lf 10940039198) (lf 747680004737122326) (lf 5972893717)) (node (lf 1515577) (lf 138548935098396) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 7896161338824648720460) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041811574325428) (lf 140746883694600) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 303139) (lf 1008911880586788928) (lf 936839987327270950) (lf 303139)) (node (lf 4094074925) (lf 6420241649148895789096) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1130517865075179532) (lf 1810635) (lf 1810635)) (node (lf 3195173) (lf 127550328537096) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1071964470836232200) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 589891) (lf 8781623047872106397734) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 810740296735686696) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1130531059349127182) (lf 8389369933) (lf 8389369933))) (node (node (lf 3154370575) (lf 3195235) (lf 7674728317161321299980) (lf 3154370575)) (node (lf 26941055082509) (lf 92369177608216) (lf 8560226100085774745656) (lf 26941055082509)) (node (lf 48933166964745) (lf 8264952088618760306734) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 107762541953072) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230218758660702340) (lf 878294296783290396) (lf 9076734911060837531662) (lf 7822230218758660702340)) (node (lf 93091568025198314593222676) (lf 95667980976156) (lf 9076843033735778336848) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 1008906378532159542) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 140754334384208) (lf 1957999) (lf 1957999))) (node (node (lf 253979) (lf 107213927071788) (lf 1153030366324899862) (lf 253979)) (node (lf 3825541145) (lf 783713201815928862) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 138005084799003) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852466233) (lf 972858889278226440) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 1098992666072973320) (lf 13221798021)) (node (lf 127005875298439) (lf 963886881576763476) (lf 140749836845104) (lf 127005875298439)) (node (lf 106115624304824) (lf 918826688061177896) (lf 106115624304824) (lf 106115624304824)) (node (lf 6376054863) (lf 1130538756333289492) (lf 6376054863) (lf 6376054863))) (node (node (lf 122889) (lf 3424633) (lf 8781713105571002810380) (lf 122889)) (node (lf 8707709974640019669132) (lf 8264952076524132401176) (lf 8560181070686570725444) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 1008901980485648430) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 17181925424) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879239) (lf 954848888547205148) (lf 8707538824106122330132) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 864776895597117468) (lf 1153051262549065832) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 1135012667535769664) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753462198504) (lf 1130534364192292972) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 2080563215) (lf 13087653934) (lf 8560036937906308562980) (lf 2080563215)) (node (lf 864792845361676440) (lf 7822239229252087496734) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287332425) (lf 138001057775624) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719085) (lf 140747554865160) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 1108019656671526920) (lf 13356032135)) (node (lf 57727112241161) (lf 16912449603) (lf 1062963868517138480) (lf 57727112241161)) (node (lf 97926681115943860034904130) (lf 7084333445201925619756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942040) (lf 1130494776941264932) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1204243) (lf 878287699444989976) (lf 7674593210272011567118) (lf 1204243)) (node (lf 1071961176664260774) (lf 8265096191712208519192) (lf 9076843027138708570180) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 7896026217641687826484) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047028777) (lf 1130522266879852612) (lf 7047028777) (lf 7047028777))) (node (node (lf 1677910037) (lf 878307491057238046) (lf 8707754996888236507156) (lf 1677910037)) (node (lf 135802505339063) (lf 9298077833243826683932) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 1008922871206674504) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 738667307118723080) (lf 8389566549) (lf 8389566549))) (node (node (lf 794655) (lf 963870386754863158) (lf 8781541981979301953572) (lf 794655)) (node (lf 2056383) (lf 1008893184392675358) (lf 2056383) (lf 2056383)) (node (lf 119311374647448) (lf 135250333057032) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178761) (lf 891803990382395400) (lf 3178761) (lf 3178761)))) (node (node (node (lf 5167751181) (lf 3424599) (lf 6789140486433576091660) (lf 5167751181)) (node (lf 101166412513444) (lf 6420178589958019465240) (lf 1108016358136594480) (lf 101166412513444)) (node (lf 98531217821732469624815622) (lf 918828887084433452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 91269867372582) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190675) (lf 83568118751256) (lf 7969822180245194080270) (lf 99516071190675)) (node (lf 12282405043) (lf 86871887822876) (lf 1153040265150922822) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 9298077846437966217268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429720636300764741676) (lf 1062958374113345606) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3825410057) (lf 810740302842593320) (lf 972859988790083606) (lf 3825410057)) (node (lf 3825655861) (lf 7527028273677414498334) (lf 3825655861) (lf 3825655861)) (node (lf 103367511405016791359471638) (lf 123158993305676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135805995245751) (lf 828740400519954440) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400995) (lf 1135012667535679552) (lf 1107976775717486630) (lf 1400995)) (node (lf 8389107757) (lf 7527046293573482151976) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 1062934733606715404) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 135247849455624) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p35345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c1bd838d15851dde1cf839b15711dc63bb866d0ee152ae00a808526e552a63d5861f00fe136c37d82a911a6204e45c8812a94f1d843b18d44a94b06d40719372a91707c4a4554a38d5a0882a50c5510c19527e0368090a93b1d343b7549b8e9a5266354876e83970f541e7864703950d7e19e83b886b30d7c1ac83ec849310b4217824891c3526447981dd11c152660eb81ef12b5525e215836aa92b038c0a9546fa8fe5252435c861119e21aa103c1f700560a94103546581c6047a837d46528de41bc06890f0a92b353c0f78ae8a92701b4057549180da02aaa47c06d01291e2e3d687d28f0f1e1c33a878aa91b52340f181f116e95236574948b83d629ea9c2c1a3270a1832a3bc10528ed522636b8248a79f109c9e7541da83a0744546548783ae2f32a42c1dd1519520e0f48a7aa903078c5a4547f83ea51e60f88acca83307c40f78d4e8ccb5064a3c46638cca17cc331482b918220aaa3ec77d158d51ee22986a908ea18c42b0934ea8f351e453b81d1151151e60eb81e315f951de318934ea8eb51d4a3b8a8383ea077c5415477a8ea2a240ee8acaa8eb075c0f881ef179551ce3c2878306d2167a536c3650b3d06e60d081b88f8f1f1c0fa81f103d629b2a38c6470cb9298ea3881ef03ba07a45315471a8e229b40e88a82a8e3075c0f18af2a8df031405c908ea8db01b4049546b834e068404954698a5a1d62a33c06d0159519606380d301ba41a2a31c1ff051e007aa30d35b07660462a2fc34504555176213843ea8b7004434254598d8a11f6226847ca8af515c3ce879b2555515e95a87a1266d5156226805308fd514e17f83eca8a3031c7c4544f8f261e44953544d807a046aa25c1fd0da61a12a24c0b30fbd511e07585870a6d51161ea860ca88723243f0481d91762072a20c6e1045250fe05988a49033231c40c543d909a231c3ef543b801e005405654398f1e3ae2a1bcf1b286b1e3c78e5433896612646e35431851a0b7271ececf062238f2a17c541285b234443ac8c110e950ae34287af0ea61832a14c41b087122fe46887a30faf1f5c45f44638896118aa13c8c7109950961a28c2ca84707dc10347b78f561edaa10c0cb01b2035c847513982e6059c0bf91388f6b1eac3da4e279c4e36b40af8da89c4f05cc0b38e26a83f1eac1fd87b681371ebc04d474f88961a34252846281371d3c3064097812e001404d5369885a4da226dc3ff0df61eea0e4c1a30391135626a85e709b5220e44187f0a83b29eca0dc1d715fd50660f8941783d6077c53147c78f8e29dc0f48aca8f8f078c0f78b44889318cc3e341238f5a1f143e3874d0d461a1208ec11d000e048a223c449079e111aa0ac03d08dd504e37884c4a82301c426f8094891b017422a859b0daa1232a07c69f08d950360fe836104f6091aa05c68f040d4fc622a93f08abb156c2ee448b8b1e122a2a7c54f0aba18329fbc36927ed502618383eca80f18b427d540588aa1b2c2455403807a047a896c0e302ad4406880912d22521e848815101a202448c3cb90fea2031e643ca9100890f1154243540188a607ec01f801ea7ff14ac30653fd8d4a13bc23653fb851a0ada9fcc6ad007e11c2425c89110951fde46487f6a7ef1d343c453f586f22a42243c591090d4fce36593e2a7e3164424553ef81ca0fb29f6c0e327d700ec199811ea7d3163c3c44077834e01da9f3c07501594f9622a8486a7c7115424453e18da24f7e36c82dea7b711549ed53dd802a056a3f9c5090fb21fca9edc6d909114f660fe8248a7af038c0a853538c564d4a9eac411036d4f4e08a8105003d4f46080810f003d4f3e14682e2836f18c40db53cd88aa12329e5c4550db212329dec1a127794f260fe86d904914f1e2038444a77710242224b5f83424eea434c8d910d11f9e45987e6915b22ec45648258c5218ac5af47db8fb620929e2c7ad0f8d4f0e4648846a7831b64123487b915a22ec424486d91b221ea3ecc7d910d9203e467880ea77f233444a48838fae21fa416c883113620b29d7c1a1275d4ef631a93bb880e06e29dcc84b11221ff29dbc40527214d5631a9354a76b04ec0cc53af8c6e4eba9d9c8471192229a9d8c1a3034e02b29d7c41503714eb63b083fb0f714eae41088c111a14ea614682dea74f19a43c253a58d9e1e129d1c28318914e860e88bd0a73f101421f538b87f24e2a9cec3b3087d4e6e1d79358a7330dd49cbc3e105cd4e5604581b8a72707fc10083eca7230a3415e538f8986183238dc7ad08261c6c3e4536d8f564db29c6c05501591f763ee8827069d4e2e3d586230ec21ee29bbd37708714e26105840b056d4e1e05481caa70b03ac0e453839076207e467881ea703115c22c860ca6ff16bc2948544a6fb0bfc9bdc28d08160fb29bcc7ab07221d8421c87b726ef233441d5375881a04249a74a6f83de07a45375373837206d4206811ea6e30bf41a7536f875606629b6c6230f714dae088819aa6d3068c09c81c8a6cf1aa4239489d8fea02ce46387fe816302c400680b290831f6c42047d58faa2274333536587564d8e09e8198902f236440b536181c6007a9afc1a303954d762958566919b233c466535b875a4d66201843ea6af102c15c53558342023c9a9c41103714d4633d866b082a18dc9a781b70f9204243b941b78342042c0db534f834206da9a6c4c109e9) (ReplayFast.packedGroup 6 0xc445393c308c9551e35b847caa2f012c16386b90451541634686e0aa031b449e654dda9a65382a54c4cd0e9d477ea549458a1b31a9423850d5a1b2435428291dea9ab1f4422354c58c8e4d7a9eed3dd0121530631581b4a1b3140c28090d8a95321544038228a37f474412a91bea94b1b4c12254738c4a15aaa27c6e9116d510636b9472a8170684a52537383424dca9d6c6b928814e563449546a70f1af4a6e535187fe52a246cc7b126a1233e22995009183063ca6a48bb80a6541245cc44d2981228e029951691431e3ca27489b83ee502a26dc7ab09b5226631a93948f7b1eac3de420583ee0812104c1f7041106b60ce81ac88bf112c22f446188961182233c44b08cd07060cf81c0845b07e4116422783f2089a23fc44d08fd08a60fc8228912310bc9c3488f8f564eb23dcc7ab0f7111ee226847a8903113424047bb8f561eea421c4a9298920be421882e901b210c40647ed90861fb23f5c8430fd5222644d888890cf226c44c485d9136219a41bc89b10b91f9641b87e490a7224442948659172219242dc8b910b5202e45c880a90432304410480991822022419c8cf10650f3646783cc90c3233c430488791b2221a413c8d9104d21be45d886e8ccf228c333488b9142199a2f8c88b0be1223644685f0910f221c2f84889911e17c2419c8890be10f3641983ccaaa71b14029850308f920660d08818aaa31b442425519809a5462aa7c62b28e152d62e894b4a9c3014ca7054db893e536a19fc455067d09260fe8248a94707eca5154698f5e51a2103c693040d511e22c9446a8b3014ca2c541388ae504a224c7ad089150562299414a73f109c9cf448780ba121a9fec45327f9503e229940ea7e301749f8535383424d4a412c627104903b60d280ec8eb31ebc3ac429783fe0a5a122c1fd0489090e0fe8242898b115c26241b3834206ca0dac1a1036906ee0d081ba844307ec110421f83f6087a10dc1fb043508760fd821c848307f4120446f88a611ba23ac45308e91f163d687c48f871eb43e147c18f5a1f02185c201061514de22c8536843307ec10c41c78346071a0e6c1a3039907160d181c48f931eb43e4536d88024db2238c45308e111b6229846ca81b016ca0653c980be4f229fcc45327f11c6e319871aaa0313ac23854b78a561672160c131003d0aee15d83d3058120d62f883cd106a223a3f4c04f03f254043f494b6aa9b1b549f154c580625312aa5c0150121510612c9440aa931b449f1435f87b20f3c1af54fb8d4a53ea9bec42b26f920d644d8834900f20dc403554784de1b82a88c25d2a21551626184faaa870d541f655418d9e533c9d2553f8d9e1e0aa20c1f905925102a1fd43f0dc154f603a80ae90ff17c443f857caa77001405755398c06169aa9bc363077954d60fe83630dae090aa55c635295553be0fe94ee82b31b540ac5533912a21ce4678872a98b112c34694c4a797017c9e554a181ce18322afc55f294154c60fc82cf045111962258464845707e4115551183f21ae4a88552f86ca1e1aa6ec1f92a320b3ca6e548980b607f41b49488aa5307f4a9454cb83f2532aa96d3db06e14f060fe8363278154ae2f8887f90fe2304445552986c24f02a93c0592799549634686b30dc153be36b94eeaa171b5c3c14847908e01aaa80c0e102ca04ba2ccc5992a01232602e950a8a9b153430648ab919222aa458c8bb1161548e1518691099e543a459c04902c203841a4857711665382a90c5570bbd22de3918807106e22daa8fc69f28871564a21483191b220c41e6551d8d921b9c3368784aa370d8c3c355198d7a141c23e5517868653828e6c74d0f0915b60fe93c08ad315a42fa856c9f9747347e5447388a611ca40cc63103691ffe40c87feaa2b1b9c3368782aa2710941b583d1087d54461a1822aa9f7114ca7d43298662156c3b9432386520c8c1f6545f83f2517aa87c6e90dfd5436070812eaa171b2c9f855098cee19e400f5507858602baa82c44d06925304a7094d3a9a6214aa81c4550d3653ee01c94fa89e313c4271860caa031654306448b88aa1b2424554ff82820662a6dc04929b553f63a883eca9f713cc238489f9192227c333424783fa091aa7cc6cb29ef1a7c37354f590a61c8c44888b4a9e707e4023945f8d86517aa78c2c90e4553be1b18246a9db112c0148464a9c70624896544388a6538a423d443108d53ae0d78120a9d300a42d254e783f21b0c1a4822aa9cb1d343c154e3807a11caa70c1f90d8a08aaa06c6cd2819537e229869f08e5537642994d30451536e22686c10ae211fa1afc42d06bd231e00180130d52155c239484d909a05b446387df00d553662ac811aa9af4f0c42754d58ab60cc408f54d391222012a68c5ff09e9533e33d87288b1b1634a66c5870c19473606b91cca9970b2411445a588961a5429d84648b47168c2fe85a4a99300f40c853db80be4f6aa63c52b0b41531629e8464a6cf114c9b354c3869252f2a60c6c10aee11fa3f1c8a900d60dce44887e286e30dc41ec8372a97f1a7437354bd83f252daa5dc00700060542a5cc00302a552de35c804f0455121622a8484916704bc3f4c803091322cc3f4433f80b2122219dc33f07a20ceaa5ac6250c8a19729e0c05f278152ce09d86490b4152c608586310acd05662c7848482ab05640078154a95f07ec01b8218a95b)) (q (ReplayFast.packedGroup 6 0x3124b248bd10632596cb60862b269e53541d487d12c4e063c33181072c06148c04a800d0482197c32281891a42359409696a4ad93109c16f56c782b60662b62c6d704855b0e03c81b2ad835afcb2d535185160bb49a856bf8fa2586ab5ec0fd0a6603b2b5dc42727395ae620487cf2bf92d4e0e88b52ad6f10249e256b588060ebc22156b380ae0902b58c75f0a525a1eb4388d0ad5f48e43df923a863f0fdc1018395063d5ab608481b2ad571a9c10e5621884e4e6a1fec3fd2c421d943f688d70f795aa63e793c4ad1f22fc9b6431995a6075c5e842ab87ee0bf41bd820306325a3c15556a78d4e086ab52cc852d4a089466156a5a2ee0ba466153aba7560c6ab0cc6252c315a8e1e3831aad4308bc16f569f8f9a111ab4ec6110b821932b4dc6ab0d4e1f223dec6fb0c3e1ef2b4cc41527895a5e30f84daad2b1c2ca089636ad2710540db569185520c74b47c82110210a6e1e3829b06355a3625f84d6ad17191433056898ab6177a3edc7db11895a1e43a8544ad0b08e4a4b56838e1e1c143425649ac922f42ac9c4252b255a061d3843eacff219c461567d85fa0dfcb2f5649ac92077469a56478826591ab3dc20b066959e62ff84fa969b0bf45a656778d4a11cab3ac88911a959ce9bb87b8abdf08d41b54b4f85fa1d94b2f4b4d884216a42ea85d7169e2d34320812d0efa14a4af756718c564d4c9a78035010603f400f565f87f6597a1a7c4210c8204b43be81c1069e20ac3f8566f8baa198ab23c6292c8d59b63548470acd718ac9a75669816243da297c52f01d9599e12891fa90f31fb443c566590822312b23c7cb2c8d598e15b96618d4e087ab24c4052cb6592431487cf2c8d5926b24965b0fa210149d08b55036e18ac9a780ef02121014afe8d2119ee0bf46b18d6b0eca0fec30d837f2cbf0c7441088d10f7159761d98198acb7077c6b45659880a589ab2bc52b0b3d59563b187a2aca708941a656518c8a175432f564f82220ce2b26c057003d592e3af876119e159260eb8ad2ac8f1c4c9e2564591aa219c32656438c36223ab20c3310ee158fe02e93d6ac7b37740b38e58ac77191c9b456398daa1212b1bc09b0ee51f7609287dc8fe7190c09684790fe60702b1ad3ab063958ce466888eac630f8415c562f8c361d7c3dc562d8ebe4db2b15c117269d58a643a8540ac4f109c22256258b724bf2b11c62b2ad558663229618ac430fdc30c80812c3f03dc0d6561d8c4a197ab0dc3b3088d58662e8865eac2f1b34121561590ba2352b09c6ab0435584646887d70f4d583e262860cac1b234c43284d6a6b310941d09358ac17156c3b8560980760862b03c22f05b95816350821aac0718ac5af56018c5606e2affc05d27c957f621283a908850b9e215954305cd45e68bc95fd00a601447d455fda2f23f7c0278fb0a2f30114023804922f150f6023849f0d8a01aca1e847ea773098401995c327721692afdc035024206840d8860ca6c301549b055f98d8a08a2072c0e50615555e02b9556abef0164aa448478052061442385a4aaf314fcabc55778ade0d04abb55f58d161b82a52c057294957ce203843eabe300dc10e54d7a9ae5162aecc6ad2bb157be1a7882d0af9572e01d95caabdb19249af55eb8006087aaf4c279043d579e3a8830aa9d700d4a7555e580b60d8412355e380761aac199821e8af321f42bc55e1807211baa09c6ad007e11d2379c07128250a5e3798296abbf00a403555dd8cf619ac3b955b58d1e1accad195b4abb7038c196811eabb300fc23955d78b12160c30640fb81f60822aeac559282949f635688cea0b3416406b927caba71a7c467559d807e5672aadc03d2ab5233e01c88ceaba3135c446c8651119573e13c86e6ab9b1a5cada559d84f25672a65c6bf2995572e13e86a12b930cb410f55c38626570aae3c05d27e5571634c8462ab871a5c10447e78d960cfa07dc7e701f5570635086e6ab7f1b2c37355bd8db20912addc4990dc1154e2a9858cab73118cadbd3b30dc156d6015829f284556ce0278343045556c62a288750be156be355821eab5b17cc2d055ab8cd24f8aad4c40b2721569e09a80ecab4b1a8410e55a38fee229c37055a18bfa1972acfc0530d8a532aacec6cd0d42091c122821f26fa0872acdc6ad043d1fee356821c8fcf1f9c3fd55998212103431a934eab2f1ae412f822890531f843ef87f701660824a11822904560fdc187828b083e0f3427fc829069d13e627c85f709fd55ee059950729c20054abd51df8d8a014c164850123bd541e36280530166541c11455958e2a1d02aabc2db0da64f62a52c2db294952a6aab94a88aab14d43aa80ec8a9b15542a653f78dae4fdaac9c3a9087d1bbe1f682af855e1bbcac45591884a1102ac7c0e32805563617f8334852b0a54342558b8de656260378296ab0f10a422255858c6a55aa3a7c4cb0e9d560e31487c0ab030d5c0ab5511809e5442abfc6250ac955f631384f4aaf70d040ab54a9805a52a2abcc69508c955de11594d308fd55d61e78374aae71a7c23855718bfe1982ab7c6c90dcd55b636386e6aad7101c9a7556988520712ab3c30101d914f629e9554aa2b1b24a8a55658d925392ab1d1b904b2471aab0c6350369557ea6b847e90df21bc424555d8c8e071aaadc56126cd55662618076a73310ac9cc5557a7665412aaad5050d1a) (q (ReplayFast.packedGroup 6 0xf9c1ee83e31b4a1cac6ec82e30a0a0b2c9f9815900be377c1ba8ca71b693a7e6f68da101c253ecb82971b2e4138666f680e1034638646d094fb2e460c6270cce191bda374273dc053270d387601986992845386607087371bda378a708c715012537b607097051bda384473d94fb1b4137b66d08e1d1bda038406d80c10c16386402c93b0994f0d246534e1181c21ce47084e0b8026516a6f6c0e11c3a37b47519705092a126cb8a4ded9d3e01647058e1d01c202dc6f680c30c163a9a74fce1101c2379ca818e9f2e0a129cb854e1d81c2384470e97050006379c01c87391cf739ec24a84a71de939ee76a849b1db1387600193f31c2303846d0970529f639ec70e84a1095a5c8476a8eb100065c7c9ef80c11c213ac630580e09c3b5c146d080e129f639ec75880031c393af60fd8037003d387606093b11c393ac606d860b1e213ab635288ce9d23011c9d64e8d8d1a118a73fc72f01c139ee75684ad1d3d39c627493f89cdb03846d8c24b1ce236c47368dd51bce5cc402b8e7a9cdb39b4756826b1cc139b613882631cd936c6738824b1b4236e46e88dd504ca36c273dce711cf609c40608e1c9cf739c41258ead04d639ec7304e719ce2092c73dcda11bab00dc6ea4e71ae4a39c439b8e7a9ce3098c75e4e5dadfe39fc73082511b713956048800328cd38e601e94d89c4338e47108dd09c7338e474682511cd938e612f826b1cb938866da82531b6137fe77d84951dc1375635382b50439182e276946a81f706940d3972c81c3182c78a940100063ac477297052e6e3a44b9f8e2100b2015477f8dd51caa128424f8f311e4a574c34f951f118e37fc2398e391e825d14011853901c2058473882510d2e0c5c07d5745aa3e574c1f383d52e8a0af43fd574587ce0f541f1827d057a0ce4a51573f9d623b943058f152e8a02e46ff5737ae0a3ac477294010c163c5402b805f1c423bfc6ea84a11e62574c05b8dfe9d63068c18c8dd5092a3bfca0080591c4203047585401a802379ab8ec6a92e395006b9f8f310c163c541f381a507aa06840d381a31baa0c642568ee5280200e42759736ae8b00e4275946aae870f9c1ea81a1034e024c04b803705715d0624a847cae7f182c78a8dd527e63bfc0d18de72ba63b94b9ec49506315ce60d281a703fa017c00f573785720262305d7392e6e37fc28583e707aa0ae4305573b894e0c62305c60b034217ec0d38097012200e427a5739ae0a5ce46ea849b1dfe01640618e20ae735cdc6ff803703f606940d39401003e1154772848f1dfd5cdeb828dd500f2142c30585fb09f612cc2538f311dca1a7c23880031bcd5cd62ea8484ae671a2412f86e0ab7b017cade54d9834a0684a6c5731ae6239fc1388e8cae63095c12f8eacae5f0b1c5fb4c61899e3182b83d7231ba150f60b7857328793686b8380d71b415cb63378671003d239e0d081a3129e239c0e7891c92e324344a181cf12e15cae1898bf8ae5309ecadf57278282065ab92c7371bc55c7eaa49723095a1284b8f57239b8a124c6e05721ae4212b42598ed8ae4337242528dc0a7bf0f9c1ee81a7034602d49ef833eae3f552476a571d8aae11b2b8dc73b1bc55c6602993acae2f012423f57159d3e5c44753571386c61e12b88c6a509d211c2a54c4a529515c3e0248267030a01aaa84c1a5034e5422b86c6730e395c2e39c8ea6ae130d1460d4ebd8e6e3af26f3cde72e0f37b40658db8ae0b068c18c4de79bce36860688da09bcf03346f348af915e212c231550d808a0584a8657038d9a0912b80c58f06dd5bfeb7f824d04c636d2b7fce5d04ae36c2b7ec7330505568e13295a311355bee02984932759379e0d381a3018202b46f356d383ea5b4ab7cc32f04351c3611783ab050d1c0e381870d0d095bde11986daadeb07fc0fe82dcade718c403a806d0c1a0f5c0dc56f1a75e00d458356ef828a052c00f56ed85260b8ab75c45308ae13d2b74c6132d191c0638587010d095b9e2168649029a0722b72c6750cd21dcab71d3af0c6e10549a7803508ea51ec38587c8adc310b409c81c4838f192409d81c6adbf14243ec8880adbb192409d81c8adb710b40a481c4adb308bca4b828707c21cc416f56d78d52556c23996d5811606ea5a6c5d316995b4e0f581df15e55b460f5892cad9f4b2c81c849525d55b3633a86770cf21dcca3b801ead97123c2539004ad8308bc17056ad846a0dc2b54c6ed09895126a24822aac1b10543e247bd8c3e58343de56998c6e5a62583c637160d34861f982eb1a4147067e891e904be47023bac67b0ee95a9602c85a696231aac11042e58c6e2c42170c2e507b60b82b2dc10b1031595620696ac89b7184cb2284da9a430a2c15443198632348469a5649850e2d2c13f53ab8a52221a690c1dd17a12d4e00f867f09892d36085856496971a841104b2f87225952591c62b26e92c460848b07882a4d3a465c415275e13b422443ef8c8a175432e429b8ec21bec3de937911962344418882105350c665e8964906325b04b2d8d2107de101c20484030fa25a941bb83a916a62c1c5918b4d0ec2198c29181d116222cbc5a5820305fa4eac3de4b4d96460ddc0e88b4c964707445914d618ec21d8c6b056a597a25354b2d4b0783a22c1a6b2c3af29a934866908d64a74318a4b544b4d969a2cba6b2d3a116a9348618c8bd12d82) (ReplayFast.packedGroup 6 0x5f8617182dd2fbf1b4c12353ff8c5a4ffabeec003015d5ee66968c5b044a3362437d7b92a050a5e03982968a4321bc29057db885221eabecc75d0fa95b5631a840d2da95f5e3a693a70ed95f56299860caf0710340899782aea7583420681a10c6a566444c94ab2ea65bcaaf8d7d32be20cd2be9c3350d560ce26adc5110a36356abe7c86110e6134c2f78540abdf10b4af7570f85fe5c3aba5d74b2f9e32cabe8c3ff2c5d5f3631997ccaf9f0bc41768c7aaf9b1c443e457cb8072527abe4c4cb2b895f1e214935eaf8b18b427a57c38c9205340e657c18daa1e122bec77d0a5216bc096857caf7f1b5c3c257bd88524e6a7e0cfdb1f8209a47f257bb8c0a17e42b257b986622c1abdac637160e0cc43e45667af6a4744b338ff6af6b5ed412f826b236d5d8e09e968495975d8c61c839f15955c8eb918c3905de32cabdbd001240209448eb57b59f86094c7ec541388ea504c01c82b6af67102c10a978aaf6310a422157af8bfe020c03b57ad84da09c412b9202af570a0439b8446af53124c81357a785fe0daabd2c2ef044a3f62708ce11056d5e8e0e4805526bd5e862058113011206cabcfd49303895e76bcd8dbf04de374abcdcdbb1d3a09cc75757998eda0cdabc4c6e30d093faebc48fea848b1b5c02b8244af2f1b243c25795844a0e1c7ed4eb1a55a46bc0b6904c842f085c7585793800e055abc8c23b05bd5e3e213935aaf1b42447fa80b721e557be0a495eea6f710bc9bd56e98e1e5ba2bc5c089056d4f26b6293c90482016c2d157899fae094c82a578787ea1ee2bc2c6f705515e0e108833488931c4422457818e2a0ae2bbfc0390ac95df602a8192aef706340e45779a7b6168abbbc51b08ba1352b3cc5f32cf10b063d8829107d904de09b82c0aeeb04c4297577389424a7a1e3c51508f214221a6c5d30a5652c213ac0670dbe09d2166c3c7059a0d32bb8c1a506024deabacc0a92eb15dbeb4b96152e355b5608996d4aedb5224142576b842a51b2a48d4910006523a43dd35f00da5cca37fc87b0dfd5da60818113003d5d9e1ce838515895d961cd838518615d8e1cd839d15395c6e30f86fb2e355d86b7781c8aebf130cb99575d844a0e048f9575b870a2f0214ac3e107a60f9c14a5759814e007a9c2c1c9270a055ababc3030eb15d56180801e9a8758346a157538206007aba8c2f705ea3012ba7c2df2e8e0b8aba2d34f2e8a06e214ad393052a0fb2ba6c41d08322f02ba5c2f105ea3192ba4c0372b495d1e02b8246ae8b00d404a574183724d3c01a948eae7f082c141573986060fb2b9bc66d0cd21e22b82d70506795c7e205971eae6707249af973180aa02bab96c03908e95c9600a8156ae470bdc1788c16ae43227410442d3878e0b4ab8fc2b906430c841f653df8c624f7ab8dc07f2d1b1444b46485d8df62172b8ac411011e0af2b87c42d07d95836206960cae17180c27a570587c20afa42ec07f0551135e26b881590ba2052b7fc7250e7d5be6084840d03755bce206934eadd3102c10b96df851a0ae2392c7250e4e1a123f9c4210fe55116319944486a7124c1a956d78d725ccab51c1a12de52d4e22b8b52ace3127cb8755bb8d6e56eaa55c00529554e1e35493869d3f017c74f4ca78d2e329ab26c0492e812d362958b4cac63143cb744da99b525c8aadac2652b6956060749580ab8b00ccae255f980a657e2b15c6ab2df153a625594e8aaf300c4abc560d8c6258aa9fbc59327ed57a635095e8aa2f0964a8b415988aa056245cc0511171581e21494c4a6f30fd49bc55978a0e1af416586e90e45515ea2b878f0f2e1e54954489983422262448c1a31121557e20381b69d471a9c75147fb807e1fea9d0c4092741540e31b960ca94700fca5154458f5a13a426e94452789536621496dca8b75a8c153543f8c8e175c32f5423a7f253ec15b540183725bc404a53dfa69e06e403693d2a77708bca4b53b18c4e148c32d538788da18d4b6b50cb882259c27a0cdfb0d0a1ebc181937a9bf708cc39393a89bf337ec6fc860c9e630f6c792c3cf05713c5620681b69dff1f349dd4efb8c8e3bd63e886609dcb10acb034ed9827210b41b54ed5a6be0c6275ec2df05c601b4b264eb1881658c419b4ead87ea58ba753c57121953a8e01b82b5044113be27084ef0c190d4e014868d0d6e0d4c03587e10fbe4f0ca1384650b5e5c5a1a9c6b700521a342e485bd2abe11921a8c35307860d4274fc6d9279a192412481c89cff18fc29496df0af5386602395969bdb37b470c827104be437270cd0f504ae438a6f6cf7b1efa09647c44dd99ef609347bc4dc5a1a643741288f7c9b7306940d38ebc9b6b163c3c34da9894212b476a4ca7862e0822305c30d0ee114f600193e2845350fc11443dd9bda0f746e48db90c1603246d243dd81c2182c1f383dd0a7a1cbc171453d81c21ce46da8ded0c1636946538dcd1b72368473680e11ba239fc6ec82cb0d6638646e284552e723ab401a8dc11b5212a429e4e19893a141c65c4db59bda182c6d28ca71b9a03846da804b1b6a36846dc8ead0e5e37046ec8ddf0e7237426efc68d09524eb2305cda101c24ec4001860b1bda4ec402c8dc5194e373402b8db51b7239b40708dc9092e477c6ec872d1bc536b61d9827e994f38646f68e9f1ba21f9c6f680e11c323a7c6e887391b9223246d68db908aa)))) (q (q (ReplayFast.packedGroup 6 0x128425692bc951f2a3c54a4b7997120bdc5bc58eb8d4e1c72c74c6f707b90c062998300b1cf1b6438158e58c6e4ebc0369400b1c71a743508336a437095c138921ab12f625c23758e186625f32c6fc3ad0fa563763be91acae0b00fcb8258db8b6a17045f258d983d6077c57658d78b6a17046c658d583e2077c53e5897881a044c01c81b2a843625ca1080d301ba3d8ac69d1cf23f209447fa57adaf5a634c12c826f1fb5634ebd68fe504aa402a8ded1bd1fc609347e651bd84c6095c8de58d18c6a13d2c65c1fb3195633e9fc833a95df01f457758cd85ea0bc44c755a78ce219fc38e43018602569ab86c6692e191da63b49468b19707f413f58c9a5d24c442509036b18f1a94236572d8d4a5cb2c62c3d9079e0cf2ab1cde70c190c9e2e6832695bb01fc03d8af4864f16d42e08adc86430c9c190520383260cb40cc51bf95260e1454a4fc1a37e480cab1825304d63f02901d1bf04e609747e051bfa37e480c12782671f81480e9018251201546fe8df91d8a3c7478cc62825304d63f8ac62cfcd04be46f28f1d1e3208a094490d5705881600e401e9704b1730f841e9833ca3f762e48f991fb04e63f62c5cd8b91fee09747f658b984be096c91b57a78cea14dab47c75f2d1d5d56350956e98bf015402b97a696f30bd45bc4bfbb1722fea605c40d03424e4cbaa83ec97f7302c17782ed17f5302e62f82f31815487e16582c7243d49b6167926cb18719d4334876caf3307ec1009798a3bf126c8ef58c18dbe1e9a5bdd8c105e20bdc5bd58c197360bbc5be57998d0619c4bcc58bf85ea0bc45c258bda1220a948e74b8f83ea077c5be4b8996fa0bcc5c44b8b971617145c74d318b9617046984d798c2a184c3088d78a29362dc7fa817922912a3e17882f7151d62ee8bf8ff502c24522c5cc2f505e20bdc5fb58b7a46a3fb40bd9144b16b1cf41415725801a5c923dec6fb07fe1ef2c59c1f111e962c6007800302410706320812d038162be340866f0ee562b620e8bf2ad4f1fecb5394af09f162ae1d48446b153109422258a783ba2ed2c52cc3903ba2e02c51c77130a64a12c50d4af2c1206cac4fc3ed06aa0b72c4ec1b70ee56206355876eb0a76204c298d0eb1031d84c404b4d8c622d32c4dc631037162663538220b027604c6188c2506f230e2bc5c20d2f156226044810703650d9e1b39888b12f50847b580d11fe56256c4a80d301b23d92c4ad09b0196401ac49c76501ee3e92beec0052fb9624600280030159623e59381e919d5623618983112295622e8418f6304be424ac44c0e90ea9621e5b981e91a991d563aa830ab10b0dfc95b561f8c5e4f121fcc3f92c3d61d658380fd30ea5b82b29c2031871587e30e961e85a708941c482d32ca5620e120805b032161de31a810730ed60b6099982c968b2d140f481dd15f92d165a281d117952c765d281d116395fde09f8198aec31924bb04b6981e22da2b09d6132d4e52bca5196092fed62063af8d06b0ff584cb5387c2b0fb0b3c900587b87e20c72c3cc03b056d61de04581b4b0eb5bc4bac47bb87ea1eeab76d3af2de25004a4796ecb0e700e4a47575fa39a1d34c0c434b9fea3fdc24e8ff0858b0b141a5542b8daa50aa2ffc5ff2ebd61c61d9969eb0df0a2c1fb83ccb0db101cac3586b8e2a5c52a67c675299d61a640f831cb0cf001400a811eb0cb2c1cb78811eb0c71054ac356f5802e0044b7a5861845e0eac76c585f841e0aea140c20f05015e263729788b0bb005c00880aab0b71df42d787a2b0b3005400780aeb0af18b4306985589c615aac29c7631b1d1d5e3ab853306156146389980f0f855f0ec2897c319d561461c8837f1a2d0c6e17e831ab09f08bc21593a8b09b14d43ac5167a2ce400484c80cf24cd459e8b380d501b63ddac25d6dd0f0d486689092670182410a8b3d0b5019a410a459d04322ce486499692f5116646a2c24c015000e024ac23c0150125597e3b2861b01ea597a5b4c0f516d161161068288b08707ec0fe8280b083083404682baa73b10a49ce583f860a0dbac1ec6b9045560ee2149839880a11123e0c7110f8160de1e997fead03109cb404441884a0e9c22058358d961a12c19c3d106dd2cbe2d78b2eaf870e14670554b885a5f0aa75c0352a9653aac18c74d2dca1e12c17c4291dfd0c3e18782a6b05b0c149dd429785b20a5ac15c1392a2560a611c82dcb04f0a349c898258572608e01b98218d42087ac0fc26b246d607635082bab0371b34ba358198cd21dbac0bd46d056d566e01f959ab02b1a743b75813b02633841c68d16b0270dec1c08ceab023109c220580f857a0ae4c06c0372b5d602e22c84530ac5602601b80350669601e207886f08856016696877d1b2d600e2138efeaf275ff4bc98094b0031a3c10442a987e60aa2bffc2e305be015ca3357fd801a000c04a52b98f0e4ae2bfdc01900160242bfcc40f0ed618bc3e457f78c5a13f4301856a9abf103408495f12ca92b4656885cf0b92357a568cadf0b8a2b42bb3d7f72ece345abfbcd4f07062ba2bfac40328b9417682e85051f1d5fce14980852ab10a7614e87b6ad0b0524b424d3d9a7a5dbc69c482f905e2312bf8c2f318715fbe02d82e0afdb07fc0fe82deafd748e48e382a521115bd605696f4afd308cc17057e7af7e0b82bf2c1490286007abf1d7e100b60b72b9cc7af2e71) (ReplayFast.packedGroup 6 0x5fc03549dd8f5e1e0c3c2856f068253724dfc2870dc607ec35098352aee26fccc187b10f5e658434299871dae2774cd0c4a71dee667e39e8f0a93bb1ebc4ee87830f0a164c0a08ef9030a24624eece8707be0f941b68f07068a2772cc3d9873323125451054dda9ba5152cc3c24b0f5e3a1436299871dde1e0c3c2856f0b260d04cc094e129a65c5acc3ce8507be0f943bc834506da2792abbd991137e660c0fd8dd30d42661ccb095771b85661e6db8dbb07d20f7c1f286c90d8e0db46f082df330e376aabbc45b306a371c6db87b10f5e1a14ccf8de12aee66042c98782aaef1b14029824b0f5e1e0cabb8784b33f36dc1ef83e50ef20d141b689dd1b8e123c6e5999d8e7a3792c1ac7b10f5e1154c1a599b8f6218241f586010bf23bbc76b8455285566663d0879d1e55665e35687af0f5a6632ccac79d1bb9664e3cb8de0b2d31eb43c799691d9e155cc6149bf937e3b04cb099910dc63b224dfc2871b7e664c76184951d060fa41ef81fb0d423a744df86c705be3b34661c2c9198526fe74e8e830f620fa43d783df0d0a665416f8ecd059226faccac7311da5664e3d887af03f61154cc88ec90d4260d2cc8c6dd050d663e3c987991e723c8ccc6c5570ed9577e25695deb2f7011c22a87b10f5e07eccb086850d566634cbd878d0b1e1ebc30086050f0a1682cc6d98d0f5e394c79d8ee31e7205b43c6802900d6163c3f08f23278653a2cc6c7af331a3cec771878d0956163c791598d8f5e12d42568eef27d23b7acc5c4a1095a3b5acc4cf230942373acc1c2870dc6660acc3c34519570b2465559859de612546f2598383f60f941ef836b050e1a84bcb87b10f5e6584342845507ca0f7c1b58a21330666146f08f07092a3bbacc2c9e5068a0d2472459839b6e3a1c24a8e84b30366046e78ef9092a3b7acc0d9811b86127c76b5981892212ac6e357978f5e5e5acbcd9791dbe1294787597f8b3e1e1acbec55b0ed9655ecab8ed132f71e747a859578f2e655acbcc4a9095e3b6acbbcf1d32eb1e5c76256d38f2e3b025a2d6d31689656676987971ead6556cac9954b2e7148c3c5873eb2e365c424c84a51dad65c677b84931db56556caa8ec6b2df1b5419f596d8c020f7cca2596b8da21ca2cb4c7970f2a3b1acb3c6690f0565963678728b2c31ec43d781fb08a61ab4342595bb2b63a0c76086b92a09656e22a87b10c121ebc1f586010bf207eccad942b0d0a1b44cb099638f2e3bbacb0d52532bf1e5c7a4595d9e7e5494773595b8d4e1aaccad86b90f3a3a5acadd3950f3a3d0acacc7a10f2a3b42cabc78f1d9d65563cb8f2cb2a73bf477184951ba56546346868b1dd51486be484cb0a4164de2049936b297652c29180970e6a3dda855c25900a608a2851d0ab0926428aca7c04b04b20b1c114508185424202ca6c6a926b9652e2918735012e035c84c5949880e06ca114c6b90451651e38a8742b28b072418c59438c8e10a40e458a580521a442324b8f971e6292c06c32f30191f8e01482730d6e1f8ca82516db286651481a4fa7a2da41340be8fa6a2db06140bc916cb28b4b1c25592feb287650c826849525b5650e248849f2049548e02982c929961ffe3ff82f8a8ab1b14a2a48af899e00b44579522b28340240b58facb27f3fbc2488ff0b27b1914b2b593b8c5a158ac9cc4090f855d862149760b26f1f3c3e259358c5606ea9aec6250ba24d72c99c6230c9a4efc9b6593188121f3c222564f85fe0e94b275787917e5e1a1e0c5c10ebe187c3d585290c765a74449889510e623342a087b90f6a0f042648886b25f1014ac9592d88121f34224592b86f210e2c86c6cb09095a1eb2187652d0d57aec8684ad09424902121c243048219a4af5421b8432086c0018669048d60ae1d4982a8afb19042be4d5b8a3a356a1a9c04906a559c60139670a9570684a5541c188420702c16c3ab30595dd60809774a87f1894a1f4ca7805e329ac26c309309964a61f383dd0dee0f5415e58e7804e3f2a414c02f10510a6e1ff829aad9b19a4b66557b80aa55ea75ed7ed1d79516e1fb945aadb310acb6c58d384ca093490851bda37a634a936d26d1236079c472526d83aa076c46f42178d3a085a90fc45503fa639a8fcd019094a4112870d1f921c2449c16490f2a3f3487c93691f8b24f0ffc3dc592584de09b41308fce947f0f3c1b745b38b6628542d58a128b6716cc2df8a3e860303fc18059239fe609448fb58f38d3e63cac90d2431fe61254927591f8aae0ce2c8ec0d9018e3e3ac8dd041017e447ac8cd8cb0dcd645e21883ecb22b00340018090b2271b643425911807211c2c83d7fd03715e36bc699071f0e0334838572d89e65cb2c87d00309264012c86d247092a494ac85d28f092a4a62b82d70508dd63b65c4921ba03263b48224fe3a436411412c8fe2b2133fdc7f784931fe1633ec67856ab20f02ec0608f6cb20b0bb463e4c6785e20bd46335903a46649943c99262b20300540038094b1ff039c08d58fd849a098c7f058ef83f663bac59c1f531655dae20582b92ed60af2c7dc6370f9163e66dd979d84be3a02bcdd79d2f351da625995b486070c0c3b458f7895a4b22b87c1a32e1d5e76bce826d04e23b22c7ad769269d47eebd691fab1e700e423958f188b21a0433b87850b4d2e265c492d5092a4bdac77c1ff057163b624990289713)) (q (ReplayFast.packedGroup 6 0x1aaccca4855842609e40128dd304ee36fccb086d73325084610895d8909b084c13c80251ba611dc13b83d707ca124ca19849d1b86372c6e7884d2bb108462ac991e804b11dc109827704f20f5c1f280250422127c24d99532bb23c8c789884d8aae156419c99b88fcb0f5c1ef87e38cb210fc3c544618e6a3cf2108c21304f200943d887af04221ac436086bd1e763cd43c2822f0e510846109827904ee009476480490496084435586ad1e723b8c3c9879f00523cec7918e710ade164cb8b884d1ca50846109827904ee0094764804908ee092c3d786010c0a0844771802908c23ce43c98f3b1ce215bcb8b88550fca01aca20859302da394a230c029042609e413b8ec904961ec43d787ad31021db410583330a7238dc0bc806b0fc24f0cc5284611e66131c38e4211842609e413b8ec90f5e1eb4cb086d7331e3cea012c213004a658436b82110f3a1e843cb8f2d332e3d42108c213004a658436b827732d23b42012c4a10d6e084c13b824b297a009474e8ec11d9e37cc108820b2a0a00a445393c31d1a131c06680c11be2523c7074025a97a084c125802506a638a479587e302da39643cb8f510b2639c23f1c4a100921f8a714c0490426092c3d787ad0d5637cc1998e292bbe1f849e1876d0a7250d2714c35302f205b471a8e2927ee1e5c71f4df38f5e1eb4c404025a97a3bac012815d030a05e40b68edf1c62392c2ad93ec804b52f47758ea109421adc024824b004a542cb8b402590aa214c3f288a900d6032c9ca80251be63b9c71883331d45542e2b782130942542c72599630f5e1b5c1b4878caa1715bc3d788b92a163bbaa5ec21304ee1e7406b8e9c9ce31ebca854e178076576a702ce051d16393474b8e070f1e3a62703c7af0db5381622a87b10c120fac30085f903f61e5474c942b0d561e6c74b4213842636d674080d71b6d26fe3d797c08457124cabc42138456229405989bf042636eccd4824b1c9a37743c7879b1bc2373c6da834106ca52f46d74db58f5e36d49d28dc72b3e376a115c9bf042666a435c824b0f6218241f586010bf21eb40fd822b1b86114c3568e4d1bba1a2c3c7879b0dc237846e78de5285650cc6e5865931be66e21d1cdcb095e373a115c21333521ae41158ddd0f36373c3d7878f1bc20e8c2498dc70db71b542c787828747092ca82422b9c9a26fa109c9bf1c9a66a410980b3114a08ac250824b07461ae4ca886e0874766a411584a1042602cc45286b9137e092c72683a32bea3ada1d1c9bf3352084c40280b3114a08ac2508e4d10a651542b780cd2dae66a41258e0532c211dccd489bf04fa092c1d199b10f0e1a2c3c786db2b7641643978f1c9c0b66e470395bb0d1638147518f429c0f3c5c7518df68457084c05988a533521ae44df824b0f5e1eb41158e71335e385c35684530f6218241f586010bf207ec703868b1e0a3caca1587951ea139c673899af9c9a1ae4cb984ad2a0965ce775879b1dbd50d634684ad29d939c63d787ad1c2e39c435683e907ae17e430295d9119e159c15e99ae8457084c05988a533521ae44df827d049607ec726822b08a600fc3569961286a381ccdc9711075a4fe4cb999ab0d9e670aa8bc78f20b150d6344868b1d6e3d0c06694fb1c09381e70384b30dc1381e3d8860907d618042fc8ef71e3650aca1a422b937e393410980b3114a66a41259951045666d425984ad1db508ae4df8e4d042620141b988012786011ccd49951049608ac25694ed2bbe14e40ae85e30cb2035c75f422b8f5a3b5c775878f1de63bbc32c8db5074e1f4a109c047335226fc1258e07096612b42508e4d337a084c1158ea11dae532ccdd54399d52545ca6599b68457114c35c804704560d043d781fb2872532cce099ab274a670e782878f1e0d67063d8860907d618042fc8f471e0650accdfc78f1e9150e63d8860907d618042fc8ea51d6e50aca1c59bdb37a3a84cdc8ea8b37b545ca6599b733723b5ccddd9ab1dd166e6cc194a2b36f3c6477b95f71c35660e01f83e907ae660a703c24b137e66a470380d724f965ae3d8996ab36b1ae4370527d8d72011c7508e4d1d6e57d434688a711524f0c1b994ed2af2577c29c8e2d02ba00ec196811f01c6059c7234e4d8f5e1eb470b4e079c0e393406c8ea89c9b49f40658dee9c0f011c12594cb1c0e3934cd9c0db1e31393670399a932c226fc3d787ad0d9e0334cd98e4d2dae1e3ccd899b51d46620470259b58f5e1eb4c408f42b3631ab43d887ad065e082c7a18e0509e61c72726d9a9049626fc35c80470456381ccb086cf1c9a66cc4529427336166ce06d8f1ca25b01548964e4db2c21b3c36887af0f5a3c1c3c78f051c2f0cbcc404e078496011ca6599a92a2e658470c82c3019a66d436886cf1c0e385c7838df5298601b4b988e4c9c0f658412599a90d72011ca6599b3114a0334cda86cf284e08aca2a927d0efa381acdac6ad119e380acd9c24b008e532ccb0803f335226fc13e96d733661b3cb888f3eb3675b5c02394cb32c266d436899b2b36b39c479f59b3b2c21b6c39a872f2dae3d12cd8c77d28a966be19694a2b35b1b4477e59ab8f620fa41ef86d12bee0b7439459a9937e09f4cd3cdd3334b035c75759a3aaee374acc3ceaf09363c4c93e80cd1bf9660e93e9711057955de3568eaf2aee37f446780db1e2555de0668eaea9bb) (q (ReplayFast.packedGroup 6 0x66a40288ecf1b3e3bac5678ddd0d6e00a4a768e0f2e2e593423185290c7e12fc30c887e80a31b6c0128051189111fecd486b704561b6c71d86e100a30094af186ab0d6e08ac2ed86db0f5e1eb4aaa8ed11d8238bc018876d0a72119442294272bca4fdc7388e490ade014423f55e59d06097c6df555584e609746db80252bc61aac36d87b10f5e1eb40fd8de11b564fdc36b876d1ce236bc34285d302c623e271dc6db1d9e1b84567c26f1d6d08ae2ed95df0db639341158f391ea21adcca88c431d2e2b3c45286e104b23ada567cc431d2e014c35b87af284e11fc2b787830d9e3d1cb8c8eb68457176c1158de101ae3ae2115cacf1c9a577c36d8025188608ac74787211c6e572433489dd2aaa374a390cee30d2a310c74780530d8a07e422685f90f5a1814077853f2af215ac42280b3284e5794a2a94590d9e15bc79a8787068208b439097d91b25385e7408db584e236da115c22b1b6a310e3d786d72e2508ae72699510db60094621873532da385c12c971913ba3ba4334822b2b9238ea70bc6db004a3a841158e2d2b9219a470b8dbab2db18041ef8845284e51549d9c56f0f0e0d94ca24c4384463934ca886b70db64ecccb694550ade1e1c1a0999329c209647168ea104564f0c4538c42b2db65b44275993900265b69e19992abcb1ebc3c187850ade0d8ca2a8e8ea767577c36d80252b920cb40c7866907760d8c9d98dd31d1e2774aaac2571d5d4ece6f28e9b1c2f097c4ee4c43b32a1b82567c5db2bbe11dc7918f2d0d6e39347958edf1e461b6c5678e351886373a567c7af0c02181456794411d15310e36d80250bf21eb430295e3065a158c79599af188e31043b28c1e959f14fcaaa82591d55176ecd295df1886666472686c10db665b40c68e170d1a2b3c29c878f1bba4ecc45294270bb54ece36d86e104e2663a2edc6c12e2e15bc2ed86591ea52b3e70b996d031a009472686db0bf218149d995c90ad62b3c72553b38d1a1b6c01286690d4e57943c78ddd1e863a5ca7693b32dad385eaef996d031a009472686c1089a1b6c2fc86051e72374c34a874b3362211470b8acf0ad6572433486a72bca3ccc74781f90faa1ba479a873533152b3e6208063159d385e29c853f1c2e38dacd8c6950db655e4a768e370a72385acb6c6db32d9663e3c78eb698871de4aef84770db6009430086051e4616746e7998f1ca215dc62199af84e23aaacc7d5df1e4666946e786db004a312412f8e8b2bca19a4cc759a99e564e563559394b34b577ccd0d79b333b1b6c0128c48b3334fb4771599786da096ca1259959bca097c74d59939ea63bcc1158e40ab9300ecae4598f8f1e4e54795598b9e7a661e3c78f52b2d338b4af18eb6b2c75f64422591f9e863c9c3c89058a9e7096ca795395804a1ebc3d695e327295f067a395e31c75577ecce95df004a1a8439986db0f620fa43d783df03f61cf4be089830d0a3afc36682df3227576c74d57c18e7a5f0436697bb9d36095c75f55dfb33a1ccc06b8eb4abb70b246065395af761db236dd3952bbe4fe436d95db31bf637c24d84951db5637e6e5848f1b855f0601295c08db7577c9fc86db272a371ccd08ed6abbf4e5436d83e90c020f7caef99610d9a1b1ca8595d305be21ec05895bb2e02372c6dd80c91b4d5c0624d80d71d51577e9ca86db2b3e577cccf55f58e7a1112aefd3952b3e576e39e9984ab77371c06b8ea4ab3f009430485f909ee375427a5577aaee371c77b84b11df155deabb8dcb092e373aabbc49b093e3c3aa85c0250c1217e4a8587fb09ee1ce427e550b87d20f5c38a82bca72b4e5436d99531ba6661c77e54bdb316371c2498dc2a8971cec2225433a866372c2508ef6a72b1b6ca19944b0942124c9ca8dc2a8971b6ca198dc71dee12b47148ed6981365c46044e599dfa3026771848f1e251b6e72c8c091c621b6c7718e312aed1b6e60484b3096a009436d87fb32c2512c3cb878f32d23934cc18f1aa897180422a81fb0bf21ec430483eb0d5a50ac01287fb33063c7236dc7af1dbe4fb436d8eeea7db1e5c3c78ec11c9a3baa9f4c78f1e8d39660fd8c091b861ab430084550bf21ec430483eb285637847188dd31cb24e567148dca9cb357642578dcf0aae392e3c78ddc9c530094cc187fa981338a425681fb1c9621342548db70f5e1ec422a86850da218042fc860907d650ac6f08dcf004a0f7c1f284871b5e0dd41a48ddb1b6e0fa41ef82df1b7609646044e4b9c5212a42568e3f8d561a9c334868d08960cfcad5804300ba017c6d78db71b9e375c6ee8da70d7266ac6ed86e9059e38fc7038de09c7f07e43a583490cce201c1164e299c6238a46e94e3183f61a84c1a4e29895600941f483df1e46381c79d84871ca638a42b68e8f069266ac79a8eaf05be095c604c2c9181138a670383df07ca4f6c1ba4df38f5e1b549f443338ada5c049e542138e6a3c2a012c213004a3a9406b833284270ccc109827704f207ec42686ab1be5383e022816d2bbd37cecd280d71d3a1e7475b4df1b3323b3c3cd8ec690ab512c3a0474f80521d3a426c7b10f5e1154c894333804a084c13b82790f621ebc0fd8dd31b7e371c22a86d91be21a12012c02510aa370c426821304f2374c35b82771b7e092c3d787ad1be61e746ee98810eda0ccc29c95551b5537ce1098279004a374c13b8dbf1be3) (ReplayFast.packedGroup 6 0x1b243668f031e0e3a1c374874b03f21f52115c04d333d084e76183df07ca1b243668f07332e3a1a016c001042638c4757802d1e6a1b6c01283e907be4f6c74782df2bb5084e7188eaf04ae4f6c747402d800238c423080d480030354000802d1dd21cd4779402d800203540168ddb0e6a3792016c00101aa00b402682131e0500b600080d5005a1a2436d8025045639341398f470f5a11f474a825f2dae229c9e1847f314911f62b68363337d08a612f822884e71ec4368872905864f6c139833384e25e72139c6db1c0a08a602382288457000411583eb0dba1b6c01283df07ca3b34139847d27e20ccc1b58e571d2a30b41a3997a88fb1b54caf422b88aa000406a87b10f5e07ec23e86b10d0a1aac1158ec70f3a66a223ec6dd2f3600b434486db2b6e035c22a87b10f5e07ec75a8eab0da253a434286ab1d6d000636e86db004a000423e85a5af36312223ec47d0db636ec9ed8e8104be49f223ec04d1d49000606a847d0d6600b434486db0002370c13886e1114a02cc2d293db1d0916961648e188003035423e802d0d121b6c01288af0d82035c6d1980d1bba00049e188a72a4a0ce43c78c431bc1000636d80252af236acae48e3f0b4a1e3c0008de1275a4f046db46c18dba668223ec04d01ae371a016c04d005a3c046e380251baa37d40668ea4805b0094718802d1e6637546fe8eaf019a374a016c4550f621ebc0fd802d0da21a1435387351e890fae9ed99aa805b00b49ed98f9067309646da402d805a01340fd8ee70d4e096e9f6999a805b115436d87b10c120fac30085f903f600b412d995d2a4a1a9c426942b32b63d2472693e884b71b6ca928eb4805b00b4759873b1d7d00b645280b3114e4f0c22a86db004a1ec430483eb0c0217e40fd825b1e7e37543538e03109a50ac0168e951e92530c72b84871e52210c2d297c084b7229405993db07d20f7c16f825b0e763a4c1648e191bad096e36d8025322503560268ef71c623c4c06a804d1dee38c478984550f6218241f586010bf207ec355942b1c9a65da122c7b10f5a63aa06acf1b00a31e3c3cd8f1d1c0e3c3a026c0d500a266740268f131d5209c46e5404d80a2035419c86a101aa667402887b10f5e07ec02686850d9a3a2475482571b950136012800b2b4a03540288f17048a3c6437486bd009a1a44cce844d0db60fa41eb85f90f5a181415e825b1d8a572cc068e330ad63c6c29f9579148e236ccb1425b9d5209b46e5424581aa01443988f1e81ab667401280d5048a1cc475f80c91c4a5294bdd8de4848b0134012825b099613341228f331baa37f2122c0d5009a096c2668025048a37543968e08848b013412d84cb048a667212dc0d5333a009412d8eaf0192387ca528e8f04ae374a12dc0d5009a6674028959f0db600943d6868d04b611f428187211ae6213c9e18e8d08be00c4064875f32d111f670682711b4d096ecce8025294a385ccce825f04b236ea06ac02504b611f479f8dd51c06035475a447d80a20134acf86db0996355a12dc0512b3e013412d847d009a00946ea86c1333a1be42668def04e2368a37cc50100a2567c36d8d528d8337f406a8eae88fb0144acf804d04b61d0223dc4cd1449096e28087b10f5e07ec350825b147a1a1212dc5010d9a1b6c1f483df1aa6132c266825b1d263acc16f82c91971096e0128dd504b5013640e8ee3009a3b9c39b8ef2809b014476d804d1dd214040268ee90d7a1b6c23d88b510a611f40248dc2809b013401294a51d0a667475082571b8511ee40e8ee30d420144acf86db004a07ec6a98ea108f61ac436386cd1dd23a1437494f088f71ec43d787ad0d0a382c51c86f91de61cc477486bd0e460b0c16497031d09013640e8ee300a23b6c36d8e150a060134428887f1d41013602687af08fa11ec35886c10ade1e0c777487f9162565c77487311de52076cce8ea104e2370a390c04d0a06551a2edc4cb187d11fe3af8c4686731cdc78f425b8e6e3822028c0510b524e5419c80510b5265cc02885a90c0a17e42b1833904b61b6c0128353188214ec6ee422b8f3608aa19cc25b00a216a4aef86db004a17e43028ee30672158c79c853b18810ce602885a92729096eaef825b1dc601442d486db0bf21eb430293950ac63ce46b0879f0a761e446788ec91e760cb43908e3684b701442d484770f5e1804302879b0f2a4e546ee8f5104be510474b42459bae09c4759422b8f423b3a028c22b00a2091412d879d1d8d096e12280510456096c11587e484b71e7476942458bb6577c79d8f230db61ebc30083df048a19a43c18593328909162ed95df1e7608ac7918ee300a21b6c01287b10f5e07ec122825b0dae1a14bcd898284b73b2436d8e8f1ba6014c014825b13ba1b3c79a8e7b1c3e0ce43ef94dc867302cca1388a329c2515472983410ade062c89642459d923b8c3ad80250f621ebc1eb85f907ca18140fd83390ad638dc10f83150a7e002c61186851ba61b5c12d8e8e80a308acaef979b00a2577c1158f231e721eb435587af0bb63cec3b6847f1e66620401295e31dc61b6c75785391c6e00c4348846510922074422942707ae0f9479e86590f161cd42198f35115e54646fe8e1f2be20a6417c82c305920914747447f8e763cf2028c0510d1a1a24773873b1de5014611585db0db61ea423f88a7114a22a49e1942706e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4a491c3af088d244e1fa967291fb0fec9bb964291eb15a43b7845308b218bc2b248eb8ebe272a46fc2ff074210941b541f38cfa19bc005801911be23f40f981ab11ea026438e90c11246079c47586fb1225248e52a86fb134507ce4a1894703e6248c42a893d121b143c26d48fd91be19f433788fd128e07cc38e89230df645ca47ec8df0016006447a8e050132079c6fe907a91bf28ac49c81e711f907ce4b888f53076237c0f9894291eb25c447a890d03ca60ec4fd48f583da079cc1d88f49c0b268c005801914560264040907a83e707cc4974dfd810223aa499c933141a02044cc4de388a637f49c08ef108aa3c240d1973d1bc5272e3b089ca9c070cf40c783369bfb288422a8f0b08a66612494c407080624a227ec635011e13f26fac1e91299291e31487ad08ae11645234def8026002ca358de69b6b36d4283850121bd36d690a850321c9367e6cf80cb01ae42526cfcff901a23dc26b9c0b9017e3dc265ccf8b019641d265bc0011ce63ccc79f8e012b6a3aca626c6450b39291e0d18a468d831b049284c418c8a167a61fc6f9144130b621495ec9713109ca184b0b8c8e2c0e315865e908714043748842959f0a8470e4a478c8e18324f7c42f2db9210e35e884291b70a9446d49d38be64d3a4b8d26d12e1267614f90b691b7133c4ce48b58cee19bc37348a3a48a125492846f988a6115445186f911621cf48b648b19712127c25a84ab257d228e37c88a30e7a22d422a8453116222ee248849d203521fe23c89ee8df31be443f48b7948e1d8c4e948b588aa114c90d4481a9a61202458d015115f12a481548a388aa114c8b6487f88aa114c43f90192052123c81b487f88aa114c43f849b094e4af243fc45508a64b2424a92e890ab18f449e4851885e4d7a427c6272dd51bfe37486fe9087014c16488b729951be637c845508a6210a424c4ad2f51210e4219015092e405a421c4a30922409a37cc4ab0df1207621781c88e9f1d7cc9947238caa19449c047218806111237cc45508a612c424f92ba81ab140406a46db9c1602ba233c53f08cd1b06938857722fd1a2e1ad95428d1303d40788b0a899b308c58180f3152111f6022847c88ff1a3c370447d804e05b4133806a88cb101cb1344638c8e197a197c32f08c3035c0628f86865f43cc05f8ff484e757acc84426f880e4f7a12ed63b3095096e2b2966d0acd0916312865c81ab123ca6b97c8809b00cc23240258c5264da000c04d01aa096c787800132c20094acd825d1d8a0cbc78d879b0f22091212ec7990f42091678e86c91e25084676987a11e79013601280012b360f5c1f2821101aa0004cb080252b360cbc02686d7048a50dc12dce29000109160009961009a1b34cd1404d81aa0004cb080250ff61b6c1f4860107be660c1228f130d8e0b7c9fc950b010e0132122c24501aa009400087fb33063c74acd832f0f1e3c6a122c0250002566c197800132c21b3c36486d501aa00943fd86db33063aa477b8f1b1d123c4c78c868b2e3108ae79387a11d9507e60fc8e8104ba3a72114cea51d7215c475541f984b209bc74140d583f2000406a80250ff6375c38a93f883f3009406a80db1d6637540678dee81ab142c00099610dee03640fc822901aa371a114c6d10e81035601280010ff61bdc1f483d7057a1b6c22986ad32c203640fc8dd30d1208a40368dbb0d6211dc1158db701aa096485586cf0586378445d97311b5d08ae0fc80010dee142c35684530f621ebc42a42299b76374c28587b10f5e369cca788551b6d07e600080d932c21ac436d8e310d8e1b3406acdc71b76376c6db86e90a020b24a7a9458809b5ccc18c402d80aa519a000c0d527b6013406a8e31005a000436d81f90d1208ac7508e85008e08a49d682c332d63ba2115c001009a1b6c01680d51c6207e43a793c3114e5b5c74082711c0a656a0fcc0db1d5d0136026802d0002036c759404d83f203547188455005a0004285959f0db600943d781fb1baa1a9c1229683109a1b4402684cd1bfa380c6f78deb0d1a3a42026c1fb01aa1a9c718804d04b63b8a0fcc0010a16567c0128c4d03f20354718802d03f63abc759825f0d4e213474041f981aa38c422a802d0002142cacf87af03f609c412b8f331d1e091436c968281ab00b4000850b2b3e013436d80251dae035477e81f91e0237546fa8ea5099a09c461f41f9809a3b5c06a8efd0002142c016959f0db600942658c3f04e23a9206ac02d009a3b5c01480010db608ac78086910996118c42488ad01aa0a64a8782731e0503560268ed7000208ac78084cb005a00a436d869108c6211405986a1089600943d887af03f65814ad2800b0d0a1b2436681f91e0e3a1c78294f3065e3b0a016c04d01aa00b2139c7311e1508ae0268e310e6e3c2a016c04d1b8e000401281fb005a08ac6eb8dc31baa1a9c2308da3109a36ec35982731b6d118622a8001004a1ec43d781fb1baa1a9c42686850d621b447018eb51d2a09ce12c94a8845700b422a80010a16567c36d80250f620fa43d783df03f63ccc7718dd50d4e37f442686851d5e133474786d11e6a0b7c1648cb6805b00b422a87b10f5e07ec6e98ddb0da21a143558ddd0f1e1e6c6f08e071b9d00b6000871f0dee142c3a04001809a00040168dd301ab38c46e3402d80020354026802d04563bf20fcc6b10d8e) (ReplayFast.packedGroup 6 0x399c29d8e7688f718042fc847b0a0e1cf46f1450788f60f5c1ef944b0a0e131c22a84530d7a3a1c263800108a61bfc7508e670542266237fc0010102115437f88db1e0639a475286b31dd11bfe34880011e6a39bc75795c505421bfa46dc69100021adc46d8e63006656e44c1c26b1b75236e34880011dd2236cadc896d84e236ca46dc001005236ca35ec001010211542298eb31e023cfc7398ee71e66099435e80330d3221fe24995b88a0f11ec33e87ad0cde1c7446d850710fe1eb422a84531d0e28344cc86fb1435236e1eb83df2be921fe43f873d1e8921fe2298ee708aa3c040408f33092632da283c00b0032025223dc08108aa21fc78c8ef708f6386c2838a3c88f721fc23d84551dee020478c86bd08a63b6c0008fcb0cfa19bc2fc845709ea131c1eb86770d02006436d96270e6e3aa47898c091dd121fe05a8ecb14b511ee04084550f5a02d452d867d0cde002c22980190e3a025443f8f011e7e3b9c78b8e010a0211ea43fc00b0032025400087ad08a621fc28b8fcb1db6236c6fb490180023f2c1508ea890ff28e451286fb133d02d63e880b48e470fa474840b5816a189c31580190016024c3148c3f0ca61c8c00980192cb202bc8374723810219f43378722816b30fc43f80b50032002c29180930c9e004c4c18de7270121fe51e86610c8a19dc340887f0f0625a4527890092d30ea4a6a49018102115499693490a024c3a43fcefb016a24644a681cf12f51c8e38e8742816b068439193810c8e30fc327864508ca101c9a780810cee1154009868108a61d142238445031e572c212878327b221fc1258a4f016a4b14979973b206502d60098019016a0204480927f225e032499349018026006405a890121f2447c7c791df21cd24062838969013e26d243fc013003202d4480887f131924064b481d7120121fe009867727b2213c040845510fe4354040845504a2098c6da91f490ff19dc34087830102293c82e484f9f9663f4c914723880e0f7c22240818cfa19dc0408a5b12da1c8c3e8887e8e47020452d896d0c56068439193811bc6020452d896d0c560f5c0dc800107d2002c00c87350e5a0ae442780948e471c8c48c808114b6191c50381d912f5272e30d852901ea5a1a475c42d03911c8e0408a5b12da30fc2eb8b23315e2884391950314c228840408a5b187e25b4315872311d6193c6f1472392da020452d81a1187e115422987311d0e1c8a475c08114b630fc2eb896d164662bc22a845311d64b94995848f261925b64b6808114b6148c427871508a6115c31397fb09ed15ae3b7856a92db25b44e580190016024ca1049cb8102296c3e88c3f0ca6193c6f7938113070f7c1eb844492eb098c12682651fc925c6056906e92db37d45034967a372471c12b8fc492c70b64191492f87b24e6a27ed97d0669020627e8a310102288428c845508a6395c3988909a5a63bc497a45698ad228c2483d25d2486124c92745698a1e28f2040c08103ea281a040c081080615a20f9c40313f5020604098b301021cd427e866f0d02111c48483bb0ad210243b781f28ad31cd433e86772c4e1ca20f9c4470c9600740058453079e101ca3081f30b5215a448349098c96007400584251dfe1114203811912e207ccb73890881031cbc3998735010224bcc9c96b70c5e62ba4abd1d723da09648e2492f8cde1a043b7800b088e0ecc10f83a9125e29843b089d8925f19dc009824708aa114c9a192e5261a48b48f8849304a6260a040c72f0e661cd427e8081140e19bc340876f0a160784497899512ae258c7198a1b141a284c1e08a1492af19bc340876f0c96114c37c85d91c6625d44b3895712da1d8422e92e4932b114c22c810b13950206b4c8e49010224be0f6894c8103002c00c809908aa114c4f6892f132a02044f390a32179257e179820320f921fe232872889fb3b2c263845508ae114c7838e530c6a13f4c6884f70e5a4b4c97a926726423a3435b868d1dd23f2c6ea824b2b7200a482144fd9e0e13f433e86770e6a1cbc394846512be10bc3378455001607d4c5989952b325b74110887f24b24c2415091e09d93409476490349e0f07ac4a64efd880a4e72778c49520853ba6346803304ca56e2768c09f05da431a765c517147922de47588b69d93124c82a4e97876657ca6ffd5030ab62c1a6d4cda91bfd293e4f2877d149d3a4600082b89d1b115422992d325ea124c9904dff9bfe5c1a743d4bd32a5280600083e907ae0ae24fac1df12f5257e0fa895e923707ac0ef891a91cb077c0f888e492bf077c4af487f90fe27d24b3c9ed03c2259a4bac97503c2280243fc87f13cd395e22a84531cae5b3c2498e858942405a72bc45508a64aec42492ea9ca7115c22987330e56634244bc865112d39362f186f89c93104c3e187132c3e62ba483c5cd0b82241a71fc64d2c66225271dc7112d3115ae22984590c5a15aa484c5cd0b6a242271bc7cd2a0619bc3408b07088e0ca461f4e3388aa192409d96e731e138c630e8e298ec64dfa70fc637082a5a642248e168f87104c38987c29c2f1c4ca0049a39346642c80544fd88ae114c38a84fc9c1f19bc340876f0ee618bc702c7cd0e265ada6fec7132dbd295620a876e945710540dd49fb874256424e5c6310ad5268ec8784a1095a4a224a1c75f122524f61c48225240924e68e991c304ae)) (q (ReplayFast.packedGroup 6 0x3c2c42686d900863b4c0008e7d1bca099c01383df07ca1a7434f8f531de6570c3fe884b29d23cbc24593f106dd0dce005823f03fa3b4c0008e7d0f620fa43d783d707ca0dcc79e86cd0d0a1a7434f869b31c63d4ccc28f451d7e0ae418982a118d50dce23b823f1da6000473e8de504ce009c3d7860107be0f9430284a10d1e0dcc72d836f08fa1f843fb9441108a08221b9c23f06d2656211fc3411da6000473e8de504ce009c1ef83e51d360db41b5848d1e16538440088050fee0dccae196711ea63cbc4228593041255943478f3c80873b4c0008e7d1bca099c01383df07ca010c1a086ff047e3a6c1b5814f00ba3c2ca708801100a1fdc1b995c32ce23d4c7979565108a600479e423f80863b4c0008e7d1bca099c3d887af046a017c11f8f0b1c161e3479e84a118911e3676980011cfa379413383d707ca1a7434f98e31ea666141898c1e8dff0f7c1f2836d00b60dba021ced3000239f46f282670f621ebc30086050086017c02d8f0b1cb61bfc7ab85a7068e15dc6178d1d046e66142508e0b0d3e3cf237fc7af2f7d010e0218f570dfe26fc78546ff80863d5c74d8ed3000239f46f282670f621b1437f88052bf256cc1618e5b00aa389416799651e951bfe74d86c500863d5c76980011cfa379413380270f5e0dcc42596711e5e1bfc7a995c30fea02ccafc95b31cb601542c98e250f1a0b3c3678f4a8dff1eb4beb88c72f2e14e477994351e79010e74d80431da6000473e8de504ce009ca2f8801100a1fdc42995c31ea622dc02a805d1c4a3c2c4598e7b2aa61bfc7a58f1f0e660a1245bced3000239f46f28267004e3a6c021945f10021fdcae18f53100a214c1b98e5b08fa22cc7858059116b38940608ebe91673794a6d9985118e3cba27ec0010f5e0f5c3d683e50d3a13f4c0a4855a93a156c19a4845800239f43d6830d06260c447a9960b1c811f0e36789dc8dff0f7c1f2877906da509237ccebf000239f41318de48d133584b258cf48d03068c315954f299a072233bc52b0ba2158a337c00b08560a3417f937d2ee2069cc949809003e317cc1445c3a2723e5c0af8fac8b6f40148058499200d16ce2d98a9507222a422d9c397073a3072266c689099915ae2b585b318a616dc62845b38b8616c462b456b95322a742d58a9a88f7002c6dc8de688ab001ca5c41d3821259ea005c00b0cee1a040e981a108f615ac61f85d50c562c8cc57878308aa58ec3238a47149e4e0445b8f5088ab11540ee897a8ad7296c0fa845483a73c1c52d8c3f0b52002c2eb85d508aa253452581d312f658ec52389e5149e29841c2968e8ad321d4431447bac1a002c3378681036e29544ca400b8016281c0f7891888b32c1cb44950288ab002c50344018bf2180433041ad9d6a098c6ed40b5880206b2040c5f32e65007687d987d2501006621393a8802716cc87c400b8032101405a8a5b0cee19bc009800b0d0200742b480810ad61e149ec8855085253649ce939b149e383c10f8455116e11649ea847b05de47fc0f58225125516ce8ff82cf24fd15ae00e992f0031020600e8019080a020433b8013084e4ea42b59593048d15ae00c801d080a5aea22ac019053210cc040845526164d1c91591ef25060934a914569803a00643e687c31246383a23dc1eb124d007605a856914b5006600e894d016a296c0f380191231007600e8019016a393452d81f111f111664c087611311114e7f5825104d6489a00ec6312c1a19bc340845308b200742b18e370edd007631881a108f64e0400c80b514b6178432488e480331bfc33b868110aa536400c87831165006642a94d90cee1a0400c87831169006642a94d90cee002c33786ff043a02d452d8019003a557c2b586e71f8115ae0f5891e803b296c2ec85b3149e19dc340878d2556479c910824f1319006642a94d9149e19dc340878d001619bc37f821d003a004c00c83af11b602bc47a856b315e1be499b9803116d1be600e800b0cde1bfc10e86770d022154a6c878d149e236c00c8013015e23d42b580b50bb115ae00c8013015e0ebc05a866f0d021be40c78525300615aa37cc53908aa004c22980190df2479c91092fd25b21a64026904b108a0944a8348f5875e536421480b514b619bc34085a90b6623d40c481c90be6602cc01876e91eb19bc340845311e9236ea6c8429016a296c22984592ad24d7c0c681890be615942d9904b017e44a245ac3a902720dc2459c4290cee004c12383a90272115a42ac0b513ea296a37fc6ff003a19bc005801911660254b2a885491671bfc00e866f0016566442ac2210766111c39e82888dff1bfc05a8a5b0852246a37fc3b3003a142c05a8a5b087e246ca6c8409016a296c0f589471252250442a86bd8c2a19f644785b52c8915a60f8891888af60ccac9401d88ae288400e800b08a60064048856909f1115e00e8a2108ae114cc688569816a296c28f845508a6395c39b89088883101cac9401d816a296c2b484530dfe0074966845525da664481d401d8cfa19bc38e969f016a19f433786770d021c7420486bd0e6e22d42208785049638dc46d86f90dfe0f7423d8455003a002c22b83b304f60eb472685e1023218bc2c688b2916b22d435e48db8016006404c893321691bfe4d68a310dee02043a186fb0f9a298235ec0810cfa19bc3a287410f9a1c72283c0011cd6) (q (ReplayFast.packedGroup 6 0x132c504445f847e11f42fc860909ea00041f483d705721a4422f86b50d721aec37084cb18fe0a8473c8c431cbd1b8678e8c431d111aee252997132f2381c78e469180020fa41eb82b9047e39bc3c98f1288bf117c252860b895a372a22fc6910002141c7e584cb12da00043d686e12b72229c01893c31c56117c19885390ee1141e34880330542568a23ec0010f5a3c5c7398f3300661a6413284a508fa141ca8288a727861fdc02682090a72182a283c6b50d7241646218e9288fb002c79980010f621ebc3578f4308fa1ac435c868503fa3a4a23ec0011ce61a640199505114e4f0c3fb804d0ec6082211fc00b00861ec43d7860107be08fc0fe86cd04f6503462186850e6e52fc343869f0e621cf423e99450a0e637c9ed8ed68a0f002c3d787b103fa1a143438c430a0e3c5c78d8f1d0e963c640008fcb03ee112c37486bb0faa1fd456782631b95141e24784a727b6371a23ec0011d52398c75a8eb31d423adc75c81f70dd2112c35d874b1116212cbe484a71b7508fe021823f0e621cf436586090bf218143c6879d29f21cdca5f856309ea11f47558ea91d663a8475b84cb094614ec6aa447da9f206b61f483df05be00041eb82b90f0606b423e85071e1e129c6e745078956128c6e5447d88fa141c15086ff2bb63a4a283c6050bf2158c0008e5f0a0e0b2465d447d8c0a17e42b18bfd19021bfc28341ad80020fa41eb82b91cea06b46ed8f291e3211f42588bfc8f3b1e3400083e907ae0f7c39b82df05721f0c3ef8ddb1e523c6423e84b1132e1e723efc7e100023f2c74487df1e2d1f8600080db1b6e36cc6eb87df85920a844c7879c8f87092c7558e811d523ad46dd86bf0962030c7068059280a1f0c2468eb90f223adc50e869d30691f0e0008e63004e011c75586010c0a1684723979702de0d04a24806a8f1b0fa41ef8e0705be1e3475480d91b751e361f283df11920dd43c680dd1d111e363ef87c30f191f7e46480dd1c9d1f0e3e199b31bb51f0e1a48caa8f3b1b94c1a47938542132c646478d81ba3c723c1cedb0917036c6e1423f808656ec39e848b0e621cdc11f40d59d023aa47598eb501aa3a8211fc001047e1be437f8e5f04ae36ca37fc24d04c636da37cc0011d02398c1288dba847f08fcb808c488917002c39e95bb0f621ebc12587310e6e1b8c3728685047e5c0450e423f9b9636dc6dd8ddb1086375a108c6050c02167400083e907ae0f7c39887370e7a0b7c15c822904223a247458e991d2a125c28085711ab108a630286010b3a3aac1148ea91d6a125c2808d588423084411f847d059230346088479182911f60008e7505423cfa11fc001049a0ba47358fcb1cf215c424b8cbc84230004108824d1cd639d473c85710592318a108cc0117fa11e460140438df2010c1088f0b047e3cbc24f8de4847f0844785823f1e7a010ccc280011cfa0fa41eb85f92a3e39046f28ebf09363c7cae98e09056e06ec14f81ab162d0dce3648782808708fc79e804306e63a6c13d8c4886e7002c11f8f3d0f621ebc1b98f4b0d8e31243728a1d0d090dce38f822307d20f7c75f82df198508fe11f8f2f08fa010c6218e9b04223c2c2458f4b047e3cbc24e80011cfa1a3c1b9448b84223c2c11f8f2f0f5e1804302848b1d36510411f847d1e5d122e23e80011cfa094c24e87c2847f08fc6f24373ae323afa11fc04306e608fc1088f0b0d6e18041ef84a109164eccb8b448b8002122c73e4373847e084478586b7000239f47ab8de509420dcc72d88b90917214c454847e86e708447858de50942122c0008e7d047e1adc1b98e9b08fe128402486b7114a02cca138e192e2e551c2b780a32af638921b9c2111e16010c1b08ebf09421adc0008e7d08fe12840008e7d019a382401386b7114e22943fb942711365c5c14c82a10ade036c7a297252f2613b478f423f800239f41328ebe84231be400582111eae010c3d887af07be0f9411f8f2f06e61bfc79e86cb11921a7ca8f8e5b2e52382c3428e411d360dd4a0280091bca0d2423981610ba623c237fc6ff0f2608fc7978373000239f4347879d1c821e343fc88ad04223d5c1f58f4b0fc213ac3ef8e088fc31b74b8e998a8fbf000473e868f098e13a47a282a52a1d1e761b9823f1e5e510c334879d1c120cfc71280bb1d7d1e761b9823f1e5e1564a0a86ff09d61e4e78f84b31bc91bfe30083df0dfe65123c6c0011cfa00bc3d787ad0412329c18694991ea51bfe11f8f2f09160dcc1088f570b225484cc3448b808618041ef818d32890dce11f8f2f06e6122c2438e5a891718041ef812532890dce77983731e7a12b46f243739bca1f9c45a423f84223d5c30083df07ca18142d4823f1de60dcc72d85a10aea4f2c74d8375069234742558de486e708447ab87952b8e3cf211fc211047e1b2c1b9447d8f2a3d5a1b9c3731ead08fe1088f57047e0dce3ca8f3c847f1ec43d7869f1c164f8a108c60107be1234ca282111e7a381c79786d52a9a1ec43d78e0b1bca1a7c2558ef2842337942468e5b0086381c79780011cfa009c135804502de12d403587df0166310c4df8e9b068260f2021c0431da60844bcb8f570f261e647a984fd1e5d084676980010f5e0f5c3d683e51e7a08443ce99591e5e3d4c3c297d70cd22152021c23f06e63c2c9e580431e7a0844cac858f1e5d010e11f81fd06e6) (ReplayFast.packedGroup 6 0x371c246836b1b5e0d0c60d40d580020f941eb875b066e07e425a84a11cd63be401382112b8603543fa848d0166544472842298092013400087ad00860f5c1f299551be208a4aad8335293508a600082290f42373c7558e6b1d163b7c35c850701b608ac39d8f0e845300047638e651d3a36fc7418ec10d72011c6ef85071d9a1cb411542238c0218144df997e84271dc4a4d856484233b1c1898f2a81ab0f941ef836d1d8e3a2c06a8f2c835b37840008db31b7e0f7c1f28db706da035612797088093669c026804300021ec41f486090f5e0f5c2fc87ad04266054024873d0e6e0ae4111821100d606b411480d52a3e13d411f8fcb1d8a0c4c78d423f847e0c542538ec106263baa18ac7ad188e2ff43b082a11e8508fe0008e671ce6129c2ed422980020fa41eb82b9183e2fe430584a7093608a41508e6729f239a2114cee729f23c02108c0011d3a398c1148dbb1d52099c10842238016632cbc44211983e129c24d8ea129f23a920d6c06b000236fc6d986cf2e563772035c00100d636fc1308db280d70004131826d1cc90126021804d04221b9430287ad0f5e084cc0a85f904221a7c2b1869b0e621cf40248eab1d6e3aa41148ea11b7614ec2588cf0809301249ed81ac809300041f483d705721ebc3008605330201aca20822300923b0c77c8e691dae4ee478240498c0a17e42b18001323e08fc7328db31cd639dc733826d0092211a11fc7ad054231ac5fe8d6104c23b3a035c001035a01ac731421180161ec43d782108427002c00087b10f5e0f5c1f2833731c613f4108c23f306a1a1436686c90e7a55dc37182110426371a11fc679323108a60008e9d1cc60c4c75b422384523a9206ac00101aa399473b83151c55035671e8313062e38ba035c0d51d490136026823f334d013603580d708be010c11f804d00d6088c1f583e907be0b7c19c800107ae36dc1418ddb05921cec15c86cf17ed117e021804d08be01ac11183391b8e1cd411f847d0cb21cec3c584331b6e376c367952288fb1274cc4445f80d6088c19c823f0d21088e0358c4327b611f46f08223000236cc30083df328a3b541b095571bb656d46d1847f08be53ec6e1447f80020fa41eb82b90d9e3212111c2231b8d11f606b806a844752f424e8dcf0996392a066c00104ca25b2035c04d047e010c0358e811b76310c75c86b50666088c32c847d0942033223ec26b0c020f7cca2847f031a22942f094270ade1644b8b8ea484473ae43ca8eaa819b4f6c752406b8002088c14183331b76009c02382530d72367406683770f5218041ef847d1d5612d40c0994500d62a5c3ca8125031220a4716447d866636ec12983d70c020f7c2fc86590f1611f47528e071d7214e40c6818f2ef6564c723934f0692636461845399d72088c30083df07ca17842c88e4703920dd41a498d5186111f630083df09423114ca281f1031a2a5a199c0011cc50336000868f1cc5013623e823f019a14e402683330d2300049d1404d809a36ea29cc23f009a3aba066c23f009a3abc026823f019a3aa42578eaa819b3aa406684a51c0e3a8475c998f09971ebc3d686a933190e8e1d184b3096a3c3a23ec04d047e11f430083df1d5e3aa42658ed5096636ea265c60107be57dcaab80cd06c2651223ec23f009a11f47548eb509963a942808d5c89973ad475786b31d5211f40fe884d0d22092c6dd84cb1d421a943a044cb8002398c23f88a70fee4f0c34787ad006656e42658eb3286a082435185391ac23ada348c60107be54a4ca2448bb2e2396223ed3db019b3abc75484991d490146132824d1d1d0136026847d047e0334245805128663212245c001091653ec3488fcb1b66033c6f44691853e1a446fb448b8c16036c36740cd809a08fc02180cd09161aec367c0011b660a846eb46bb808608fc02680cd0916036c305c9011e2d122e23b800100a2182c7e58dcb04ca009c245889a8c17033430595f70e811ac69ed82828c170144000847d01b636cc13293db1b4e00041f483df05060b74b978db689171fd4059860b1d1207f442686a90915182e0239438819b11f400087b10f5e1eb435294fb0e3a1cb490f828300a2182c6e580cd1bed182e1f483df05be1ac412c860a8d6300046db8e5f1d2a1da46f5460b8002182c3588db3019a37a2358c29f0d23036c6d1460b97fa2fdc25982c91bb511f600083e907ae0adca7d8722809b08fc026805181ba3c4a026c051008600043d887ad08fa3f2c76d80330d3209943968f190d661a4430595251dd2229c26393c30fee1c7402682090d4614e46b08f1a8c17182c76d469180023f2c1328edb00660a6444d87f7114e182ca92448b9e361e3c370445f88be376a23ec04300a2122c25280db08be1cb46ed445f800236cc13280330d1a1ec43d686b32a4a3ba445384c727861fdc0268e1d04120a6438e86a30ec63772028c23f00020fa41eb82b900a2399c77382a1190a3b8c76d84b31b8501462fc860909ea08fc000847d08be1abc34886b10d763f2c78d850700a265c235dc00b0d6200043d887af099612942838a090e8239dc34286cf0f1e39e2358c00b00020fa41eb82b90f621ebc7378f130542132c63f899b091e1d04cd686848d23002c2fc860909ea00041f483d705721ec43d786b10d0a1a447378f130542132c4cd469183fa1ad435c86bb1d12)))) (q (q (ReplayFast.packedGroup 6 0x5441d783350222111c3e69798868b07f41a283ad075e262c1a3891485d30ba44c583ad31950d1e112812722ed0d1633f8347068a45ea1a3c349068e47ca33fd23d068e460a19cc099084a2782055c099085225dc04c8427084a27544d489e1137602ac19c867f13150ce60fe81fb05d2089410191b68157026421389a9084a278421480110036054448a81271376004400b80ab1da10b2e10182e923ad007638f801d05960b2487440b98a9613c204cc043013101460fe81fb00a23abc73182531d0101460fe81fb067201447374099817220fc0048017002207fc100840907da379cc968098887b092c3f140b9817210f44738447080e100c3fc87e50ce207f434181fb0ede22cc4be9285054247c23f2c1fd03f620a43f297b705423f5c12b91c48ff319c4004801b0d0607ec33f94610ede1fe4414880511d2450c150914c91d323a415081731fad23a60b990008ff307ec94291f10ff245d2473c43d08891fe615087f8887b07fc100843d07da10f421f81fb03fa39740d081a30ce21a0c47888e7129e24744be83af03aa1dbc3e888e891e310f421f81a103460024008801b0cfe0e9ca3081511c4e245221ec43d11e207ec0fe88f59f82632c3f1c6790ce21b9a3a7c7e30ec21d3a478c43d3196262a459c939116647f41288ffc91df25d4b3348e983fa07ec4e688b7130a080c49c48e583fa07ec4ab48db894a56e243fd1db24720a7c84e46db92ce3fb412891f28cff07f40fd8dac81730f749c984070012005c04888db1b3e4e4c2038009002e0244ad3867f01725084263867903fa07fc00881fb002e1ce439784e905be4f8c05790ef21da434c86e90f50d8a124c34c803304a656e233fc4c70cf207f400881fb20fa420c33f873909d2424c84593e30d1e1ae4129803310fe423233fc67f0cf219c40fe81ff0d06005c83788e505be1b6a472c72d2131236e1ee93930806101c46d8009002e024406880c511ca569ca10867903fa07fc00881fb002e1ce439784e905be4f8c057906720e641b4832906b20ee1a3cb7d48e581ba034485888e503fa034484381ff05be42fc16489b703d62492472c7352181236e0048017012207f40ff801111ca236c06880dd018a42c483a994b05be02ba472c011002e569c31385231df625c246dc6710d061dbc00480170122425493d80d31052497c03f807b0a4624d245cc1ff04021014c7798e907d922de4e6876114a122d62148409272522ce131824d1fd122b60ba8f92915322a40bb818103063e5a454c8a9201205d47cf48a982fe05cc8a8416b82d622a40b38173227922a60b58f9f02be3ed20b5c177030205ac7c948a782fe059c8c548a5880a226e00481ff03f6005c70898ee8553234c46b881310820aa41e284389117191c00880172aba072421780ae90ab104404a485383de078c496484d9ae632e2423c847109a456c2539154909b125424d9156908f3e6c7cc848f1f39210e0cf8643108521160ee81d11259210e25f95d0907f06843d68415272520a64c88761134920164778761121d1fe64c888e901e224823f2c97f0ec2261a3f1c9d10ec6290a3a7c75f139105e6365952682db01fc03e8b1682c717043a7416182c23ecc8c48179227505860b08f9d02da453a0b0c16302c2401a3f0c8bb20291f7e17197ed0a0d1c8e00083e90e460adc27ac72d09e91f56006800301251f0e2149930884304b41bf877d08424dc23d4c4792c491e863d5861b106517be26985ef0a851e7621794c48f2710bc3a5478d85d650a23c1c4070c5658043c1934e8f174d7cbd184fc8f07650c38196068ed3191c448474b8c8e531400581c8868f0d1c1a191fe868b460c1a291768e4b095ca65470380da00d40054701a6be0f3c0dc46e18c52191c20a934f2c025bc4a6281c900da002a367c28d1e4a4ea235dc05927c91ad637586d1049d1acec8e991a8d231914a5b46858dda01c4262400b80164d82137c00b04dd182e00597608c13002cc7a45db8016302a2d2c00b2ed1159600597e4826f002c09b453b801661d229cc00b2ea5141e0059758852b002c14a44fd80164f7a27ac00b1d79132e0058f4088ff002c865447d80165a0a22fc00b0e490fae00596fe8747002cb77433780164f4218bc00b0e010c5600587028627002c9e943118016518a091c00b0245093e0058684803f002c00f422984fa5d52108d3e30ce6131206ad3f3000655ca026c83f0871012602491270a064bea024c5010a0a4442021c043009a012406a822904221f9412742bf8ab2062cac7424fa866121ca1983df07ca0dac6f9824f09960afc78e84a51ddd0afe15f84a532e90afe26596d2849f50cc1ef83e506d637cccab423f8ab2500a115ca6f1592078c59d42298086013402480d527b60f5c1ef82110fc650ca108c0490dba013400082890b4907e629481ad8c365a1a06ac0d5009201340d687af0c021814a209954835b4f6c06ac0490dba0134021800107d20f5c1f281f9050a08a41d181ad0422035411f8db31b9e37742548dc30d52556c39d88cf066a36ac6eb8da3057e08aa11fc00107d218241eb86010bf20f9430284b5095a39ac7958edf0d52556c39d88cf066a38d479382bf1bf208ae18882a517f1084676384b51b7d06b66db84b51d15035600083e507ae1d6c19b86dd050a07e41ef80d51b66373c189849d035a) (q (ReplayFast.packedGroup 6 0x10c2c6854d0bbd00460fe81fb316900264c587e310a618acaa780090f460f3c9a7818f319500264c587e30156214c00e829903fa00240ff801103f6005c00d96e7008609fc1dc85db085e0cd200dc98b0fc602ac31588530c8e198400e82992a9e07f400481ff003607ec19487310bbe09fcb0683b9085a1f7c19ad8cd14050ca64ad898a805f20fc429898b0fc621143158335005e06e419c954f31961f8c9a786710d060ca44c580ab107e214c0d08011002e010c9c9842d085e0ee4057960d0d021ae43af8a5c8d7327c40f789028d03498c06390f6867307f400481ff03f6005c291809505061ce415c402f9316214c323800903fe006c00b83cf005e1f943c4402f907e262c3f18853005e0ce40d79420867319c4341840d0ede18aca60885522960ce43a7860330a900be3f1862b10a6191c3308671107e1a0c4c5840d0ede0f5c1e781a103fa00240ff801b03f6005c07794c110aa131c19c860309ca138cc2b97330e9e1f7c8e991fd24c649ec9248731005e1a4c93b86b911b50ce631586470cc2553c1eb83cf034207f400d868303f6183434085370a960ce4be243358ce21a0c19a876f0c5607f40fd87a3079e06dc9a7874f250a632c0c798b52a9d1e8e32381fd03f61e8cbbd827e908b02ac3388683108a0cd43e9876f116e4a12422c0ab13ee242c1ce86710d0621142f185e12c1a5b9c3b788b7077248ea422c90b142e173c3e99272907f214c4c587e3015607f40fd883f082a10b4422891d04fd21164c587e310a620fc21681fd03f60a0c4228b07015607f40fd87372a06243c13f485393161f8c055897703ba280a422c67103fa1a0c0fd969305ca1dcc49383392a05201631583ee815719c404c89190d0621141d6876f074e0ecc14c801d114a4a14402874f0156214a452c6710d061dbc04c87d10876254c75b880510a707c445b484581321014c7781fd03f65eaa3f1c7e3116a1f8c4c58845114a0262422d8cb2da227dc42988f3108a27f449686710012006c34183b113821dbc3b0895b12ce27c4090989301ee035c8a549678c8e50fc2eb873d0489256e0fe81fb0505256617a801c92af47044ab922304a2413a4abc26b04a63f9a229c45312ad254e0d084112725254630a96452c85250e1cd894290ab18ac0048017269e2154a60494f8012004400d80170a462d4a4a6d4470c190f0e1c883f526f2507c1e19634866b103419a49498722244a4a3c52b0ba216824a0c20f2dbd24e631987c88dd71d143758746926b274c0e44933a7b60a1a495c03d2ae524a600193e4924f1054c7d492587521e1a490c4e709ba152c306491f800e000c0ab49158576566c27c48ed835e53aa233c0f71c6100c601884669177127c45d4849894a2122392c0012b390d163128344808f011c39246918ba21a42370c83f0dc1239e20298108cef189433b46858d3a527214ac3db05291396272868491c3000472f489b800236ca42ec0011cdd20a6bd1938489975ba4265429b8f560a6a3fcc42b313d0b4e20f82d28f6f5c94bc9472fb18e5c12304c40d0c110f1e31f83c689170ffc42e42cd883e0b321f4d60d312d085e34d821686430004190429587d20a5223ac4251dfd10d6183875884030a34c35401d9352246400e89a90402101420888e68403080448a89ba8403226cc7786f7040226e44d981dd03de07d44a888ed136e58ec3158b2313624d3c4d780ef0ec210d2100c6710d0611d4100876f0e5e27f44e088e10ec2122a397c6710d061dbc0f788e1100a122e217891e840363bc37b83dd04022384021937a88eb07fc0fd889b31de1bdc1ee87150cf219c40fe80090022006c9ea84750f6e20a421796dd27260b7c9e687231cfa3a6c779872b0e5e122c785869921563cf23dbd8ef0dee1c5444d93d50ff219c4341862b16464d3c3b7874f01de297448f842b085e25644a9895b086b10d43db88d11042246a48fd8ef0dee0f74004801b27261c8c7a947f9837a1fe4b7a862b164610ac9a7874f01de247c0ee89fc923f07744f489c113b6187cb3e401d803a26a248cc41312310076178801d1405211642287e312b5007620298ef058607f406e82ef018a035c48f842930ba248400e87370876610a00ec01d0e5e4482490c94f03be26143e88f90923f07f445c84450e5a1cec78c82c91d11007600e9131058e48a248ac915140207f400c88a50e5a119219ac3b10669247631b87c90ce21a0cbda989d077123960fe88e5123a48041299278923b09341329226917322e404c48b5916a280a48dc37905fa61ea48cc71331dd23a62098dfc916b23a445a8a5703be25da48ac427117123a600b862911d21054b2387cb08925002487c3310771240629b960e91f3152ca2348f188560dd2474c8e912ee07444a448e991ce22d60d187ad1169239e3f18a0290531fe44ad81f512dd1fe60ef81dd13ed0146c77873700a11f960fe81fb2df90cd610081fb06691f8e0f489488f47191c00481ff0036005c23194710e6a1e263ef97328e3f186c3af85af2f0d0cd619a81112f3102ae0fe92010cf2004400d86832c32055c3c49185250e4f341a480ab24b119fe17e965e868f16f43be87a2868b19142e8865a86731cdc14142e98c6e28aa055c57713bd026619c80ab0132109c2128429079e19e4008801b0d0608040fd8785135225dc4dd82e9068a) (ReplayFast.packedGroup 6 0x188452487d12abe101c31581a9089a113c3c4865f0cc620fc48b8a1f0c72142c2dd874f147622043ec8509014a589c4de4789ac1a557c315956b035212e4225844d0ab637fc2ac883f122e275c52f81290ec2465caff92c28c4312e452644d58c32134626985690a8512e645a88450baa17442d4844b0f12238c48884d1144e23ec25c885910e61e0c51687a3104a009449b956b0eb603bc2a344d19222238c45a88450baa17442d4844b089e134448284b910b22184310893f2c0601e426984d50c3e1bdc9d08a448c43112c227807d0c42134a268c8e3116a21142d4844b08a2134430c885b10ee150c077962311ba22343d148dd8f06251242dc91111c622d442285d50b52112c227885b10ca12e4269807900fa580c46e491191c61e2445a88450baa17442d4844b089e282c47b8a110c32134450c81e30f0624c443b89712c05134630c88b5108a16a42258451089e4e8401286f70eb61342471c78911c625ec50548e38f12222e28d851514451e2642285d10f12175448288b5111624fc29c81d712d5222e0f189048f83148c3304789908a16a43c4888b0f1221142ea87c103c624423e0d92d11691e8e30e88b5108a17542d4844b08a2150c2a080f30eb6009448847898f46131c45a88450baa16a446e89310f8212e442c88730f061e244a24783889611443c147c18f4624c428a893a8f47189c45a864512fa1e8c45a86272ad603bc29c88450baa16a422587c10a8e1d6c012897303ae24423e0c8b5108a17542d4887110ee21a442d87c10f9e286425c89108f8322d429c86270c8a19844658a3712e6190c3e047a3916a189cab580ef0a7221142ea85a90896114430d854310ee216c4bf831911c612e40cf87a292ff22d4322897d8a163bd2471c8e30b9e12e24bdc511141d1fa61a487e892ef130404c48458c8a2114315865f11871f4445a4837906e230a4b8c86500f2134a422c4d9140a252c42281d129b225e2496c6290f9e197a422c845129524a6322896e916b281426cc4d912511ae6228844d1169136635c8a1f12ee25c431584d9145e292429185d728e224b24bbc97712f61f2c52f497b9c76297a4bbc4d9145d25c62e2879292df189c291865c928f19144a3471b8ed61c6a4b6c03926cd256e313852328e12566021860c92a712149f28669000611c24a7c4710ced23cea0a95e13269136647987cb09b224b45858928925b07744bc491db2de167a479c8f303d2252c51d8a5f2ede26ac9ea86b891e723cc524490388224d4c041934f0112169247fc62911fd23ce481891d0f96240c479491d89b2131c48e492983d2252a48ec44b089a4b6c97f891988de11b400195aa9217112c22896430eca50ba481c815149123fe3e5865e902b171450f44d98896114422785a903d2252c47f8a490c3220544bc81d9122e2c8c4eb87930ec6297c2a087cb2d324ebc43b86f700f2136240ac8ff03d2252c40a84c70c8e292452685a908961e4c2ef8a5f16464da458396e313ae278c3c3818f07221df494848ff8bae1ae60f789168af31ae42bc44b98896113403284b8902b175448b85d10b52112c226844f143e2924032851b0c3207943c984b91296297c42c87cb102a5a6247ac66b098923ce3c98a5e89a313442b4854091cb24a423748158dee205245cc62b08224d4c004934e916f0bc4a1448b58d7221f42bd48a591a6136643284d8911b188c22584510ebe1502445c62308961144b16875f285d20fe41f897890ab1f44c1c48538c8e18ac33045f18c3616bc2f8484583c6245a41fc5391295205643084d08fcb223426947e3833e114422786410b7a20cc43e874e8f83113422780a10a111e8e3c5864311fd1e4e22584510ebe186ca178eac8f17186c2f84789889600943ad854701de588cc9689368f071d7c30d85408be3112c228844f0f561d7cb1485f08e9f114422681290af517963ad80248a8f151c2f28548841f083c37282888e970a341e8830505724e4401b801e8e071c0c9708495260d1c0e25684a1258d0b4620f822505de0b4235cc44f08a220ca35ac4150c6e5bb2341c38507160dfc55c411b806a611c08d46818c8e117c0e44679882a6392245c2ed05165c6c40a848a8ce315d42b891868cdf007c08c811f0106626a319c4110371182e1ec93968c13461c8c685712315089e163804b044d002600487028bb7002435a45a580121e4a2b2c0090e9514ee004878a8a7300243c14507801219ba005c009001509be004826e89fb002430544cb801260d223fc0090c1111f600485a488bf00242b24137801204da21ec0090a750fae0048538874700242834339801213f219bc00909950cd6004847c8653002422f431780120faa18ac00907450c4e0048336849f002418b41ff80120c520fec009062507ee004847e8247002409140998012093a00fc009003d013e02794e680a353f43e2401785e207a4534400983fa00240fd88f50012092c33c86710dce00240fd81fd002e2564b3340179406005c0048099080a014400b843b117105962f981c8815706ac844402f8c661f0200ecdd904ae098c868401b82ca05ec7d54017801210f447240118c2a172c31e85131c7d002600881f5001100464c587e30156280a004c98b0fc602ac017800912b227da004c85313161f8c00486470c5606844a78523111621540088b0b0316))) (q (ReplayFast.packedGroup 6 0x21c46cb48818c7a2b6219cc0a9067121de28b851d1add21c60f88ae490bf0bbc62c485b8a2e361242cc63d1b09215e0ef81f1150d0b1616290c6908b211463182f31829211617682ef180520fe5c882ed174520ae3b08948904b5acc120805b2ad1116632388ff0f96116240ac42f0f3a072409883a28fe718acb00934f006a1fc6216868100da53123ddcb0700124eba3d1d6152c611e5e19a874a8f2710941d395f28f1718dc70243cd90de111a162c7ef0fe20f3441582c48be3189c2918efa8af32c1c07e93af2de21f64042813689730ca4bff444f8fa21192226c6a908d9049609284b903da28143c581250972079c30b819d0852113c48b96dd149a11342da85f10f0e278c3be85790f9a3d522f8c4b9024a079c48b844f08a310243e695fc889f1e2c21485f108061e2c09284b903ce185c0ce8451089e297c48b89d70f565b749c5844d2ce917c63c58429024a12e40f38617033a11442278a5f122e1eacb6e8a4d089a16d42f888890af2292446a877d27164db44f189d70eb6593a3c5c125097207544bc444d889a12e225bc5312ead049625b812514b1142621486490a1230b20e6c649062a07322bdd38312350496092894a89ab10542bd938709aa0ba23c4c13f275e1e0e042808b003d1a7634e869b124d16b60db83cf2db9049609285ad0b9a172c47b45ad824a16b4aaf87928e9f00e4a3d45ad8b822922226c63b0899162609f81928af700f4aad9677124d1356b968926824b12dc52c812509aa1e4a2a1c649185a10a49d78b070a1300240e444d589aa53640ef8978824b049452644d98c7a243226ac1f1122d113631e8a32889714cc0a281032acd06ee2c48591039104964a584b90b5a142409281bb160e18ec225845101de042c3cb8a270a8621cc44a844d0c9906ee2d685090c760494225844f0a3a184c9d780790e9d04963c484d5024a06ec31d88250896113c0fa89eb0a3a193426d88951326218420896c309a506ee09284d50f12209425b8a29096e27e426c8a410c6206ec2bd86fb27aa26822bdc44b089e22943dd41bb896e01e403f81bb08222682092c4d50f12209425b844b089e652403c8125145215ec3f984d28af712dcaaf87831481049626a99492abe1e2441287ab0af620943c58125089b145c5114125824a077c4b24125aad617cc226844f0c3a10a49af8125013a39fc511478b8c76652403c844b089e21122bdc63b00f2112c228844d089e289c28e84d310be21b4443857b033e04943c544d58f122094225844f01de042c08487a3102a01e426a863b107e289c422c51d0e9d20fe26a863b104a112c228854310e62254485864d0a3a271226ac4b7148228a426a87f38a2228d23d1c109021612dc3f9810b02121e8c0778825107e07d44f9483f8c76112c228854310e6225428e864c902b04240858789102a1e8e51387a313892056084810b096e20543f9c7f3148120565af85f30216147440a81df078225aa40ac42903920624af94789896e112c228844d145a294c28e863b0c262054077810b148a150c26a887100f201fc43689a70af6104409281f503be06e44ff878912e5205625b8a53107e652440a483f896e294c309863b0a3a112c228844d089e01e4269885f10da15ec09281f503be27fc30e8972904b12dc30a861f14511e5e25b87971482186451447f38f46273a3c1c86310ea1e0a3f1c1370c391e5e3088613144d14262d687970972077c284955f09721f8c0fa895c8fc7557c25b844b089a06dcc3b965b07a20f3c0429775026e007c0e280590fa64b1c81a84eb01b24bd2284ca49097218ec3f187f30c2a18ec31a844b08a21134227959930ee07d43d189c312aa55ac5af80ef010a14244e347f392e629143f9881583ea27fa3f9d8770c2218d42258451089a113cab58b5f01de021451b85098a8604dc28b88712ad221a404e85088fc7077c25c47d9885e0e8c0e247a38c36242a3cbd92d096e29643c9c1f5140916b62d689168f1718744b5474f8e9e19323c4c42902c91d3e44b84d28d7307f440c4621880e10a429d461d88520594ab545e5aa6619322d6c4b703e2296226cc4b70f2627e21a8c22506a112e652c84b7897229342d684d911861d3c45a84b7089a113c50f894b107e101c51d80a10fe639fc4f181292bfa245a26ac44b08a2113c26a45ad902a12da26cc6210b5a19043c485e509b204a448b44d9916a16b43c486410bca04b44f18425024a12dc30e819d11860ea4afe96b907a2297c26c836e8bcb12dc30e819d116a112c228844d0af61ae443e87ab10e6297c2f285408f1316bc25b45ad896e16b44b085af0f1116b625b85ad12f21e263a788b5096e11342279607328602740928e7f14751d3e45a87d1143e142c33185a9116a12dc3a786610c72191c51d89790a1a067c517992d0f16297a3a7c627111513663d587790af112de26c8a050e9e29244a584b70f12175c48b879714be1f0c0e789788f2f189425b87890bae245c25c8a4d0f56188c3f18efb12f11e263e88662896f287c25c8a4d0c4a078c48b85d70b7212dc52f87cf2d72118c3c389e312f228ec3be812d0f5257fc8d644b783c6245c2eb850b033a1eac31184b712f21f44a1f44b78972293450f85b908961144226844f0c821ae42bc8887025a215c4f184b707521f443cb92ac8af3114422685788e9f) (q (ReplayFast.packedGroup 6 0x1c4c9c845cd8b82173457149958c2226524d0c6150c2636024cfc51d15a9266e389892693330f6cbd18310828b1924217935f039205141d149978a2e147469b49958c2635ea38bc13f2cb90c060f583010e2e264e0ef8afe931b0cd4500498b826a007a180c98b0e2e07c40ef898d06022a324c7c1df15190c06bd08109075e0c04b2a8083003e04fc0c8498d83be07c438b8a8d13161e2c0ef871717ea077c9aa871717b2262c38b955f03be2ee45f585c1131a2f8a287c63d0a1e5a724c6c63d0a1e25424c5c7171313077c46ec1f517991c5e32488dd08221c5c217828d26be07240538315011261e40d9487b8bd606b238bc8dd0e2e192421481c9028a30b4a6c887b131224ea43dc4292f461044057887b000a19bcca449898c9210a40e481452f46068cbd0831110f62d7cca485f9064501de04180770bee18ca33fc37d0cfd1c5e0fa871728f1261602c801e8e2f5b741ed83d9027623742d696e70c9207d438b898b1312262cb7396dd07b616b4324898493175b741ec8955038e04ec2d6935508225b9c324864b13191c5e0fa864b131e0ec44c583b10e2e1dc40fa8d5119de1d844c8d28501ae41824c7c1d3130b192c4c287d30ee233bc68d94a7310926361db844b05ca4dd408496550fa617d4041801f0a4a01642d397d7067a37541148746931726143e94989821206424c2d3550822068c3898637275e249c46c82b901061aac26296368e2f068c31b93af2d32540c27287172c6d074e20881d291bb23744c0c1f503d62d2246ed4d92915211641f885b0f9e365c4438357907e216c31b8357130a2604c01992d1c0a61c433c884511ba43ea4c0c83f10b61f3c1ab89811b2d261ec5483ba930b0d5c5f781d715c925e6345890d06520b7a4b5c00f0006047a4a4c3271b2d0d5e41f863710b62d7cab58429034210243d6992d0f9a381470f86792ffa110c037956907da0d5ca71485b9292216c4b5883f275e25e44bfc0850f96387a4bcc83f12f225aa42dc85b1a9523c611d88f092f31f2cb238b0b08b22c1c33c818b2ab925964658662913f17143b187a6912f10bc37046b5aa06249c39686b4861f203c1f8841b05160c3cc37485f8112007a41fcd99112e227c41f885f12ca53541d9898492cb25fc64a488988565a8242fc83f1112217c213885490bf20fc44b889f11121f44b0d885e9113352c42d8889107e240c4a4c9791a9520fe6cb889f112e25944a4883f110e101cb5d8985992a0bcc62c483f907e324c1768cd2907f20fc0f58b1305da2c6a41fc845080e4e740ef883e9293365c4a4888690bf217c66a49499b2e25244c0c1df17dd252644f894912c925f606e932892cb25f46a5896503ba2fb24bec97d130207d40f48b6e93032d0c0f58d4892fb225c4be897f85ea352a4bec89f111232544b0c42f051a10444aa89350fb20e8c09b97af26bd24d609880fd1269222644b88891a95252e9c1987a912f366431cc6391296225a43bc7d528cd18e643b86390be218e443b87d1112e06a444f8429307650fcb5a8097126225843b890c2929707445f7489796e218e443b844f112d245e87b80bf1ff9225e31c8877112e2dc431c889f10ee557c59187711646557c4b080b111ba242e3e89132912f14e45b848779a9607a46a5889f0c72225c43b89790c8e10bc9af81c9014e04dcc3b8b7090ef245c4858b71164625f49ea88771295245e48b890316e125f60ee8bdd17a65dbc5c848979a9607a46a58639113e225c5b8497b8bae091244bc89712f307745f7494b83ba252a44bcb23112e191cb1d897312f2186c6c6497992c2244c415838519bd25ce0db965b12e30f3c43d48778c36187c6bb44d388ba134a42dc1e916e118e66cb81eb16e2077c5f7896b086618e444f893f10ee101cb5d955f084e1194220939b1b0a1dc44b0926310b625544a2496b9b2e25960fa8d4a92c334343b28d8c8e1b1b943864955882262224a5c82b176524de2038936922f361442dcc952ede35f231ccd4b1b2e07ac5b881df113e557c4aa863917222f94c6d83ff0ebe58bc48b88d50c6a5664433956b17661dc407781ad0bd65a7406c8ffc8c73077c4aa889f2abe10a44b093bd2b3221ec31c885b129524de9b489372dc1258664a8d7d26a233524aec783277925565f7889f1293557c4a48d850a2e18f44a5cd0d31ae25446c649499222595408487e381061f8a4a2c28d0e6a1cecba782b90cd2087a49fc635277a61dcab5808501fa04dc3ec493b885257ca46ec8dd1746028c5ee49378be65d02498c93100fe01f45894931991201ec5ad491797462f4c9a88b90832b04240ca4911820e0224ca4489f913e2b92486c7af2811242e20e8bee920718ac481489f83de2292092c125113d199e092866691f710443f948a595ca229447d4905880a1c54473828d0e861d1c15c872704fa570247dc1e316e123de20196268e0b1bdc1ee869b080a239c14693cf00321c1413d86cd2e8e02643d7868a8fbf10bc0d1871508160a34b7495a92e72280404683292ee21f7a452c8a511c7075c5f748dd813e028466448c3abc25054a6048a5914a21c245ac40d0fe5229629c8d4a912f106c66a488b851a104421781a32dd25ce4bd9832905c61f7c05480a711165dc2446c3a32fe5222e2fc847e866f102c19b820b0e0a5b7a444c2f119a9221e0f58b7090e3) (ReplayFast.packedGroup 6 0x5bcc03c841115822a9c1c886fb05ea0aa222cd4850c8e068c57594830f5a18a43e596472de24ebc22c88ff0cc219e4a08858d2ab929ae20d882a945f520c4818ab4944307a4535498d8c7e4eaa3fcc45d0b8a493432c924489a7186425f850d09a51a9e3248a2e84ab09541468427080a1a9c51088772ffe1fe4393898c94e31f44c1d4a09941224b2533ca6714d229c453c43a7874e53521c6caa715d62b0453d83fd15c50e061c6838127e90e36549838d156d159e312856695671b7c0338f6e955f0f4c149974495332a642424aabb18e503c3a34a71891629c2554c2ff06792a862cf85a30a624e94bf347c988261f24bfc980e95374b2c98884ab20712a6635d86d08fc363b445887e08eef3fdc92384ab24d11b4636893db05c116ce2d983950eed2a5ebb78ada952301fc03e8a66950f14e45464a8590be4d4a53fca7f164a03d45ac4a7f81e203cc67d4a6f8a2e35b2530c7cd30c5297e149801e825304ac0948bba88f710b420881a3051a11ea52ec3a12b1909de13b966094b70a4c522447b88f62434387833506525e423a5ca07023d11ee146842d082206849c882b91402020c23d83ed05ba02a43a54a599366193252bc77d18652956b789465160d294e3be8bc294a304ac0948bc290b318ec42c431d863a076e52181f103b629440a28a5303d65dbc53d96f115d5294e0f88ada94a30c045534a4f8c7a3502526c1f11519292e35286a93271292639397e8948f08bc1424a458856514a11ec23d05c125e6000847a872716cc1c987768d4f0a349fd99290d4e00044bc4a41ac22223a411d8691129076e0ed831d83e22b5a0f3c1df03e229fa0edd47f1482291c3e681e72d32540c3c58b07275e1bdc3ad80ef00f2076c55093c7088e10941bb886f15562aa41fb82fd063a208c4328a4483b7079c9d78079160e03bc3e695030eb65a6437b878b0a86076c5c293c7088e10941bb886f17322e5c1fb82fd063a208c4329631173d079e0f38a6903aa60bc53f41e783ce076cc178af0948f290418081f115662a84bb78aae948b58c45574a41a8fe2904c178a4383e2263a520c30103e22a9c9a88aea8b97172c3264a3d80fe2bba514ca65153203dc54849f195a6117457147058e6e1c1200bc1ef002d007600e8dc4939728a49e442c788220b1a0cac3af0329074e1d881d28f1304d43c44681885a1a022d8c5b11395107620e89f0934b104c4d246398f6618e251dc28d1dc900c634a803094330eb43b848dba73e0a342139929080a2862391c3df0e450a6e1c8829a85530fcc154468d8d1a236a15ac2b5051128e6500971e868f0e2c1a344cd82ba1332283c40b0a0d28de20987130f9128d620d841d175128ce31e8be2946318f45cf428f851e0a442624a2f862a07223c6c3f30f19143e75693bf0a1d28b663399051969287665a8c7d26a234ea174c221007600dc174447b851a11ea396c28d0e5a5d3a12ac3dd143a64a2113c255044d28aea2b9330945356f4a9a83610b45288e5118fca8d0b1a142d14a27a7f2508c15c40cd819a36ea3c2c7850b45289637280989447634c8fb825324b92886212890c93bf48644ef80db01923e423cbd0f51fee02dc849447b84721e5c23d83ec8e5b087c39682b8943f0f746d08a1d8dee5d0a3cbc30704761e5a50dc76317d1286619082b6942f1a6cc0e4a158be653423ffc66d274d0d0e3b088b2818343f491980c1200d0b1ea3b885e844f0b1c1a187ff044d1e162988784886b14c421a4a138a2e147467c44358efe10d2508c731050d0546a5d87d502a1283e30b861116d927f6507809f13f9283e5f180a3175128364588f8711763e0a3abd8250579181e1f687570eaa16820a8d84702a10b0630382c082f73e9c809817b2559282eae3859c94135f7421486490346072427e80750b1905f68a498b7030a05f47ca4a07834a4fba0bdc17b22a51bae3a286eb0e5128160518bda94072ad404f80a3150903360668dd284b33dbc12c8f6093ff3fcc7f0825920711a9e15e86a7056d1d5e302875707d927f60508ccc80ef0a3c03b42c18a621d5c160809885031b9414049fb896a12a480b49bf937e30f24f3c9fb13ce2f1a4fdc0a101462e6a4fcc5f52e1527de36491cc8e5f11b4354872e93eb14ac2ce805d298d27ce292874493e310645e149ed8a2e34124f5c2f1175127a630a8617168d279e04f8cae93cb0bdc1788c1893c71d8468549e1abb20aea48ec13b0c922474a5949dfa4ce43ec0619000922b0234c20891493bb0694bea49db807a064a4dac9b5010e007a4ecc05527ad275e208934e93ab027c0508cc693a35054af081b2938f04fc09a89c68e0f1c1caee89268de31bc44e7c07509891a0e4e88683139d274634189d093a7053c0a3801e8417082c9ab49d1873a0e4455b49cf95860e5c66e49cda94e33b43af8ce893930e2c61549c790be4eba4e2c30b0cea091a4e1c41103420fb4160828d0e5127062fa95ac8e330bfc1ba47098e321c2404c49b5936a007a4dfc2f705de32d24dec75f0a892126b6788491d0a4aea4d8c083136126ee28f85171ab926e6956918f02de404a4dbc2110c191c0e3818ec8936b0c44aac49b38a3e145c28e8d529363022418a49a9851a26a24d7c96b2a76047a4d6c5310eb126ae00a85332c1d26a6208978a934f020c4c5c13f1315217e041885e934b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267ec688a152a7124deb2a959932025ff40ad48578aae215a07fc0a7015203fa45dd1fd1ffa097c93b48b184761c62457c635295611fa42bc7fb0ab20cea3f0d8ed0fc222c445d88ae904f4f84a93480789364bda3c2c42f2fc607122e0c05b048d144e52f97e08897145c4cf4327a34215dc974423d8e4e08f20f3c7850b3d0736217844b2daa0e8cbf981cc83b7058c16681f1282e07c4541960d151a15bc193864b0bba4d640aa8787158e04b4c6e4163859a079c0b188570e9e20fa0b1c1e702c6077c16681db060207845fa93511729076e263874f03b5143e4c5819082c7077c0f382cd0a1e2f641d795990e9e0c64289816317e9144e2e9936a82c728cc57f8be317d6144c0b145b580120662287c2cd1499136e0f58afe83cf077c0fa82cd1799078665181e7059a201c0f088272b32557c0ef8b9d174214742e083c1174628c418084db170907b62da883e83c3201c0f382cd126e07840f68af11e2a56645d08b9d0a1e2e7a49bc1df1735201e0f382cd100e336a413c1df03d62bc2403cba903aa0b9458f40ff81fe066a0f3c1e7059b07d4166880719465ef465a42d3b0b20b4a403c2cd03e22ad2168c67530310b364038301104e0b440fa8cef08521014c1d8efd0f9a211421f9593124a20941668c29126e1df4671493785de47fc0f5822516410b3631d8efd26aa4f546bc85b5126e0274509864d1126338c1668c28926f244403b81372ad1201e40382d1150d201e41388070852101c49b8b070f9a387c9d797b1001a0624bcf4937900e209c16889ed142624dc203842912760eccc508aa5104a2a5a552cbf9184e4d4461049ed904e201c2038429126a0b44c3b93bd010a1e0c09b956900ae27b4203842912760eccc508c29152f0bbc9e396670e7a213a403c2d103ea33ba333c8070ccd2a1e0f58b2a904f0b440f88ac0902f015cb6d42cd8efa0b32169c073003d0b4654381f5152d0b36413881705de0e2416982cd05a12a5e0f597bd16920b942069599036e354469d8d470a3a4d441e08c7d060220fa549c0d920c52a1e0f581f5150e51e421481f114f61f34c034a918efa349a543d47910e307c4201864b14f62bacb0685cd150e21c4545c50906392a1eb068ae30c2a2a1c56b851d07812a1eb068ae30ebe4d5431a8aa72de6649c07796b08a1318d4ab585090371172e31e85130b95299e1c28a08945f16d42e08b66941b32543be8c74910318ec4404a098efa1c7a417c51716c91dae207876b2f99207ebee948e89ff1f4c95c431b85fa107cc3784fe853b0bf41fb883b053a207c18d4421884220bcc2d425984b2095c13890849063174cb9340ab8156451214ec7ab107220ec41888cd053927ee12f90d093e304ccc1f497789f2501c2348976914b22947e991eb04be470a43cc89f10f126f61e8957492930f4407648a5914a094c1358fe8914b48941289050913f227c4fd8a9a913f128c25784b12035220e81c98c9093a409a43cd1f9206d1dd601e84708a4f2e4c2938bb48e3b19a424246a38d461dd438e45699f8215a2435d853256d05be071944c803762ec00d913702de3e522a3c15d0a8d218e1ed83e107560daa416c5292a5615f23f7c1990662064a3e4c62f0f911f96c968d4e8fb71f6c44f474f8f9a248a385c47d160d190e2e9852b09ad14be36893e282030c14080852e8ad3268c62245478b7a2522293c203170113ee27c84fb08d6130c00f42c587220b1216bc3ed05ae0dd2174c4150c6e5a6c17441c18afa220c0e044d7923a071a245c81f10761e32233c70b0ee511661d2845886a31df41c4812d0afa20b41a843f987f221e4233445985fe357a211c7ef03810e3630c84d681ff03fc086801e858b0e6c612419d95d2116456b82c5033a14e453887d12c32108c553838d15b62bac24584032c4e2ad2211d6070c8a1eb4c01862914110b1656b941d033a1f44b0c86450c56113c58186610b520c64461850b0162588c077960300f218ac0d08a8715b62b8c4fe89f1033e190c25f84d30c32384c70a87e510c6149c43a860d0a8e13943af93a115d5067656b8433058a22940ce960714e2027456d8aa715a612fc1e3886b2e3506760ce941c858b0b143e18aea858b06745458a2e833b06742278539016258341ab8a8713fa2b6c55a8ac1033e108c2b48aeb0f56122c1fd8aa710aa5354212837702aa2b1c09682fd058a07022b4c7d1089e14e405884072c06591c9d080251bfe5ff43a786630e720c649f28a0c833b2b5c0ce85688f433e040628fee833b1e843d987d1283a29c44de8a91086622943d98a67033a2a9430f87ab0a522b6c25f85110c7e574437d8aa68f4310cc4528539089e2a1c56d89fd156a2b8c0cf8641097e122c29487a1154e1fbc42a81c1084a2b1a2b4c56915d62a2e3e1941c8ad30d5cb1180ef2c0601e45718aeb15b618649d080250dee1d6cb46856926fd28be54581d114f11baec6194bf0dd526f647b838c912318a43e78660908314a44de4459959a2ba456b948308b22a4ca42960d1081223e29585d10c4a191c448879d014e05140fe977f0d71210630f83f515820e4444788d7108222dc5178a97154d2a4ea41845915265212552caa526a22ac2549c61f15c62a4c3af885b2dce2b1c20c838512260bd41788a2f154d2a4e315861f15c61d7c75688d110ea4dfc07794c1269e) (ReplayFast.packedGroup 6 0x57fc02c81c48d6b1eac3b295b08c9b117418c462fa8fa2b920edc1db059a2a02316c38519c5184631d867c8bdb480c9ab41338c3604ca13ac20304e913ee31684fa8b9b186c42045cb8c362d3a1e1c761078516fe1f886b48a93042452f4545ac1a22ba28fc407151514262d4889e8897112c0ce44138e561c121bcc5cd15a10c3e203850883c3078464f41db861a076a175c2eb061d0c7e2099850834b06944d540518f5e01420eac3d70e4500460088379063e07545ca431f8022152418f955f162d00460ef80108597080c5c1401186f22f44165837901fe2ee45fa801117c5136e36f83952c210b2e2a4831f2abe0de407f84090f9a18bcc0184472c361f14b1586bd17520b2c5c1431f83be0c7a1ffc39531810c7e2a281df063e0de45f5431f86f20c640ef80ff063e147c2a484db06f20ffc3b185cb01de55acca4863500f216fc2f68bf50f7a2f622dfc5bf0c2219344a888950d6e2f5a2e5c5bf0fb62fd21ffc611176e0ffcb1788d510ce172c5d747db90f625421e5c6110c760f2a18fc1df063d13461d48198863f152426d8b0701de4ebc03c84d106f203fcc38992d175a0c7c5bf47a3b25a1f34525846c89b70de426d459b8b361f823b5c76b317a0a8c840476ba3ca267493545b58b6a066a35ecbb903aa2caa35bc45d2f9d184e1ca820305e6516a2f7d2e5294647c218fc763072a1b7c3ed831e88431d8c1bf84208a3305049b744d18c26146422e85bf0bde225432685ed0bd613422f7c86110e617ba2bdc57b0d6b1064c9545d98bb2066213ac2f3072a09d231ec3ab148d185e25390308b5b0f3cc1b454983be0de446e41338eca590ca168548820304cc08045ab8df61e8cb4b454586f22e5227ac121034a52821bcc4f506f21514aaf85aa8a8b13d442d854506f116aea6c88868af32474aa545458b5a260227ac5ab06f213d4b4980ff1342185c63885790a89185e27a83792d2616acaaf81f51a7635442f2d76f1a8116ae1bc84f52abe5a4c09882cd137607d431d86bd1aa115e628e8c8c89eb07ac4c0842901fe3bfc27a45458c7619f464d44f58c762cac5bb8615091720bc33e441fa34e4c5c2b992f287931d8c99443798792122c27a83791b2632446bd935119a10de630b83c9091613d433c8b0701de5b840e383570c764ebc03c82cd132a35ec6688d2931ae0de428e82fd083e1df41bf864d2ad21f7444943799922334469483791a8d13d627a848b059a0f246c98c911b06334430a82ed0c7a145c33e8a6b131113d61e481f5325a351a269c51d14dd122e1e48617026203fc21e8d931922360cbb78d7a887b04c421781a30f5a2c1c31b843d082a03f4ba2829307da579c35a4131b0ee122c098888d026d122e21787d9039203f449a85fd12910f2630b857903ea0f24a6c81c713de34ec63e8cb50cf24d446a843c983ea15e430b83570c7616ac1e482cd0916134a26cc63b1b0234bc28e81f92cfe5a72269c611136619344a88895193636046c5886100fe134c6b5448b8c2e15e40fa8357160e03bc1e482cd0b5618ec30889b30797122c32643c98a5216ac31d8611136619344498895101e21cc27a84d912a2354464d8d811b16101cb5d83f700fe12fc62e82f304060a9c1e483cb1319136607f8c711a0a340426c8d1289eb10bc58386372de24ebc20a80ef01fa5d142a282930eb6540c27a89268af3184430b80ff0c6a07d42bc856f29b25b74b7386b71a62293c63e8d41079e346c3b183f70a2e4d3c17e837f0c9a03bc411457983ea185c31a861101fe0d5c42c98d70a5215e4166891b0ed655ac07781ad1b1638a428b85e4923703fc2bc82cd0c222c1c077891b112a193428b992d1a81246e4398e288af324fc2bc8cef0ed735443b58d40891754cc714437985160bac1f8837909161e3448d883b0eb6203cbc2892683f31d8c0fc46b799de536468644578752115a30bca3103d6185c4c094d916e1185e35b80ff0c7616ac4c08b6113d2114430b49e98b5618ec07f8617012e15bc3c3887102da1f3486249899a8e53646c648718efa2ce235bc1eb16da2604a6c8a2f0d6d1dae28b89508d6f5364c96883f0c7603fc30bcb2b16ee20bc4a841f986fe616a0f6c5ab03f1058e2d5895081ff058c07f960d291503fe0b180ff0c221854a3f81ed03e22b820f6c30d150d058e07f86170c1e0c349ba81df02c60b3457f416381fe183c9ba86130c2e2d840f6962102c5192e1d7945c82c703fc307937503ea058a0f6c0ff0c1e4dd450741638ed627a207fc16301fe51fa0d4c6b70d1903fe0d493750be656641728163061a21c4166842f2dba03fcbbd81ed0c961f4c4c489b326312626325852481ff06a4b06830d10e20b349ba85f3085e4d7cb6e864b0bb203fa438c163131106a64c0816394860c340b181db14b206a4c01887094b3058ca454a439486058e201830d075e2a940b14a3183d62db20b1c4db2b32583454b87b303be0c3451881630ade18ecc6d8b9515062962518c7b30c9628c226dc1df09b52a96a2e82cc952f5ef40ef874f17e922fe45f992694630ebc5188446950f600c0ed41958bb2065252fc40d0762297c000958c950722544668bf52d2e2f6252fc3b1081a0bfcc1689ed2ec65e0c00f4a5b8ebe2cc2526c7d3255928f651e8add171928ce01c966c94635fd43e94a1380aa5fba4f6c1a714b5)) (q (ReplayFast.packedGroup 6 0x34b217dc0111a464d4463942eb82c61ecc07f856f05f610cc3e982f105d61e1c1c6928685d7004417884330f661f4c1fd87ab061a5b841ba81b702164f54b2d83d100f2524c40f88171db20ddc1d588b72c2620ec75d914d2f6e0bac602437580220bc421987b30fa60c34c5142fb8022058c3d9830d0ade077caaf842282c7058c66d80ff05f6004466c816381fe058cb1d8647078e0dd4291896f0bae0c343b8856f0f0e34bc6c58d6b1b261df428a83c886eb03fc0b18375078e110c20d83f12c7615bc3c38647193634bc6c0877d05160bf46c5863f097e25cc18687711b2614a43b186191e9a3d3c41a44438c5658ec20893d5269e0c343b8856f0f0e34bc6c983910efa16bc3b19337031e4ad21e3c0ff05f70c3417d437582c603fc29c830d1aa20bee315864703425a4c9d796f10f96591c42995032d2a5a620b1c01102c6366c00880ff2d2610cc1f8830d0ade0dd417d838d2f8622dc41e87d700222cbc6c842fb960e03bc9d79693082a1eb41f8830d034210b409c96e12f3e015c33c87112f9a23643ad96e52b1253941f6837105f60ddc1e3437580222c1c07796930c6e0bc41f8830d0ade28dc3ad96e50af6539469680110c6e28dc3ad96f1275e020c09b8b0701fa217c07783f1061a10b440b886706ea0b1417d83c7929622da0b1c0ff0022366c00881630fca2c1c20a86372e82077c21487cd2ad2062422141638c6e38140b140ff8972112c51a80ff07f60e4426c93d5317e20ac21c85e7107221a44fe8be3078e2f4226cca3513d60e4447e8bea89730774225c4b92abe112c26c8bea8897112c25c955f061a03fc3d98771016213644ea87611215145e269966889b312e422580b12c4653540c785af065d12e65e6844b01fe1ecc18684b909b202c450e82138bae18ac085852312de17f4a5882130a221af43594511acb6042c0808783027a064a26cc4b9145a32d407f87b3061a27343b8809f2cd112e69ea84b91a8d134e06b8f8c897303fc225861b0a5218ac208934f01de4d54320819f1a7616bc35a84bf1a81112e0ef80112abe0c3422580fe89170044050809f1995112e3d9856f0847614c3b884410f0e0e34210d28301ae417a1c6c01130090b2e07781ad8a5216bc0d640ff871a0b2c07f43cb802233621c6c0ff071a0f060ee8bf4871b0f0407f81f50f96591cb4993af2d3201e437b81dd17b22f8c5ca8beb097e14441c68d20878303fc18ec011059b07745f942cb83ba2ea20f5c0a103d50aae0088c1718ca32a417982aa83eb1f2c71d412da4e2063c91e40e581ca645a07fc011025a07d4203955f01fe366c5fa8cdb1b26027c3e895fd038234ba07fc6352ad603f4c3b80ff0f9e00944b288c1088d03fe008955f1b22110407f41f59aa2004409684151a9e25fcb0041f19a5607b604f81c083d714a428886191086193470941db80223622096c01103b618fc05881eb080e557c0968d9b17ea36046c989fd0fa2067c25f86190a52388cafe8833084634ba096c40701620c342b793af160e5bc407e87cd30e21e2cafe82192ffa056c4fe90db219e07b409682ca83db31d41018c3283d7354405893af2d2601e40ef87cb2d321bdc5e68d471a7627f429486190a22388c42141df8022353a0edc1db1a82362c203856f275e1f3433c99012ffa57f40ad89fd17c6349c09690ce83b7076c3c58d8a83b734fc0b1c0112c8e353a07fc0111a5a10845f9401183ea07ac008948b00220f2c0ed816303e2077c9aa80ff15821ecc4c7851f107e22040f641df863a077c166888b1581077e0ef80ff080e109c0d0828d11b65ba4b9c84b8863b0c7444087b3107e1854225867c8603016c5c442cd81fe2a8c55d8abd00fe16aa0efc1df1501076e0b183cb002207c44c7851f11021ecc41f81db03db18541808ada83b7077c0ed4163a8f200461e5816303da0b34b1080108603145c33e40118f660044180883f0c7618542458b2a859b058c00883cb03da264c20287b3060220fc16695930f0e21c443080dd01b23ffa0f6c16307961ecc0088301107e4f544aa935507821364166851d01de07b426986150f66004418086108a3b1f8cca443c180224d541e581df078214745ec43c183be00449aa8bd903be00449ea8beb00221ecc18083c1107d058e1e58b490022058c4b081df1799058e008935527aa1ecc180883f03be2f346a38d3b059a14740b144c989921ed218fc7cd0e9e0c7a420c3cf039113664b08010879707c40ef83cb13022ddc53d8aff0f9a21021e5c1df03e20f2c6a88aeb17ea0044439955f12c2147c6c982cd09b20d5a1e5c3cb0f1600445308a8c87972c1c0778acd00224f5417288730602351c6988cef132e0f2c1ab488d834204241d2958d00022912443c28d08562434194823b851a10ac48693a9047625e419a82b890f74fcc3a0451fa9b2147a26cc44109b1058e31d816290b321645d34873a6aa0042433c3ab13e2217c09e96ac863b0c7418080108c23184441f48618c2a184242cc0a3013e2f82420d83b002120be1dd844690471b341b8431fb072586c1ed831e86db0eac11793bb06da0a1c0a09564901f21c45b847dd940a2e823edd11f222e15c488745e181460bb42f090f28ecf52bcb0481b48ecb5b94a5f472393165af400f470587a228fa127c767049d0b2e1658b948d7b1df468d46b7a7ca) (q (ReplayFast.packedGroup 6 0x328467f8d0919ea0bc43fc41ebac8e03fe0088411036e03fc3b898530fa6264207fd3af010610440db870700a20d5c9aa81df098a0c74008899b160e03f49d7885f26aa10440db96e3138e18dc0d096e70c92071cbe198310136016402b85a30ee6063c34e86ab041e15a207cc01131450146028840d01fe192c0288b2301fe15bc07c81f903d6152422c41f981f20144591840d01fe15bc146888d03d70e340d6c787025b1f4c94380d720c503e6172805181fe04b422780f901fe04c40288bb903ba07e207cc051025a03e40d6821303ba344c6808bb918e20aa4b1d862c835b03e402881ad00a203e46348ce500fe03fc09688972d261f2cb718679175633a4b4c8ce70dee07aa07cc0ff025a0144315890308224f54b23934f01de33bc0ee80f88427014409680ff112e0baa0fcc05119dd074e5db8b87175e5dbc5d641ad99da3394673976f18d103e60e98bb68143191c40a405180a203fc227812c80a301442b780ff025a1e1c05080f9035a1d841c881f90bae4f540db965b079e0f4c1a781310f3a50fc4b3954f0426523c413873b0efa00e43f09059190a1bec6ab434f883a2f0c5ca829b85ea07b20fcc7610f660e442b787870ee207e44b0813104260bf43be841914ce3d34648829b1af5084e63a82a91a4907e65e18a6717d506b609680ff0ade06b4b4985d7036e34bc5fa83cf07a61df43ce8d8b104e1ea46b541ad835a34bc5fa8d9312c207e417a8c9a835b225cb238b9517860bd422540f983ba028607f805101f202845e68961026231f42f28d3a8143346c17e837f069e02846a040f9825a014435e856f0f0e03e46a880ff025a225c5e640f98ade35440de862b082a591c58393af03ea1f2cba080fd2ffa44d40ad81bf018a460a028c213025a58ec1e0805127aa03e40ee8bd9172a5dbc5f140f98bae1442028c3c101fe04b421580510ee207743b083912c7618ac5f58529035a16bc30d8ead0e3e03bc07c88d111a61deca60934f104221d43eb881300f210442a087a7172a0aa43098bd917061a34291843926550f0607f812d08560144b1d83c0847706842089353010608ea109c0ff025a10ac02884670886042c2eb810127aa596c63e8d412ede34ec109977d0f05110e3b083fb01fe58ec31584431a8e31f40d6962f01de234446994c1269e2084409807907a20f4c3098c3d07563b94bb1946688cf03fc096842b1aa2014631581a1082a5a4cb2381f50f962abc028950308ce5a62225cbeb03f307e4b3285be888710449a780ef035a351a21cc3ab255219640cad00f01b24a82096c4bf002203fc2b7812d080e557cb5d81953006614c3b88787071a0f1c21c98a10502080c8f74439802204b407f98032abe109c3b898530ade06542038787071a4a0c23296bb122225144be43ff8022366a1e3c01118b50db60088bf2853b003ca1d97e0832b1104096c01103be04b407f81952f860a7409882012e9a0db417a83c70ec207b61fd843903da244a1e3c01103ba2f0214ec12d032a1ecc2b787d30f0e0e345498525265907b62f4829c832b04b43b080ff03da080409881df025a1ecc1b682f5059604c4100836d002207745c08195179d0db600881dd172507b609687610022077c09681ed05020e446bf82a985ea1bec03f82a92d2d0b2e215822f07561f4c942828706da1d44372876e8503004464c41ed802203fc21581df025a0684208828d12c22434c5681ed07220a0430f8d7e8503244c17b8b8e83db613c11783ab05020ca20cac5b904ea0ffc40688c4825b004407f82cd12c210f46cd40ff81fe06545918ca3032a03fc096955f0a722c8c2208bb91a1607b4671412d832a2c8c07f83c72c7604b4165844302160f22221cd0b14ce338a096c2cb01fe06541e382f11646344c2b781952c7603fc3c38b23160e5a4c6858ce30b5e1df41c2812c8597065407f82ca878f065407f82cb032a03fc59182eb83ba2ee2165cb2319dd074e5d885af03a63ab20f8c5af03a750b42e6419f80222fc40ee83c6832b004407f819503c20b94b2a93752c1a335c2f98ccf033e2e949b48ca914ce5f6c659419f80220b9466b960d199e1d7c2d787ab26ea183cacc8cc52caa01e40cf864103ba32cc2208ca9038220b42be80c710fa5f3c46684c8832b03fc0ca81d308524e6c25f41d38ade03fc0ca81d30f0e0e340f887b30fa6077c178928683e3004407f84bf05ca366a0e9c01126d217cc9ba8d10832b004407f84d903e2557c6c880ff09b207c4aaf82cb0ade074c49b819483a700441d781090ade1e1c1c6939b07b2074cc4182eb178224f45c042eb8022027c0e08d2c859700442218d0683e307c422582eb059507c600884b908860b940f88bf089b31104166c011059a077a25fc0111a21112e008844a8973004425c955f1a0e0b946c744b9878e058c00881dd05ca2fc2225c44b081a12e40ee81b717cd12e60088d42889700440b18cea8887004467081ed17690f1e0088d4d05ca33aa175c01103ba2f04bad8a08859700445e581ed1a2d058e00898a681ff0b2c0b182eb01fe0f240858cd082c70b2c22180ff02c60bacb1d83c901de042c1e3444381fe0bac29c82cb0792042c6a342cb81fe0bac0b182cb0791108eaae81c907e30f3cba043c98c56191ca608971269d0f1e17883fb0ec215ec69442eb80220bac66c43758022) (ReplayFast.packedGroup 6 0x58cb4996e50e7a1a743b9874d0dce1efc3ad96f108e62c1c07e807705d24ebc0288357031e062c13f821f0cf2071c0f3421f8f06017c4cf41e780224ebc17484150c6e1eb40d086792e8a01c4aeb81e72db207e6be180c103f1079e185821f06321454c9041b781b2498a0b1c05106ae058c085c10b069a596c2e98b4d058a28ca0b1c011036e079c1bb816300ee01441ab877130a641849a1829b2dce5b7420b80cb01b2430c99583c125ca12b41ac8d3285374d0c830837705360c641d584ad171e09ac2f742cb88320c6214dd06126860a6c25984ad01964cac97283c121850b16c3b81932ac202144c540f981ae03e2160c07101290a460088c7b1a7a35320f3c011036e058c02883570582174c14896e703cd0a4600898530ee20c7483097c30522035c05f82cb016244ca160c011036e058c02883570332066c0a0810b03cf5f0c18e41b78fa6058e58381630312063cb4984d5275e03f420a805106ae0b04be687832dca06dcb738649038e01640f341b783be06dc11e80590fc10b065838163031e5a4c03b805106ae19e40e381df036f004411e832f03ba17145f34163802201dc174805106ae058c21e96e706165f0c162416380225a4c26a805106ae058c0cc81410f125f0c18c85250581058e028835700ee2c1c07e969309aa5bc417493af0c6e1eb40d0816305220c644d195d700e2007c02f81fa82c700440ef84d505d24ebc14281630f064f6c11e8235036d058e9d784150c6e1eb40d0974500e2575c11e89a30722058a14dc0111a66320c6798d671a3e5d3414d4419a4ee3ff425a926e878313acaf043598022320c6798d670536347a1a9c0112ea10d3e43c8509069e2a6c25392d4869f12ccc7b431d80221dc44354311802231ecb298cea86170044ba542eb8022149a162c289238e3fb491b826b078d0b0643c8509254e12b494642b580225fc463d42afa54a404c06d923e853b52444ef429180220b146758395187108f60088d6883f348cc87581f90a0648c2060c0c10192036c7bf421f802207e410f8291072207845da823d19f90a460088cb3179634e411ec09f0a3643c210fc0111a660e4467941f980225abc8e39233245e3fb42538520836f5f0c4d1407781fe01dcb2c844108225aec213828d122201441ab94d90342010c1f681b7053a0c2a0dbc66d0cea1cb203bc0ff00a20d5c03b85d50c8a18ac3e8865e826b04d462a8761184504d63af8763184d01de07f891126aa01dc0db81f908821ffc10f8135052255bcaa089f2826b01441ab823d01fa04d40c94291808603fc028835729b24d5422080770ffe06dc0fc93c9082206840078755052255bc21d83ed016255042928741055e41ba148c91108821ffc10f84112be60f6c16081fa847b1044188885f056d07e60db80ff122201441ab94d91d2e1c5c1ec81f8844f49bc06e9314836f004403b80ff1222557c0db878b08821dc4c2996c50ffe087cab788a518b507ee0088fc118b506de028835701fe2444a6c8e9707b206dc0fcc1f90e4506de03b80ff2abe3a5c3c983df07664d5402883570b0a163c2c9858b29b2003400781910162149483780612bf65efc33d84c48363035c0628f8c80ef03fc488805106ae536403b81b701fa07ec00880ff047a557c3b880770362614c488935500a20d5ca6c8411027e27042d1846f0372017c24180590a4a0bac19794cf0e520c6419a82910eae14220d8c05106ae06dc07e891129b21c5c0fd4077802203fcaaf823d30a61dc4488935500a20d5ca6c8411088206c4058852500ee262c00f872301fa14cc1ec906f269e3a5c2f982410b4e552417541b1802203fc11e955f0ee2614c028835708824d54a6c8411001e04fc11380b10a4a41bc0d8818f269e17d42f985f90b4e017c24182eb299e1ca415a8335052210ec3ab874685d70f1c4598ea330461d0215ad4cf0616270a0d8c9112abe4d5423794d9082257cc22383db07be0b0483781a1032206c418c82eb05690b0639b8756856b1d0427282c0844f00440288357027e03fc11e955f0ee2614c488935508de536421984110532068474b83b32c360f6c1ef81910162149483781b106320bac15a8737057257a411380c701b203747be4227a42e4474c8180c1044e469215ac2b50e810bae39886f30583575c11d423d8f1603fa11dc84901ba09ca0fdc01f03f302c403b41eba1d6031c91941b792aa10449a781b3134e270207fc41100a20d5c0d080ff0baa19140fd81b726aa04fc0f5828d12c207e402c97f70b46167c302835903ce19a43649413046f1f8418c41f983d603fc02883570c8a18ac2ea865f03f604fc1f78735047a08ec170805f03cd07ae07f84110c564d3c077805106ae19142ea865f26aa06dc0fd83ef03d61dc439e88f305d608dc02c97f70fc20ddc1db824b1a6a0c7417882c11ac2592c0fc42c1a4ee0b04937431d9976327465285cb19810b069248ffd06a64952147d26f01ae412211bc1eb082203fc0db805106ae191431585d50cbe07ec9aa83ef0e7a23cc17580430e761dc409f800f26a606840e3843103320edc30382ad051e1abc141860d046e0b02175c7710baa58ec058936306ee0eac1078a3501620cbc175879b03ba2dec3bb831885d702c428b81dd16f621643ee861b1225084e3b1876103ba2fa2107c771139a279c26990f683f3)))) (q (q (ReplayFast.packedGroup 6 0x5961ab8051028605244ae819d0a7209bc2a385dd0f764d6430f8771051d02060d981b929c60592009c4292e4a020449d87352e4a247ca71805b00161e1c29c83cb03b6004c05180d71f1d13f629c838d0be62d7c00487870d661cd45094137826e13f429c85dd0c2217cc5af800906f20cba308c4292f8e002c0e44607810610a4040c0812ad503a621484070342181cbe381c901d2002c1f685f92ad5181e21484070be61804503956a8a8b4d543e342fb880a5e02052c3590ad202940f042af8d3a147214ec1df0a8a181c30c8615070a0774157829d05ca15ec02895990b7e0d5c17d89ef0bcd15160ef869d06ee1abc308819d072214a417f94750f8e57bc2a246af83be1abc1c884be8d5f077c1bb81e902c61aae028810906ae05040c84307885608bc09c986110c60c1cb50870d06511a761ce81de8d1b1a7c35287468d1711640f484388d13630ca5f467d894e1254906464d8ec214a2325c927082a1bbc9d7464188561e04458463f8a720c2a008c01116d118ee00897b8833b00440ce462d8022604a30fc01130a5186600897c28c2b0044bb3461380225c8a308c0111595183e008974c8c0f0044bb2460580222a222fec011174917be0088b728bd300446b845e7802232a22f2c011166917360088d228b97004468f45bf802234aa2d7c01115bd16ae0088cce8b3f00446c7459b802236422c5c0111b2916160088afc8afb00445ea457b80222f022b4c011176915960088d388aa700446994549802231ba2a0c01119f914a60088abe8a4f004468345218022343a28fc011158914760088ae88a2f004453b451180222b9a287c01118e514360088c968a1300445c945038022323a26cc011191513560088c7a89a7004454e44c98022309225cc0111809119e0088b8088b3004461c444b80222c52221c01116a110f60088b5c88770044593443980222c32218c011189510760088d86883300445b14417802233121f8c01119950f460088bde86b30044681431d80222fc2159c0111afd0ac60088cbe84570724531420d841a09944c1420d9ba6098c75741e5814e1a020a9c22f08560794c94828d309e0ac4194890d02a60acc395828282a728ec11580a7309e10ac6fd81e505620b141948307138664a4146890d080a0d641d59389002a0aec1068119001a0c74378822f2bee4fe418c87e1168a054c3a687530efe51cc2ef4153860e26f41e881530ee226b21e8c307137a51a42a9815286b3613c0f2831d045e0a1a1a6caff03d22f3218ec7310e66459a115c1e505760834c2782b106520c1c51d822f045609f418e9496845708bc14381e5057608342159929051a613c1588329121a10146fd82c5060e270c51d83ab284208ac340852484571cd4056805927f21c0c115431d88be4e32158c70f30bd079651d806d03ca0684208831d1282221a0f2c011309e0d34158840b080a0f4451d822f28da21dc01c8035050661843988733033a57dc0f283590456211c48480f119ce1434672435987e22cea0f2c1e506b10fc6484851b0a2a2d5a1accb6516c20d645aa41e5802207940ce43598a1a24221a6ca3b00da0a3418e82b9006e024a18ec6f70e1e0f74443430b8c564dd407242e78c8e5314b51856485c74dd407f42cbabc23daa162c7af0f62026203ec07d160201fc584407d80f601f45ff42af80222cd40f48d1685470044c4742a18e2a610214ec21303f208da14dc011310d08de0088b7503d2353a0d8c1b1122d087e0088b1c84273bf40fc820f82c607441b641f980ee01441d8810906ae59544aa81ed8106143a0f3c87f05420a8c83f41d38c565bca0c4c0592a01058e0088b74805f1c440178a1512da59e207cc05106ae071c1f896dc81cb01dc028835701f21754322862b01ca071cb6e83cf12de5d02085c9cd03ba041a072c05106ae03e408585d50c8a18ac32f80e507de01dc4b7873d0e6a5d0446180b1079e0f4c16f93db046d041e0838bb10ebe2eda083c76114350396028835701f2175449480e501f218ac028835707de1754322873d0cbd039609180f900a20d5c2ea86450c56197c1f7810b0ee2230c39a80e5020e0624a60934f0b5a083c19781630d12084c2e281dd1761058e16580c50a2d041e0b1859b0631039607c862b00a20d5c1f785d50c8a197c39a810b02461dc403b819906ee0394b0083cf07a60b8c0838519041e0cbc18c81dd146a17140e998bf17162efc5f4821303d9041e3b389cb03cd039607c805106ae17540c98107033218ac1f786450cbe1cd4021807703425ff40d79411012a1834037853103f20edc0728a4927c62a820fcc12300a20d5c07c810b0ee21754315804300ee06841d5868b05ce1d9c0f3cbfb0596599c09a416382c628aca2b92af0f324d020b1c75b1142515c999879f2561048e028835701f219142ea88fe81f301441ab812302c6042c008877130a603e483041638fa6048e0b1807700a20d5c31b8415160e4ebc34e969303ce540cb4c96e52bba1b9c0918e3b0e721cac33c97fd038e4fcc0fc818f0312168a0fcc011053a5b04be182ae83cf058c0f38737124d079eb4981630d3a5bc4239805106ae1efc3b985310e9a1cf40f381f90f1228542d041f9802201441ab969302c61a743b9874d03ce1cf43ad96f108e62c1c03b82e9275e19e4bfe93f30b4605040c481f883cf) (ReplayFast.packedGroup 6 0x25c17e835312be581410d988a803b0b94174801d162e10243e6958703a21422174c2e5003a0bf404b87cd081261fc02682f320fa561c175404d85ca12e4218804d003a10e420487cd2b0e0ba200ec7cd08ca007422343d18a8201342a4435387a21352172c2e506a61f34b5a8429041d122e146976b0f0910f61ff843d325a039411b443db25a0d4a1fbc779071a04ec324977b0b450f460f48b16879b122c2fe80a307a1048e1ff8123079a61c45a243cdb0e217320f0c1e105da143c1bf854883c3179c1bf81e08247048c1ff42a38aca07a421e412385460f341868123046d0f36204939c854761c4151835385ca08da151c12305450c3e2f781d1063901fe03f9418856b0d4c15a42fd82da1c7c26c428b8c92214203fc6ab07fe075c187815d079a1024b13992d03c6561c28485850ad215ec2be85fd05160bb403f83f72d32540c58382fd06fa1bdc3ad80ef2d210c3e0f1830e879b1e2cc1d8664861f0c3c1e685848d571f341ff454d80ea153234ec3a50d5519e633c86af0d3a1acc8144553a7c24f8a26dcb6d01ea2caa264c76316d511660b38fa2888704742a6961c878b19b4cb3439585a25392188c4bf072a0f1a153c2a7072e0e5426942a789920e7c294427591c20ccc12b889a84071d8426d87b883cf079cbf5404d81ca0a8c072829d062207a421c820305ea0fdc03f844304ea0a9c40583c50099110e4088809062207a413ac0e5087209d42214311898e0a64072809700fe116418896051566154a188c0e500fe0a6418882b5098e025c83e47298aca07742be4723acaa039238fc07f00f610f2052c29901491c3e383894e8e1b1afca9847078cee00f49ae47038dc62892377c6530b191ad69459295092a401a1b3c5d10d220d9cb2b45558a62192418a801f0aaa169a293c0f30a4d04de17681368a3f17940f1851e8b9b0b9407244178aca105cbae85cc84a742340d5914684a3094c7c490e304a2435a129c6b51ef6094c7bc46b584d627ea12fc25f241e09448ee425f84d6097c8dd46b38d5e126482246af8cf21a74257849720551a7625984b1100d19e644198c9096a127c97546718bea56821cec39d139118ee2058aa88c430cf417f83bc8c3b0e4c8a98173202505be2ac816e8c3352d4239461589365dca308c381295a2ae2303c6712535180652b8c588bf3186c4a145f7874a5c9a2f0d67708de4d9c49c456b8bee55c22aec9c107dd150e08888308a7714ac299811e8a7300e4ab944fd89fa64fc7fa44fd914612ac24f924086970d2c27e9251096a494a27ec49f094249a223ac6bd1a95112e390882e87cf631c4f0437596ca11e45aa43438c8a1f4419cc6270f810c6e28481d108950bae17581d10896080c21d430f8026058a180c43905d3074423342d58afa074421e42ab8b8644e445640a582da01ec5b0409f813e0292137c5230e8d070e2668a28814b0f540a481a10346199204fc09f07660ea41f381a3084e029416f974f00ae15b4a8486cd1bce00e46d48318814b068c04f83b30386109c1ea84450752555cafb8319075e1cc405283c683870f540a4c7d12c4d0296710959b1b51027e21383d5087d0076203992d0f9a00740a4955f130d007600e84750775007620386370f9a4f1437b992d05d2004c1d493af160e19e403c97fd01de09041e3801d014a0aac05f809e8293101c31b87c52c46580401a990130ca2304028865f0c8a0d5a04fc2ef1f863df404f82ea802714e40e184070852004c32481c9136206e42fc81b329b20c3c0ce86212f4630b42a196e706ea0ffc2cd867f097e4d6c0a483c700c6236c41297950795070e0098539061e150c159828103b65dbc1ff4179819642c20a4c1a108fa01cc191413785de12e2074cf7101a640ea009c53906ae0144009851c81030cb43b34013810210a4074835700a20524b9297330386004c29c828107960bb40ed80a31efa06042f04081802603a40a4835700a210a429c9569039217cc5af949300ae24ec1bb851d07960dd414082ed0256390c722808126b612fc1c6831a810318ec1e380631f51004e2148407087e0d5c0289355033a052429c8013071a1e1c13783750256035c7de4013880e10a40a4808101d2004c0048606802705241ab805101d214e4c36838d0f0e004c35940e9829210a42038137273e0a340408089010603a43ec885f07460c020b2c787202104de0a48429080e24ec09b8081837202042f997a2826f05241ab8051068600d40b2960d02061f64b92813682cb0d5c028893b02920eec1a1803530da14e40b2833914aa0ba408f85dd071a1e1cab4801501d20b54141817909fa035c8258fbd0ae640ca27ec26f0a390d0e0a4835700a255ac30e86350f6d0596c3681490a7200d419c838d0f0e059219cc14906ae0144214840728ee14ec3ec84fd02ad059630f8771084105261ab8051085214e420381492ad218740e485f316be00d40368a6102ca11ec19c83a32d0217740748103295e0b5430f8771116615ac147416586ae014453081492ad210a40e485f316be01b430e8539015e015c46f879302ca24ea137cfff02ce460a0b2c035079612fc1ff83c702ca1d84177980d304222ea0b2c51d078e05942de855d2379059625f83ff06860f1a0a4c35700a210a420381a102920594be385f30c022d7cab5803508be01bc1f69581087d)) (q (ReplayFast.packedGroup 6 0x3d9a018d0171f96639c9048697006100ce34a848f092a3f2c7f0803300635c84afc402983520b14186842f03460dfc34a8203013619f425380291f9608243fa87fd0166212c023803125de258c8ad409b8d2a0b14186842f03463f7c7e4803304121fd43fe80b3109600c47cd8323052e0a5481784b72996164c8bc4041877a092c1dc81a3064a243c19597d70eda026c1f687490aaa0a5c02084e505b20b6c1bfd241202a036c95d42db8406037406b902685b30b6424784951f963f8481e903b208207dc34c86c32bf21ba433342d985b2405c06b992085b3126c06e84ba83530b640d4902109364b3a16cd2f10c2e4b0a0d4c48f092a40fa069c42f051604c429180eb0c4e3bec0d683b903460ef406982db05b20c8414140d3885e04c4291825d037603ac3138efb035a068c1de824b0c8e131c3a08043039205142c3858d004213bc272837f120e034c849908d0352422a1bfc0dd01a2133a12ec95b026106b6323977b28e104c60d68a990262004ca6c948c826306b454c842f01d65b7409841ad803a1ecc075828b015210bc12e81ad07720fdc096984b077106b621783eb0f8e0fdc22e81ac84bb0074075842f04b90a9e175873d20a509763d982a707ee5364492825d107d0a9e009948c82630ee40e687c681d710bc15380eb2dba04c400e87b3107e1e1c1c6825d83b611e492b80d7206504c6291862701d610bcb6e8efb04ba04c4175837b901e07a423a40eb81d60a2c05380a906f6189c2918efb0d0611fc1bf81ef03c60e2c596437f86fe2884561437f870a2b321bdc2af00265fd428f837f071614a2153c0eb051602a42178a992dba0dec1c485f12fea0a9a1bdd3f31265079e95180db202103ae0f3828b015203ac21f84492bee4fcc1bd8744887f00743d99421014e10bc21f939f00721a9c1cd40eb83ce191c31380eb0cc110fe053842f003a50843d980392f961a9c009839a81d7079c14580a906f64fcc22480eb003a50843d987d300264e7cbe540eb83ce0a2c054837b27e6112439b87310086029c21781a30c8e189ca3881c92a3e13541e982df0e4a136421f94c109e203ac3c144d98c4e191c21787df122a0aec35380a109c620a226ac28b03ce0dec05493f30892189ca38951f0e6e1cc4217934f087e1f7c9d4982704f25b7a21fc449073b5f2ca10437b815210bc1bd95f70d6e154c3a0864907a61c440e4843f090e25bc3e941e7851602a42178523003a1ecc1ce873d0e761f4cbfa939f28ba0f4c2a989a309d6528c0f38280873b48fc06b901286f716dc30a837b25290a2e21794c505150e6e1c684fe85170a2c1cd885b153200743d9838d0f0e1f4c987847903b50e6e1458a992c0e64b441f838d0f0e076c23c9115018a495a1c4c39d073e0e6c1c48ac2873b0e748df44498d6a5b2c801849b2511103e2078448899f42948578493213d12ee7f88ff3091e3fba224c7cb089101a6034823c897319e411e445f8a8e147211dc23b04790cc63f0823c80df1ecc037801c85cb0db4169c1d70a3901be172806f26b251d2037c2ff05ca103c3d6806f13da0b4cb42870b26b21f1a169c1a30f5a01bc9be840f2e1e0b941d087c70c6e2c1cc708aae80df10b40d182ff05ca1eb403783a10f8e2c1c198864a80df0b9403796f1291901be3d6840f2e1e10b417282d326be07142f9845f00de06e4a4642d398be0b4a232c7b30039117616189ef168a0ebc1c3443d88ba08f221dc5810bd615fa218c0751309105e5af80e486230ddc188820f03da24bc6af4387afea087a1bdc4b309364a6218fc5cf047b0c7c11e8d348633152c4fc423d847a0c642f8837b16aa0e1c1fec1e303390feec6183d086f70c7c1bd43f18e2a09ba18fc31f03d22d5218fc433047a0c2c18f43d187e24d0c1e8934a87e30fc43c7879b26750fc69a2879126690f463ca9338870f0c6411e80130f8610a45aa8d6b10aa1f442f88c85287e5ad46ab8d6307fa33da1bdcd3500260c6218fc1ef15a50aae24286750ce60aaa17ed24521c21dac630926a85d33d6c0b39078856305b45ac807b190d0aae9f2800d001e24020b5c16b0339090e2e18169055509061c38cdc8023004428b852901ee16ba008c0110a4e10ea07fcb2301fd084e238994d08dd080e7f884a7249d07b610983c703da090c25f41ed880a564c174824129b207b41098243108a0ac43e6820285630dec15882c305de08944128787071a47fa158c429008621140d18405087e0ac4146878507da02a417e801929de27141c68007128a0baa17ec8450f0e1cd43be82eb85d6035c06c926485d73ffc06e904085630fc415885b90efa019c36f851508f21e9441b84ba8407172c2df85e507f6188c2dc820285d307b4107424383da5ef410741ed922201dc02881092caa0ebc0f6835684830904c1d820e8483248c03b421b88062972091c5d5032501fe0f7851c809b50640ce401d80fe14741ff8123087a007418f83ff024610f4172801d00ee013430989a511d21f54c24803728da144c2178b44809b048c1ff843d05ca007403b868b02460ffc21e82e50c5a007403b871304360aec4d2804d2b36090c1db9239245e133c20b421b8c5a1f54c24821b11d209041db86da843718b4389959b006e0ab4ad787c902420edc8a2922f247614fc2cd404d876e422200ec2e5009a007407282b507a2) (q (ReplayFast.packedGroup 6 0x149485940a1804227bc42d8051046d00864f780d101ae10bc31f963b014208141468a7101a600843c3837b1eea00e413d4021840a29c4b23842f0c8e0724050963b0c7e27bc06880d70346175c0c682070f0e00dc14c812508ea0a9c8088fd504c2008214cc787107e035c19b984505320a9c0f4887120c50a9e3b8878708ea273421042998dba1e1c06e80d70e7a0a9c803843708e90816b1d8029040909ee819904b0832408a102c63f012e191c21781c913de1da4b1d80d101ae081c47f883f040a08567b6857127ca3da2103c18d29aa3d943c3885b086e1af47ba42058c7e025c2b7963b01a2035c3c38f7480430c34010842f0586068c14c828d0fbe5ba4205821505f2122cb9c881b066a0ca43fb93a9040a1b5c7ea412585ee07a458780510616216c30989ef171d012e025812483ef07dc7f9847f249d07de22b84931fe10496092849308fe493c39e9258824b3fc422b81f68097012ca7c8207092608f4921873d2499012e267824b04f604947ec804b040f3fbc1a781f79fe61cf4800404b83ee3fcc10394fb1ff21f9c7be804b1ff61cc4800404b8a0a1afc02582cf289d081e0fb86cb067e41ba0fbd5d30fce1ccc39c8f631efa3fec7fc8207113a012a092c27b09261574092873d23ed0496125855d047a124c092873d2485049626780270d9607dc34f87310e7a1cdc930925f0d7e1ba43498565007211c426387e721e2012c40088ab0fee049437e82090e921ecc3ae830d0ede498a2b2d08f016e0cfc878455d847a124c92692672ba61f9c84c80b721f5133e19991cf1f86103c24984cf23a105160369467028a02ba2a4c6390039151e32293fe89cf02c4057805532850cce2a391d106663f2c1fb8fc2866715742a391d10666472c2408fc2866715242b291c909ce13741998e612bae15ec38e94428af739842b291c90a92137427383332bae4f2c2a382832cce13ac8a0907d036a06ac21c45658a8e474424f8fc28a933f0c2a391d10902127c8e591c92e3a474c2a391d10f1e15222a3c5471f850d6605983588a8f151c267c4cf1f95157632c91d68a8f151c23291ca8aab000c239454982b247522a3c7e721a6133c7e580c31f85133e39e91d6886710cc267830b0a8307bc0ce453fa0a24c7423293028a4f182429392970aee4aaa293c5730c0d147e13d84b88a370f9c99044d380ce0194269446788ce075c269451783c6506a28ac62b00a259441ab4513869e411a287d3cd047507c60f8962e8a1356f4b0b823a89ff197c39a865c89fb1d6c9ae813489df2704b2844b5896a2bb2254c1d1095113660f482d489ab0b54267c1dd15e912ee5a081dd15f112ce25983e7096f074425ac1dd160912ce1f38b7d03d22bb2258c2e117f5096e312825a895f0774256c1d1169112ae5e381e915ed12a60f48bc8894f491c929841924d1129692284792481128e65882ef186d12860f68280847b12ac11e449f895a08f224ec4a90479019e033823c8937146c11e44998b8a08f224bc4a704791256252823c892712c411e44918b7608f2247c5b904791206250823c88ff127c11e4479893a08f2232c49b0479117624c823c88af125c11e4449892a08f221fc49304791066248823c882f123c11e440f896a08f21fbc4b304790fae257823c87cf1b7c11e40a582da0292069d3e101a50e76009836c873717542ae42e7822a0b9a1ccc28d155d014e362805287275be420b43678c8a0d9a1c7d5e107cd0e1e0ae839283cb07943ce404b80961c320b7c18b02dd0e0e207806e85af10ac16b422d8856115a029c053090208b21c0c399071e0e0c60d437f8702184454a4353b21a04c21a5c23d09fa503c1a5434f894608f2195d35503390c96a63852b14150c3e2e3823c85b70b6c88c80bf20710b6e06c945085b3211442d96b7107d0b565e281d116790b1602a96a4856711943e942a98d8215cc2b89182854706742eb940e853b45f4360857524ad0196032823c852f0a5c56d829b8a2a08f214bc19d26aa2a9c009844f0a4602c45018ab505da43c214ac0bf1ec50a466b281eb85020acc14881eb0d3a007437d83af2caa01e4b0693512d2e234cbfa88650b565ddc11e429183d60a44037830d03be07740cf87290a120a74154429180de014441f9655038e27bc40f41eb83d60d4c03781eb05360a8c148976f03d210620f5c06f075e0a04bde82d5070e4d4418740c1818207aa052c0a519190a2e11d95f70e8909ce1398bff05ea30d2139c2f305ee31da12ec23d07260efc22442038346298a0f3c19b115206720b5c19302d50736b7293e283771b64366823a835b112411e41a98322067434185c282630d3c11e40f38c5201ba078c00127f2576426e93fe81d709cc11e40d3a796549c16e40b388f208f204dc0f101e631b2023c75f13c50106aa4887a80671e1c0f3847505ea2832018c01d0f660a741cd4029847a10bc0d1828b015203ac09886270a463bec0d683bd07720cdc12e802927ca1e1c2ef960d060600c40ff8977293e00e411d934d0e0500c639386e32ded00a607581310c4e148c77d842f035a0ef4069825d0ba2131c14586470772103c0e681bb0052068c19b839c80530ef437186e5058a09f413d83b9061a10bc0d183370496029c05482c3008206a401480330062126c25d8fc71fba1a5cafc88010fee0824ae680210122) (ReplayFast.packedGroup 6 0x40248059003011b02e4a6f40538e2a280429182070c4e087c092840b04820ef4c4a806d011a023c02995952bee12e4531823b0ca2068c01484e309e204b4353861913ba152c1ec944d2fa5014e10f8523024a09041de9895011e081c03687313036085c37386cb0d92298c01480af00aa0a448038fdb200a40348088fad05360b241a4857700a50a460338065151d0906291812507e2651c36386e7077a085a10fc125071108561bf821518560df460e4215a95a0902103c0d7018a03747c2415b8e620b82092c0a902120c2c0358021024a035c06280d12842029c7ac989102b605247b387e7093a3dba0adc0d1018a035c7ac852302b6436423882bb0cd21a7c5bc974704b212da018c2c90061078611e840f2141066e82a849d2049056e29193f882933d9c7b484191ed904960548109061600840928877024a0084c48812500d616d4092802100d602a4a3380b102120c2ca4f828d00aa0edc38a85ec806300c421e8cad05ee303a092c0c501520424185806b024a036c0a485230faa056c0cd823d08fe103c88293f32215066e884849f0892448c9f9911082b7574c467866927c6056c89184812221056e23f840f2225052688b823d08fe103c883910f29f24462092c06b1f0e02a4084830b004203740928f850a460a9c04b87d50a5e0a347c197e108320f3c5138f80821302a403580d7018a034406e810903c205240ad8f5903363e1423083af040e1cf410f4207840e148c3ea415b81520524035977d004202b403980b1084e519cc48943b01a2035c2a980a72842064c7b4852302b610641098f668293078406880d7015201ac01081490522519ca6a87d1075e02c4a1d98910242600cb0c8787107e08547ba42918292078408480dd01a2031406b80a900d63d647c28461040e535439e83af043f148c39c8313012d081e7c48479093a3e0c7c087d12a9253ec39f414983c202a400780030292081c6b28120840f078406e80d1018a035c054806b0c4a36947ac8f8508c2369c3ea84df09da151c24782d88293078408480d101ae02a4035802100ae015402c8199075e62c40a480a71ec23d747b48573040e572c7af824d327a3162103cf6908f23dba0a4c003293e10140a480b083c302a40c7c7d10a2904de8359071093a41ca084d6bf01530a4400e87b303c202a40f6802101ae081c0c7955f021204da103c0a903da00842138207043e4f1c18d82f30601087e01080a90522081c213939b01ba034406b801d0f6607b4035836d03a2087caaf861f0ee20a3c7b9903f0e7a0f04828849d20410a4619b80a8843f2c5c1798438840f109c1d995f3041d0786054806b03c20ea40cd41e18042083c00e87b30152128417980d703da557c203958503d604dcb5d83c68153008416180a8831f0c6c176821e80d701ac10383ff0842557c06e80d703da00743d9818f026e56641484137826e07b430f877103c2403a09bc1ed076604dc1e5418f880e557c213945d2736063c30f8771207e561429244218042083a1ffc06b040e0cde0f6802107521104ac9844706360f4c17682f3043e0c041178a1111110a2e25f876107fd081e2ea820700a301441ab420781ba034406280d700d617542eb80210fa20cdc103828b0a4610847ac98910d7611bc218cf69087e3d9a210c3c10faa21dc9f28f81087e3e0a145d4211f0a1d1ca7d828a866f1f4419b94211f0a02c403696591ca90cdea6a83af031a1f44b5f85d50ca6148c39c990d05b2249418980971eba3da42bb8f74862760e420283db0ead081e7c48f6f062640e2035c06b0bae1754010830b040a037406880c501ae0cdc7ac8f850782148c7c0843d040d0cde42d830b01421aec05990271ed20c4e2918876860f408c20b903285f34b44979844920810b568188417207d0b3e01c84eb28d901ae035802105872d140fcc1f903830394acc81ea80d702a409280d10042175c2ea830b10b6081403584ad15e60fe45d5406b80420c2c2eb82050baa216c1a68021024a0a9c06281d103822c1459682f3074a2c5c0358506854f2dec0e88299960a0bbc58c428180ce0f1a13dd551047508b609a82f71399081e26c843305a9081625484ba814312ac0ee80a0838b0a4c14680908143074459f403189460bc417b8c12804300c4323863f0042068c0e2822d040a0ec410396dd0276071c1ef81932fba61640508120840f08b410280312d7e081a116c1c5006258ec323863f00421754bbd8429025908160e280312c76191c31f802112de08143e88bfb076e04b420596dd0276071c1ed92032fba605a102c0310c8e25bc47f963b0c7e008423185f509ae20fc0968a71012e08120e2c03129aa0714103d63b0c7e00840964205891e029a0e2c5d5276904b63c380d7018a03441bd8f7505d63e3c03685232fba024a053c0d701a23db2050c6250a56595c218860c8063008401883cb05e207b40ef403180420a0417683ca8043034406e89ef00420284053818d027200743d9883f00a209ec0f68030814f008406e80d1014e27bc00e87b3107e0144014838d0f0e081404b81ed0259029e01080d101ae029c1838021015304940ef40a7885e071405380a913de07b49cd9803075208b4ac983c5293a064418988ed0c3e3dca050c02113de037406880a103da004c13d84d1040d09ee09c820780520e343c38097040b))))) (q (q (q (ReplayFast.packedGroup 6 0x4c07f9355033a07bc61e43fb8822004c3f9803087eb004c1de43f383c607bc59e43d98c4e55121bec37d248508ae11592d287974a2c94a8449200d0f0e92a84491ff90ede7be90ed089243ba1d9c3b308fe08f496343b3a06a106481243a188924bfa1c8c06503390e3e1c792c9202e11fc95d438f871e08f422492e8871f409c20c903686db0db496643858096081e103925087071664b1c42fd80960bf4848437d9fe6112492743798cae25621b6d2ed089240ea1b2d1a302ce40ea19cc31f0ec2290219bc337082e119480e4337a582125c81643278eea157c190c669035600349f1431b8c420efa180cf0d07ee3c82178c2f120264a9423283f7253a53e495942f79f4211747cd42f585ee0bd424b849520150bde9459007093e4a7a17ad00307ee4a3a178d0132526125c95242efa08e119497c42ed8892466a174c2e9082e119481242e9a06a125c963427784ee4bc481f8449259d0b5624a849f207d0b3e98d8497209d0b2e24a849f20750b2658b86fb16790b0e2648b28856f0adc16184790902411a161d02d081e4be215bd04f265e11fc98042b5a0b64c2422492e2855f0a9c823901d093a413a153c2a725ae103c96e42a7893e08f499742a5854a40b4823841920390a9615292d708fe4b02152c23d08924be2150c49709264b5a13bc277258611948104277892e0b520d5c66b08d213120bbc2e902e6057c7ae409b813605cc0af8fb88137116489f401180ca29fc24d8011318e11b43568fcb20760b2c152838f0067026c58b401182ba00440bb8659006629fa0bbc17308da5784c6386ad02ee3f348238f6d054a06ac1c78b168067631ca07838f006503ce07985d502820e940cc40f381e6058c0e8827684eb17cc2fa827485230bfc3e986e708060e84c7140f38c6a18ac318935901e60a4434e83790bc61f4c0ce82a106ca46bc0b3904c854318c431580f326b21a742f187d30be617d42d0859d029e4fcc1fd93e2852318ac9ac869d055e03cc315863126b21a7414842998892404a148c3790bc6293213bd6e706d909d6536859c84e710fc80242418ee2004408e916a845b493492c8449200108ae821844925e9087e13a86ff0df107c6146842b26fa1d2a00cc427051a10149e780192ffe027cc489391056e0c8413b41e583ca085c566821f15d60fd41158a8d014610b428e8647033a07a40e496e72f4629ec0a18ae5116a1e0c560956101de0f0c0f886f715c6148c27d41e5814614741158a8d042e2b340ce82f5002e0bc45538ab50542079210fc217159a08ac54680a3085a14743709482814706741158a8d00522b1c55a80a304562a3410b8acd033a1474291821f15d608b453d93550792553c56d8aa705360e143c6883b119a5f4457185d10ab21aec317878705f108b610b81e91599087e28e819d0a46028c10b9647070607d410f8aa715b65f741dc8a7b00f60a6ca4f909a814708b4051851d04562a3432383390339028e10b8acd033a028c55393552905028e28e87cb15d6085c56682f507e614741158a8d0c8e0674313879d2aba4d7c0e58ab5085a50a441d81e9119a29ec7568701113202145718adb062a5834051862f0f0e0ee4881422d8a3a08ac5468647042e2b349af842d070a2b1a115c21703ba2b3210fc217159a06741c183911581085e10b8a8d0a3a0a5c0e88a7a842f14742f8819c840f3fd4224924483cf11fc20c8fee832b129c252843f093a4942096cd5b053617a206ec0dd22c9049609282f505ee301a092cc3d05e631f2069c9e5137d01b624880b32051005e010803101a6184c5fd88fb002e0a640f1806c81a7008401880d3056a11ec3e340d38062037406880d700421da40f2800701a6067429181250f063daa092cacd05ee07a453240d383de078c5a48031085a0794b73885b01ba034406b8021116a1fcc1e980d3024a12441df83872012196480941259ed600e412e40b9883e0c9c2ba85712335024e04980b90aea15dc88840b99d4e4322049d115225215cc866406d952a0bbc5564031843e00c405c81250779014e3469910806304941de803080671cfc0b6994a8063087c0928033033a01940628f7f00a607bc0688dbf025a142c50f81950c8e00c45fd948f04e6025cc39842f2de200d431590030392079cb79843d123e1bbc44784bd045a31e43de8d44806304b40ca8647043e0494019819d00ca014c0628f7f00da024cb5997332fba02bc7ed83cf07b651b402c8a27200a400c21f900b0e661ce43ab900d2c1a00c2049c64700da067403281e303de10bc481822b01260b3c59e891f0012400c0f3843d0ba22d020cac12d043e0494019819d00ca03147bf81d700a607bc5bc80b114c62df45dd9467051a22e420880571f5a5eb47ed87390eae0d24b74956f202104b62928033824a00cc2a282b48173035c06e900680a7035c020c0d11ec900ce2918207006601640208bfb043e04941de989500da00a405640338082148c313821f024a014c1de8033312a53ec11d87372d15014e09283bd00822fec2918207043e0494c4a806d006600a43228b7914c6022c0fa94b500a61d0411d94a526ce5eb40ca81dd186e1d7c61d4053a9be27e4056951d0589010610f8523024a014c1da9895011e1c5448a8a01040e0104531864700520a4480380b92009010602c8040817336f422b845d082e) (ReplayFast.packedGroup 6 0x13d20fdc523018106ae2ea8141018206641d483a501ca064c3228195128e64f438386770f024f8c291800d00861f546d081aa81e703cc29585d30af25864c5582cc81e705040fd85d50a2a59442778123033209d4079878131624f8a0fdd8ab031107861b1977883bf42e40f08f728337103c11e92e08323066c82640c1818259bc0c8807b05990646c5580c183be175412081df0baa01ec166819103be174c0a080c104a608dc0fd42538182077c2ea81ed0322174c0a08253046f4f6c11d94c908e503060ef85d503da06442e98141018208dc129c8df050a0dc4a51858f047508de9ed823b2bb20a22060c1df0baa06440fd93db04761a943a094a500f60c4406041fb8baa174c0a083710b1e08ecaec81fa8323077c2e985d5032a050411b818907521f340c882530cd20a4430f827702b254b2129c6e72ade208a11bc1df0ba617540ca8141075606440c482372a264f6c13b4237884a1f349cd861e8323547c0c841df8282077c11b81988117187c0454237875209d41f781888443124c22b834f2029077e0a081df2dce0e6c0fc41aba82a11c40d5855e83bf16542bc878127c605040ef81f983320e941d480e51689077e0a0880507de52d40c980f33161072e0e581df1e22103c6e441df89260fac6e841cb860237320cac19503be5ae40e581f883bf06542ea86450086050418581df03f2189429589470442595c4bd8781293a4f8c3358523001a1f542628da10c1907e60ca85d502821fbc3b841df832a1f2c0ef419583f208dc03d8141059a0ea4ac9951308121c149ed8194846f077c3b887cd0311077e0ef823704830ea40c44237846e077c120422b85d208aa120c189084a1c842288770832b174c3bf80a90a86526cc0a8194846f05042e9819883bf586411b83a503be1dc211bc5d529fd08862ea81110bed08561cb833883bf18a4b2841cb8ba206f60a084d082730954473407981f2148c03c810f83ae067203cc0f90a46043c3e88515014a043c03c80f929aa5afc1d483af0fa2148c0de8855080a59640df83db144e02c409c81090f2e3df424f90ec827304e407c41bf8e720c4a087c0f929aa0ea43e885150a4604240878139012e0a5209cc7d1037a59644fe410f81f253541d481090fa2145429181bd021e2154202965907b6289c05890ed076e3df4834849f0faa4fcc87a410f81f253541d481090fa214542918097213103e60eb82170a4a07440b193bd09d6021420388992b0a64b4054955f00a2566407e87710c3e262c4ae9249230206fc87b8059078502d69ed93f9066102ae94e8299252501de591807680f7072c009816303c65b9c0f296e1075202a40f68139085a4d6477f9593305620fc38288171d3e0f141ca80f92fba524c11084cf015603bc0878503083a01ec05a410f81660a2c92a40ab84a602acc46835881f3072c009816303c6079409c83a92dc203e408083a3021e06420e5d41901f2079411b960d01c902d631180b50fda235c145936c838305a480440f983f2077c0e581c10f665b9c07c41f9a6b206220efc0130311072e21696dd03120ea409c85d88383062400981630382072c28681ed03c614420e5c1890026058c228992d07f907060c4801302c601ec0c493590026058c21696e71dfe162c2cf83f90a4106260c48236833f1adc059925683130b3401481f928dd04b620a86370e22385a07fc3b325b60e8482640f98c3e177422f8240811702c405483cd21ed01fe31285590a96155cc67407180de2c8c0ce81ef0052521a037c30d005201bcb06807100fe1a740f580a903da2e3c0cf81df03ba183c2fc8bea80ff00a41724071805256641724029805201fa026c2a9053900a60268013005256640724029809a4d5431a801300522264b0087f3269e02142d28071077a2fec1c480f880e3148c0264029809a191c1e781cb2f4601c404587830fe200a4c2c40f9a46603647f64071809a148c206804d2ac20f3c32381c901c60b140e583d30c6a004c42982b32dce0702026c013009a01fc07f862b01f1013603f8215025a074c08988b5081a5804315819d00260684026818905c65d0404a87b704ba531403883df0b19085609688b507e906be1c0821483132feca47879c825b013400981250259055e19b836c825b013403f82e302ae01540c4862b2e8206bc0ce8013077e04b20abc04d00fe0b8c3158647033a004c0e587010fe64d3cba297fd32020ed40ab98670ba20972171c62b0c8e108a116c3bf05e9062603f94c101c60624171807f0c56191c32f94c101c658041e782c5090e08b2171c07f298258041e782c507a6191c31587010cb20b9c39e82e3135d0b9e03f82c50e7a01fc32c855306610b8e03f9601079e5304173852b0d6e0652162d4030aa20b9a12ec25d246a06047f6425d82fe060c7fa418980fe5304071960107a60f3c323862b0e024ebc026801328e2214c11f81c12dce0acc0ce825d2dce51c446481890e825c34a9342b389f213dc39b85ff104e08ea0e0c3b50d066252096c12d02fe05d47ca412d9fda05cc8a2407f8566013400981c100fd0136009935507f60f1c096804c8567004c0ef412da6aa004c03b805112c21c8c17181c70d3a192404185f50566149405782c52a3a04b428d43c7878e0fee1ff83fb26aa004c07f819d00c6104400980ff0fe60ef41c48fec87ff)) (q (ReplayFast.packedGroup 6 0x22636593db067e0b82041cc4d003901860308083208212548294083893e125c98f40818cd211ca030d2df20460fdc968405f88ba12048204031896a07a461e400b803a18ac208934f003a017c018800b01f201dc48183bf011201842b6816302810186208828d010610ac50380610101022602f8061003a01dc208862b03720b1c2ef4083803a00c403b80f9077e240c02f8061292a104400581a107ca1eb41ef8e7101260dbc041808f0112091c0fe819d2d9a042cb1e408190be0202030d355003a01dc07c8031001608e40b183b500b6017c42d89030252067202fc01d082218ac9a7801d001601dc030800300be016c4b5853b0ba23102030c01d00c22a12049c28d07da00049fd4061803a00c4005807708220684003800f0a6604140718061003a191436b86d90b4d0186123804303e100c600e800b00ee18ac4d4822f04620804018864500c25efc33d87af012602ac2e881a5023d02ae00e800b046208bc481807700620184bdf809327ae14c49ed8c40812700743d7867b0c8a0804208862b326a069442f4061803a00c40058231045e26a403b8411120618ac030934f003a19149eb818280c300740189647001608c44d48077082217440558771309a217c08f9934806300749a9801d001600c4481822f00ee0554100819d046203e4208885f00c20ee40494061803a591c03080ab84660cd4b6f82791282007419483170cb21d02030c53506121d64b0580ec806308bc3c3400b803a01dc195801d00ee002c07c83b90302240c018817b02e24f5c0aa961912d500c600e80ab00ee002c07c83b90d060604208890301fa52ec0968061006205f2030c01d1206002c03b8155297608044ec93d701c658fc29d81d500c102ae00e8077001603e41dc86830302240c0a980ab030a284417089d901f9061680992ad09264a92055c01d01f2060400580770d060ee40a9828704fe240c0d080fd02aa2764b1f864501e20b8439880aa82e33ac44dc818502e23efa030c01d00ee240c31581a100c20b840aa86f30c8a18320c1c53b0b41060600e807726aa067400580f912061a0c1dc818110b60554094c0651f5a07bc0944181803a01dc00580f907721a0c9aa819d017e240c2e8877100ca042c8074163835e0dfa0a9c01d082259aa0a0c85b02aa1e1c293400b801602feb23801c80170074208862b00164d3a049c141012602fa0a0c18301f902069a9801c8017020400e800b01124d4a096c28d2cc64e42005c01d00ee03e41df800a81fb024cca0400b803a104431581b901060684146842b121a01dc16f82dd00160dc41b583e5060a07c4337805906ce54fa07cc44f003902a610380a903ce4902054c20703ce08f47f8408b83ee3fd4232925080f73fcc92d840f03ee643492e406fa4ce40041fb846524f2643492c405da0b64c942329308804f105c7d8401d804e062400e816303c61474054807b29b210a42a4807b0f0e0e340cf81da804f083c00ec01d01fa01740c4401d8312007407c80270ee2557c1694027804e0b4c0c48013003a557c04540278312004c213806f05ca0624013801d0152557c30f87711ff903f628e81d701f30e740c440d985120a0c1dc822f046a524a06bc40f24a501be9ad806e817f07047da4081a6aa054a013c02700a20212013c027025a0204b06805d0bc50206040955f010b01940f24081810204b400e861f0ee206c2040c081025a0a02040c12d004e007400980d701b2020404280650a22067429486052b0a1d84b0580f924c5021620380132d7602c2040c0132f1e02c202ed59903da07aa026c05927cd012e13f828700762d2a013c027025a012c026851c8097009c031815d025a004c3c98466804f04b400e80270722557c05481ed03d6149430f8771036d009e096801d080e004c9aa93bd2b0a22640428027009627649eb805b00ba02fc0a080fd0776020458885610506035c1c240fd880e012c9aa80272b0a004c4ec80bf27ae016c44c812d2c92134a05fc12d00de0eb405f851c8097009c09680fd00960eb403740fd825a024c28e404b804e101c44c9585277a04b400e8013010a4d541dd80810ee22c440fe80fd065e060402f828301ae012a0c0d75f0b4503f602b80590d0a0a0a040c53b010206c4a1d80ad00b2047cc9d84eb044e035c0fb408180ca19342884027a77a021420388992b0a4d5431a812d003a557cacc80a901fa262c4ae81990e2e020430f8771099e46040d8828f004e015c02c88b323fa50f492a412d80ca063c14b40bf830202fc0bf90fe81270604453404d837a014200ec4070f9a1ecc2228425003a1f34b4c8407088e21bc31b87c5160e1454026855b30ce04b2026c7cd0a2a004c2038445084e02c4212878b275e24b4331864511960d5c0aa97fd0f0e4f9402680c5012505069de9585113202140719465003e04fc0284121a822163207bc40f07d63fca079cff724ba124c93440e589b21352060c14101ca030403d81f88183039407980c1032a16a42e9807b059a109439e87cd00f202a4220939b02c6187c2b48beb063a3ff493b80f7093e04ca072c0f30182195c2ea86452c76010c0ca8141033214640c983a507521cf40f080e5035662c411b954927c607ec33486732b9206943e5873b024200d4c4882bb05c22fec08584b324ed08de2ea81930c8a3104198860313b6) (q (ReplayFast.packedGroup 6 0x3f9c4ab804f10021fdc104830d0f1e415c46381cc816f0f0c2ab83c920ad01161538065008902061939414808b0fdc2078045262602044a986bb09d6449405b90b68103103c1fb804526263c9c07081bd01e247941358081032a14ac30684dd064211c400280030421020648c93db243a0f0485b81bd0ade3c9c07080ab09ba18342cc859720b246ac1a4804f10061224a8680b722d2449401e8081067d01161fb80e1076e0ed41e383cd0ade06bc2c785912bb241648d18fcb31ce4f6c022868f04d6484c1a4804f1002200c3fb848904125434097830d22c6037c11f43cd81c20edc1da83c30aae4c8c1e4c1592a2d0f0e9f283c309090f1e0cf81ab03f64f941e1c6690aa90ede0ce81ab033e23921dac105036213741cb89590b060ece9f28485001e5e9a153c3f70dba0a9c966815325c502a605492dd203a120496040a98152127c21f902c82cf46540b3901c85ef0bdc7ce4095832a06844eb881909e20252071c0e3063e0e041d9805f80be40cc1fb92f283f307e4b8843b382a64c3c0a9848120c5038e18f815d26664c14829844908ca4b7c98f810502ce05cc8d9917102de156401e80e307824dca1d4c83f01da0b621d3c3a7206611e482943a788fe103c98243a587d6124c82943a3a5ce4c3c2249062860f3ffc925844924ad0be617c8307092e119496243a1890211747ce439da616017c9a0439ba60e0fdc81a412794ea049c599438d877e1c641de408b81aa55cc25c407b811601ea161c19501565782023c0470585035e06b838c856b054c15a4397832a06c42a5895881534c04224904e803702a4ae3801a872b35d421e8d8281af0e5423f80d6872b3fc423c8ff6833711b4237866d0cd6001c29b819a86db054c1b64391837a06542958958833706c408280050006010c2629562832306440cd9335093e4b6a1b6c36d260e4b1c24f903486db0db421f848120490db682a844925c1049e095812715f508b62d9822c84b705d47ce410b84b6054c39b810b025206bcc63823a83f30014b5441298e6e042c12d81530476096c0fc85df0dee0f740db812900860db486c410b8216121c12d41f9831e1cdc0c2810b04b604a40a981f90356062c0c698c704764fc49e5848d2e1a0a1c8fd806113ae069430041a980a206941bd410b84b6054c085819d03f206a439b823b00a250841afc7d527c906960f5834c82bf076c2a686b8821706a439b825b036e04a40a9804304760e3c39b81a904b6054c0218129036e06140ae818f021608ec531815f0bbe4f2c08a960d00ca06940b482f5077e0a0c7518633313106967d98faf092a3eda0afc18502ba298c39b81a904b6054c0218129036e1bdc1ee823b035e575c37696a909ca06940029372821705741af81af0216298c1c7823a82174d3c0e989d70d462104085815f22ca456424b8fa482bf05cc0af8fba86bf0d7c0ed89d72ffa5c34287435f94c60724216878706f601820d4c18504b606dcaea93f9318e53ec0ed81ab0aae298c0e4835f085a63140d4435f86be07221b6c54b000a0db21c7c1a303ce072402c86bb085e54f4aeb438da4d23fd424092508703412c999848125f9096e39d873704b5024e049924724d208f47fb425b897204c41c098c681ab03541c28953008614ac0de81950396183419084710eea000c12d4385a81e11b423786690a7a12e21bcc49101664ba2110c38f04420e3c1bc9019082e40a21c0c1c112a60d4a1bfc1ef29010de61c78465092e4af21b8c9fd016244021a6c4af06990dbe0f084b284b7065412d81cb000a26da0d3c0ab034e4e3a195c52b06550db6b54860c86d7067c09841f986d607049fe81f886d7067c0c0873702610d9e24c820486b306f42a7401d92d200721a7c3d9003901de03b801c868b0de400e42e385c600721a1d5830039048e091801c80ff01fc00e433989fe007219bc51500390cd6b5f801c865f13bc00e425b84b60072195d57f00390ca62a3801c863b13f400e431789ce0072189c8fb00390c2e185801c85470a8c00e4297852e0072188c34300390c26abe801c860b159c00e430187e20072109c21300390ba6402801c85cf1c3c00e42e588860072169c39b00390b36b45801c858f22d400e42c58ad60072159c671003909be137801c8553594400e41d383a600720fac1f500390a761e4801c85330e9c00e429591860072148c89100390a3e538801c851725bc00e42858be20072140c855003909e63f9801c84eb214c00e425d91fe007212ac6810039094e4b3801c848f0d1400e42458d220072120c79d003908e6585801c846f100400e4235848a0072119d94b003908c69ae801c845f588c00e4227b2860072012c0250039083eb03801c840f4ec400e41fd9df600720fdd735003907e61f7801c83ef580400e41f1a98a00720f6d619003907aeb1d801c83cf557400e41e1a9aa00720edd4c100390756aa7801c838352d400e41bd8c8a00720dbc651003906c6327801c835f174400e41ab8bae00720cfc5d500390656312801c831f1f2c00e41898c8e00720c2c7d10039060e291801c8303198c00e417d8cc200720bdc65f003905c632e801c82c7196c00e41538cb20072096c657003904a632a801c820b194c00e40fd8c560072076c629003902ae313801c8127024c922849f1fe9024e207849d1fdd023ea9393cb05c1) (ReplayFast.packedGroup 6 0x1f4071952f0129032e0d581e500ca030a00bc06f008a06ac0d780cb00ca078c0f780df14c62c14067801701760e7c1f3807d2a2a0c1a06fc0df02a6032c03281ab2c1a0efc2d9901281bf032c032806f008a06ac0d780c7019e58341df85b3045a545480840cf819607bc0f1806500de06ac0d78a63160a02ec1cf83e7119201f2065c1ab03c9031e02281af0476545417c40c3835e54540c290628177062411381c9085a0ef41c48164814b0db411d409584e6400a03fc2f902a60e8a03ed0532a5e402a037c1ab035e07940f1806f06ae2dc2037c1ab03ca07bc0f181d7010a1df4037802917862f342128407030a1112037c19515fe2d240fe8227090e060c1478375014a025c7b4405380d20792022c1ab035e152c2ac8053036e010c0c2804508d6069c04a808514c609541de838906f60592022c1ab033a01942a5855900a606dc021806f035606740c2804509360fca037c195034220644eb860d00720b02022c1ab035e014c094802327f206740c7818502a615642ab8045077e0ef4b06863b0185014e037807d00a6508203ec06f08d201f437386c70e8653eca10407d835e01bc3a29551018d01be0c181af0aae01bc2ac81ab27f201fc39081ab00de06bc0f285570ab208bc9fc807f03c206c42a5819500fa01e4140844507a60f544ac81f90176089c10783610de201d4b6483168177025c51e817704661154ab9873e80ff07942128429318a0eec0aa824280fb0eec0f0406f8ab2152c2ab81ab032a01bc0d8807d01764fe403f83bf077a0c6cb06863b07aa25640fc8023033a030e0f781e305922d1a05dc06f008606c42ac81ab09d62484ab0820280ff15640d5819d00fe187203ec1b10a96155c0ca944506861f14b8883d5000a5aa44ac406f835601bc1df80ba80df06ac03783bd07120bc2037c07d00de15642ab82ff01860cf418087fa81870f3c06180c781960e6c063846520a9032e99092f50902410a061c1af27960564aff871880fb01bc0d785590aae06ac0ce93f901860efc1de831b0c76103404b80651eee01f4229905520864f2c063c45d0735030e0d580c2817b401c802845d201501be0d785590aae06ac34f86e72ade1b3403793f92ae602f4061c07f017502f60ca83bd063626f422a818902f901be34f86e70d8e06acca3806f10ae02ee2d982f080df1a7c37386c7328e1fec2ab86cd0ab206ac0d783bf318a62e416f8bfb00dd0236046837c81530efc1c383ca813709b41308fc6811b023420b84971fe102367f78465248101760b99160808b096c803402380560114011815700ba537c01c808d02f2119406790a880bb023402280230056055c07080a908ca11fc78b931300ba06dc04d817880bb00ac011805c8153023402280230056055c976849305de547c0d5915f02e6079204dc0392ae6537c18c84f0811b026c82d8023205a00ac81d845705de375c022815701c206dc07480390119026e011802b02ae0114ab9803901d101160158023008a40b481d845d209d011602283f708ca4c02022d31b09024bb2015c02301c2011404d82b7015200ac0c18007033900ae08281b101c205740b980bb2baa156427584dd00562562003c183020a06c40cf81ab08da11bc336866b000a001c262853712b102ee8b7848122bd02de0c1819f03560f040cd409b8046026c15a82a48137008c02280cb2ba642a423f90b702a64302022c1830046011415b82a52ba63dc49fc95731fa21cf47fc82bb053e323405d816d1f1608e4c48404f820a06c4306839711f219b4236404582a6416a015c03d01ce4dccc7f40238046116c01582af008a054c82d849f02a64cfa022c02b00460b2c167402b80461b2c9ed95c7067e00ac04d8045009e07ec39881e705c2280c0638364809f013c81d823d2625026e39e802a809f116c1508512808b3e2c24b911a805764340de86cb067e4fcc070884d03da00ac0bd82a90b0605f40158003001a25640c184c50dea50443ea866b13ae1b9c105896a805703f405587d48047026c01580b7008a4f6c05e80f12446008c12b927480474f6c91180e101be0f1c2438159236241641a4804f1002200c3fb8489018615bc0de8583035e543427895d922de42ec8f4944300461a1c334820927c60c344b540c381be03841da931b0d76030c89540dfa7b6488c05580e1265e124c98d84dd01be416409795ff05b215d48d8412f81c215bc0de860d0b2e46c41a4804f10061224a86879122de556c99e40f1817a026c01580b701c264349f9800329be0ca426e81c0817b026c0c1802b25ba1b2c19f910d008a030c966409b805602dc02280e101024b74c8695c7017a4b3404d82a0817b1cf4971408192a606f40408213000a000c9f182110cd211b42a782e6816f3ccc773869f0995026e0cf816703390116015901d209e1a7c36580450a7a11c2022c6cb0d3e375c070990d27e60cfc0018f8b08e60ca426e84e3207602f47b8402b81c21b74022901d1bae00ac82383eb2076026c82b955b1f4604bc05584dd01be4f6c82c8fe7016e15bc0de80f10c1a255c2cb87e91f7104be354844d08e20014001895304220d6206fc0ab09ba0e0a05bc2d92bfe15d47dc409b80561e6c823402b816e164401595d501360eda015c0b7035e57647e8868f0b223ee42c790590b0606f46eb86dd01c213c47b893db0056)))) (q (q (ReplayFast.packedGroup 6 0xb43ed403d8f0e1b2401e81010dce04441d593650b6a06644da8369009500ee00f84b903021cc40158015001a088416194fb05b200e4a6f82530d3e014404e803b0f0e1b2401e81010dce04441d593652d8206644da9489009500ee04e80b913fa0714bff8a13007610ac9ee403d81c20dca00ac01f044253ec01580390972537c12981810e620054043803d0162519c03786cf2efa572c2da403d803e003425c81810e62061411082c329f60b6401c94df04a60144050848f009100ee17085ad038a1b34ae782b8802b003400f84b903021cc403d8185044200e4a6f82530d3e0144c8a97cb0122005401d86e7145a0b84b60851f2d8d00ee36686e3096100ae11085390971007e0068051003e64549f2401f801a01441af9551321a5652006c1bd033e0a2c006801f034203f4071839300ee0a5401e94110721007e060800d003e11b43ff800d003e1134a07819f08da19a42378003000a50540c9813b07a2061405693e306960d9c230401f83da0614321834c801b067c0de825d00d6067c198800d003e1dc4c61819f27c604fc3f7401f80d6067c04980610306007c015810b00d6067c0c8401f833e01ac19893db013201840c1800d037a1bdc068807d2bee0cfc02c873f0ce604b40c289cf00860c2c4ee83450b2e048c0cc807f03be096401d801f09ea01cc1d883232ed600c42178bfa8077043401d8283026901fe01a814480fb1bdc03e806b00c2067c0e3807f066e0614185407f8662060c3ea95490e7e06141a6407d81a201ac0cf80c5026d01ae0cf80610e7a03fc0cf80610e7a0cdc3998739030600349ed87e727e6571c04487d5065e048c0cc822931620ebc1d882bb17f60bf2030c00d033e0dac11093f32b8e0ba4060819f05a616240cc98b107625472006c19f032a14ac2b180c1037a00344fb8324801b067c0de833104ba067c1958111032a14ac2b182d1018206f49f180990262003409f89f50306088ca4e88f50b3100be40781e90d79001e003818301d2063c01740078356067c03e806b00c20294237846d2bc2000c0d483c5012a379c0034061833e01440d5848703f60f1c9f296390d760ecc339800d03ce06a426280e5040a018421e81b1020a3bb44ac406b80fa067c0c280b700d609ec3a2406b833e06ac0d88105008601ac50f82ab01d501f60cf8051035601fc0c2833503c20ebc3b2818d004a089c03e8097284201e40838a3d00d6425a03fc19f035264340ae82a301f601fa017c1ab015600bc07440b783561e8c05b80e9155503ee02881a50f0d03c60c4834c81d3067c0c180e3107e03a40d4877d050a00745e181d1167103a60c1819f01c603a43c3801d034903a60c182ea80c3067c1e38060805f00bc0be40e781fa061416640e385d20142070c52d0e9a0c1206fd66712ea037c7e4845d1f9d037e232825e819f105c7cc40cb831223aa063d0050aee404201ec039007a076a013c02723260bb47d94027804e119424b9190817b10a40aa40bba2ae3e74224915a813f027c54a81d703c62df40148b04813f027c0ee81ef005229f204fc1e903de299204cc099013e3c8411e8ee0813f103c24f8edc813337446e6849d1b81021626084c30132120c00f407d880a111c22283db084a01f41dd875702ba1a6c0428181054656fc1154085837e01f62028445084a0f6c22383af00fa06040428739057a0ae40a8832d02d5021611795cb0e723cc203ec447002e0ebc0ce9659080a1114212961700fa021403c872f17d6019404f8b7f177a5e945ce409f80ca10f43d04085802e101422283db010a285cadf94130455021605f8447002e0ebc2028445010a1a242ef98c5059a03f408d40858d423754ab6874280fb02c403e8405084e027c14697ff010a02ec395982681770a3421397f50e5628e2042c07d051a624407c946d273e09f417d407d8162104c9db406f80ae02b202dc0bd00b64a541fb929880b71204232929e8023005c037805b00fa06f40a78147018e004407e8043052a037c0ed4011810a01bc03e8591002e016c0a78147018e02ec0a6819f2bb20044018821b038500462c8814f028e031c05d819f03ca05340cf95d914c6086c008818504de02ac6f284e11b621632063d5d502de0afc01e847d0f06032a042c07d033e021205dc2f701764574232916080fb016c061813d031a07ac00b806f018e033c03e40df8072138c23980fb0cda253203ec1eb00a201f2067d89128ce02b4065d677069d031e061805b002e01bc243846d078a025400e81a88187005c2ef40bb85ee0e841fb915a812b017c98f905308ca4c1203ec36f05b5016ea10806f002e5764161803929f657844b684e308e619b4334944727e2010c04a805b09e206240db973702aa0d0c0c6818b067601f42e08fc080fb04d4300839c80b7005c23995d903460f8c0d083d501f605542f08e0300b606347e0813500f9025600b84732bb2067c2c681a307c606841ea8e3901f6178419e805b07763f0418e807d86de3cda037c487047501160228dd3092a370a022c3f7092e3b8a013c0271f5d005e0d58017008a583420381e1030a261a022c017008a0ddc0f04045835606bc00b81e503c6075c032806f008a01f404a80c700c36434b1c8060812b054c0618aed07ce415203ec1ab035e005c0f2806500de02ec0d581af03ca019402284870196) (q (ReplayFast.packedGroup 6 0x3f7a026c501082e407a024c1ad0092026c1308fcb082e3f22025c24b024900de01b824b0156004c011806b0e6e0b3201bc6f7000a000412586a1002e004c03595d92ade1b9c0de84f9061227e436380372e92130c2d38743062a0ab4b8a818514c5012613180db1f95011642d992d107d007e170842b05be0f84149938d11e1003e1ae80bd0779000602493db23f60004024800f003e000c02580448077004c01d404bb122089c243806e808b4f6c107852f13fa37b200fc0010092007c0c28300803f092c00f8001001e086410e96ab065a19a411793e3322a004c27c4001809200049ed91fa8003092c024800f000201ac0374001800a06f4125801f00020ef41df80450b2e05340d38a632daa274a022c049001e01bc12583bd27b605641c68073085a004c0588ded14060f9c03489ff01923fda00fc04927b6092c0258075000a0564243801f1f820ef41c68073085a02c41288a0307ce01a44778fce803f01d42438227001e0124025800527b602ac710807914460114aeb804d04a2599c4ba801f14060f9c03b401f8da207fc00f4079a7b6054c2294075801e01240374073818210ac1c6406f802604c2035c0050185012e1258005018600140f293db063e478a024c24b0d961b9c350801327b6213c01fc29b0035003e12594f904964f6c10f800f0dee13a427086a500ea39b403c803f2b360874aec871b0e12005c19486d500d6012c03795ff107e01240394079a7b6092cb33803b2b2a049203bc0691f9d003e00780130e81003e9ed95f71bda003c356966700260324511400faa92000c0079551037a4f6c10f8473010a4ffc0d781cb119e368203ac6a50bb501ce908825713fd01be025806b07d609c44ff404b809603ca035cfe3009649a202ac20d019a0ccc138885c809f013cc9284cf04ce09a47fb404f809e3f14267827123b1013e027900b04ca3fb2027c263303d012e07b8ff507ee496a01ac04703a2041a00dc035003601546c1804b1a0a07cc693804f1b0a111c39088f7075a10a46668c4f06a22f8a027c04f037a006c01a804b1a0a07cc69380551b06004c2238311052223dc1d683951b1633343758509189e1d7c112920a809700140f280550036012c00985df01ce2d940358487044e073c5f1406b809e0154002830d0036004c02585df01ce2d946c181e50ec609dc0e78771305e2f8a027c01b0026012c00280550bbe039c0f2803515560a140274055800a006c00981e5032a07f402a4061800a015e0f781e480ab075c5f1404f83c6075c57b404b806a01060098180806b061400dc00503ca07bc6a04015925606ca009c0050306067403280150312060c002801b01fa00a4009803504720ce439e804b0082013c0258189085a5b9c0e495ff06c20cc49fc82828083004c01480fd053a074c1cc8889077100d60308005002a006c009802901fa060c0a98035053a275c0da81d30732523c01b80d90e6622240374035800a005400d801300aa044c08a80350bbe5b9c1dc868300823fb202ac061000a005400d8043002603f40c481a3030601541c7881d03920b8cc2c83db085a18cc42f805700d60ee408f8683035e3eb442d8787018d01ae00a802904161ce4b9f405581fa0154004815f2815018600280150036004c07e81890482079c38081f1053a10b401a806102a601ac2ef811700df0ee4341901280d7010c07e81a313620482030c01503e210b4120829d000a004c014818304721cf4025804f87720fa419686b10661012e14480b5050d006e00d8005030600761bf819c803700542148185088a0f5c1e9872103125e8c0c1828f012e083c1138447000a067400e87332b8e5034b6480af30b25f7403a81192ae6012c00d80d10291012e00a8429044e06240d18005020a16342ef88290532005a00ec015030a060c1478097044e001400e8487009e012c2188f6e809f00542148185088a0f5c10782270346060c02781f90de21cfa025c0d101d5007604b8189034606740bd8195003a0ac418780a71fe900767b78f6d1b4611e424e8f6901023d9a00ac015003a01e407c8185000a060c0ce9659012e28f40328f76806306f454c402f80e2298a010c2312936091200ac9fd000a060c0ce806501620c7c00a401d803a2f3400281830a8100760028183021d00567c381531f21003609880d50971001e0f28005800e0054006801d0e720ea400a801d03060084ab98005281e094c00180ad2ba6123cbc64021801a005400e990d0e7a03fa00ec02f001a005401096390306254c00e81a9091e4ccc96c849f2095007600680150042060c4a9801c805f00540c1800d0042254c42d801d803a04240494021805e008406b402f801a00bc42d801d0212035a017c00d00a2123c0378073016600bc97f8185006100be00a833103064fe40068051066a012c030806b005d01ce00a848f00de313c0c1833127f20034025806100d62a42037c06707ce4112035c63d07560dc2030c3a70701012e9fc83c50f0e1dd431e83ab2eda065a024c493074a0fac2ba8fb6802b0054a10403d807a0124852847f1ed5012624984571ed100f685690a708ca3db201dc1850e8900e613b94df005b14fc016848108ba40fa016d03107ee4bc200ac0070029007e0c2826e802b007c0068221097200ac16194fb00721a7ca6f825305b2005401d803d0172) (ReplayFast.packedGroup 6 0x2f245d5861b001d00460038013038200243b885a900c20034002801101ce346466e8d151586273434183b901ea04cc30d92a1092a0852008c007002607043b88061001a001408e8019062206740f18b371662296c0088b20801301840068001000a005c0048019075a078200ccac303c62cb2004c003002e004c02181c100c200340038001000a03f4073840d03a6346468a8ac303ee044c081875f03ae2eec0168039121e4fac9c398c3035a05a4004802703e209fc0a58248802f018400082992dce521c00280611599005621697a3019607c40a1878302bd002e001817d03020654005400f81ea085416a8132801b000c0028013001e06140be80ab033a078c0018013001e06140be8195000207841d680050156067400380fd046e17ec16282e51432011c26d800c802303d4006400f801e07bc1a080050145003e1a080050146001c007883f025616f400a81e307160094032843b110a21b43f588bd030e03bc5a48d5103a633bc3b08346801f0054007801300210056009834108ea001c6a881c11a8e1d7c1c5867f19de000c0098043038200140f181d716922f3407e81d303aa00b4089803926ce243c0d640118382351a007c00703c6075c6a880030ebe186c2e4838b0002004c5a48bcd04ea19fc45f8cef18fa074c089810326aa2664085820a800f000c00980ed031e05f2001c011037a003c003818900020a6400181d714a500460de80070312238a007c1bd001e0144078400f807e0624022400b800a177a001c003000e0014528835703c6049a001c787000a0554012919d321a554401d40018026003c0008185001624140008005030a000c00784270895000e000818503e6004400a80010006003c07c8005099a085a00ac001030a07cc00a80110006002cc968771001e03e4003806300660bcc7fe4015800206140f98003001664b4142800f01f200d2008c001030a07cc001800b325a1dc400780f9000a047414280350026003606e914a8017002c0078001084e061407c80970faa0a34473828f02720064bef946705b9002e0099420800700040c28013002e0602000c001001e004c00184b9001a00c414540038002004c0c082b3001e1cc4044822129ee1b2436680830006062411a828b0709000e007801f00390006002800114c6000c03581bd002e00140078013085e0724b738011077a0e240d698f33129000e03581bd001e164440e834d0003003c000800300160052001c01b00020a6c002819d002610542068003005200349f9822106f20e14495802110b500a620684150036000414d8005033a004c00b83bf0b661dc480392a100d204d2001c01b00020a6c002819d01fa003c00980030052005c03583bf0b6625ac23781ad0b22058200ac00101fa641c00a40298006004c006808b04420d4c9ed8059037a056c0b140158002004c014800d27e608840158014805300140008029001e004c00b806b13a207dca33802f27b655249f981590b22182c9cc804b077a0bd2017c001002e274400d829b000a06740148013005e02a200ec005006d00060008005005200f2000c01d001e08040fa8013000a0004336867500aa1b9c02783bd077e1dfc21a83032c82074a00ec00f040200a4020804d000219d402b8731011e013400d8013000a0494029801c80af004c007806b153212e202ad6a72daa0872026c0050079010603580408097003c0028377292e0e2201bc3bd0712050200ecff31fe214047fd400f801e004c002801d030a10a40c0844b2dce01aa00ec00f031200dc01480050516007201bc00f005200dc5a48005013e003c0c48013000a078c021819d00d602ac00096e7005a19b433a83bd07121b9c02d403783d2005c00780d30052004c00281ef14d22994539841b00ce17e400d8a790536063c821400f809206142238013000a012c14b80e7080e0d5c2228425001e294401b404b8a2e001a024c005007e011602b8bcc807f075c0f2403d953e2e0c0ec8c3c801701c4005400982fe05a40ba802700123e6c06780ba806f00dc00991a8806f00dc8cf84651f7d00de01e80372332142c9f9990d0006091ca6f403da36a0fdc7df4037892e3efa016c591071d0096022802d08ee004c002803d044201ac2ef86e3006e065441f82d9049e009201ec03f005a1a7cc888477002600f401b8357107e02fc498403f805a503c2ab8037004b216c012883e805b00fc23b8013097200142ef823b0ab200b481c8045009500b623b8013047600b49fc8045806e0112016c013097200142ef823b0aae00b4035828900920a0a025c05d033901263c7951b00bd00de059801a800300dc055801302e20014024818914c600dc0008013009206f403d93550095012601b8049037a06141034049806e001400081e500d2006c0368044806f000401b80a50026092c01b8011002e57640358005000202ac027805500920134a5286d303fe1d1c0c281e7077a0efca9b8a6306b60d540d0935503a610340dc832305ae562a026c0df109d012601d8741077a0efc0ff84f32cee1904bee906e806f092c03583110496004c00080370e621b1ca7b822a806f092c02494f70d9a006c00980370536213a024c24b00d606f400d8013006e0014000808d009a06ec0ff89f900920ef41b1940d0b4d0136046884f009a119424b8257240d01360268fc9049a))) (q (ReplayFast.packedGroup 2 0x75c5e68d1b058e09e467783d70b62351c00181a1179a005468d400f800a01841bf8acc8013000c0308013000a06040b8828b030a03f4a40819c8003000c030800d00260014000818102e2061407e8a632dce0062000c0130382018400080050012004414c96e7159a004c0308007139a35443b885a903ae) (q (ReplayFast.packedGroup 1 0x2a001c003000e01840068013001e03f40be8d51000a012408580231a360c4c63e86fb1a7500160308005159a001c030800f1aa20024000883f001a) (ReplayFast.packedGroup 0 0x4c0008003030a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35345 : (runProg 6 (evenMask 217) (s35345,get4 s35345 0) p35345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h68 h80 h88 h100 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R (R Z6828 u64 64) u68 68) u88 88),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4548,(R (R Z7577 u64 64) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5319 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2320 109),Z6084,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z267,Z3721,Z6952,Z267⟩,⟨(R Z1037 u88 88),Z4924,(R (R Z7684 u64 64) u88 88),(R Z1037 u88 88)⟩,⟨Z1791,(R Z5466 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2518 113),(R Z6404 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z489,(R Z4092 u103 103),Z7122,Z489⟩,⟨(R u93 Z1286 93),Z5073,Z7782,(R u93 Z1286 93)⟩,⟨Z1983,(R (R Z5624 u63 63) u127 127),Z1983,Z1983⟩,⟨(R u120 Z2762 120),Z6584,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z583 16),Z4264,(R Z7340 u88 88),(R u16 Z583 16)⟩,⟨Z1418,Z5203,Z1418,Z1418⟩,⟨Z2214,(R (R Z5816 u63 63) u127 127),Z2214,Z2214⟩,⟨Z3045,(R Z6738 u68 68),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z6845 u68 68),Z35⟩,⟨Z934,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7616,Z934⟩,⟨(R u29 Z1565 29),Z5343,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),Z6150,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3773,Z6995,(R u8 Z309 8)⟩,⟨Z1108,Z4952,Z7709,Z1108⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z6456 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z510,Z4130,(R Z7151 u64 64),Z510⟩,⟨Z1335,Z5115,(R Z7807 u64 64),Z1335⟩,⟨(R Z2051 u56 56),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2803,Z6630,Z2803,Z2803⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4351,Z7370,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,Z5228,Z1440,Z1440⟩,⟨Z2238,(R Z5954 u68 68),Z2238,Z2238⟩,⟨(R u60 Z3072 60),(R Z6758 u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3619,(R Z6861 u68 68),(R Z87 u68 68)⟩,⟨Z983,Z4655,(R Z7643 u88 88),Z983⟩,⟨(R Z1654 u88 88),(R Z5375 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2395 45),(R Z6232 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3861,(R Z7030 u64 64),(R u8 Z359 8)⟩,⟨(R Z1147 u88 88),(R (R Z4990 u63 63) u127 127),Z7736,(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5549 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z6496,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z548,Z4168,(R Z7203 u88 88),Z548⟩,⟨Z1360,Z5141,Z7840,Z1360⟩,⟨Z2157,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2157,Z2157⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6678,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z750,Z4426,Z7496,Z750⟩,⟨(R u29 Z1471 29),Z5253,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2254 60),(R Z5990 u68 68),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3205,(R Z6793 u68 68),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3672,(R (R Z6882 u64 64) u68 68),(R Z139 u68 68)⟩,⟨Z1000,(R (R Z4732 u63 63) u127 127),(R Z7663 u88 88),Z1000⟩,⟨Z1734,Z5422,Z1734,Z1734⟩,⟨(R Z2485 u80 80),(R Z6354 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z408 1),Z4054,Z7100,(R u1 Z408 1)⟩,⟨(R Z1197 u88 88),Z5040,(R Z7758 u64 64),(R Z1197 u88 88)⟩,⟨Z1956,Z5593,Z1956,Z1956⟩,⟨(R Z2651 u56 56),Z6546,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z567,(R Z4215 u100 100),Z7266,Z567⟩,⟨Z1394,(R (R Z5164 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2182,(R Z5772 u100 100),Z2182,Z2182⟩,⟨(R u60 Z2959 60),(R Z6718 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4510 u63 63) u127 127),(R Z7538 u64 64),(R u16 Z787 16)⟩,⟨(R u93 Z1493 93),(R Z5290 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6024 u68 68),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3352,(R Z6810 u68 68),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R Z6832 u68 68),(R u65 Z22 65)⟩,⟨Z907,(R Z4554 u100 100),Z7589,Z907⟩,⟨(R u93 Z1530 93),Z5328,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2325 109),(R Z6100 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z290,Z3735,(R Z6971 u88 88),Z290⟩,⟨(R (R Z1041 u68 68) u88 88),Z4932,Z7688,(R (R Z1041 u68 68) u88 88)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5475,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2523 49),Z6420,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z497,Z4100,Z7130,Z497⟩,⟨(R u93 Z1299 93),Z5079,(R Z7790 u64 64),(R u93 Z1299 93)⟩,⟨Z1999,Z5636,Z1999,Z1999⟩,⟨Z2770,(R Z6598 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z594,Z4308,Z7345,Z594⟩,⟨(R u60 Z1422 60),Z5211,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2220,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2220,Z2220⟩,⟨(R Z3049 u124 124),(R Z6742 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z6849 u68 68),(R u1 Z39 1)⟩,⟨Z959,Z4603,(R Z7629 u64 64),Z959⟩,⟨(R u93 Z1582 93),(R (R Z5351 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2358 109),Z6172,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z343,Z3799,Z7004,Z343⟩,⟨Z1119,Z4966,Z7715,Z1119⟩,⟨Z1832,Z5527,Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R Z6464 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z519,Z4140,Z7156,Z519⟩,⟨Z1345,Z5125,Z7815,Z1345⟩,⟨(R u45 Z2084 45),(R (R Z5692 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6640,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z671,(R (R Z4366 u63 63) u127 127),(R Z7376 u64 64),Z671⟩,⟨Z1445,(R (R Z5234 u63 63) u127 127),Z1445,Z1445⟩,⟨Z2242,(R Z5962 u68 68),Z2242,Z2242⟩,⟨Z3105,(R Z6766 u68 68),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R Z6866 u68 68),(R u1 Z92 1)⟩,⟨Z988,(R (R Z4671 u63 63) u127 127),(R Z7649 u88 88),Z988⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5381 u63 63) u100 100) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z6252,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3868,Z7059,(R u8 Z363 8)⟩,⟨Z1155,(R Z5002 u100 100),Z7741,Z1155⟩,⟨Z1930,(R Z5560 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2603 113),Z6512,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z555,(R (R Z4186 u63 63) u127 127),(R Z7231 u88 88),Z555⟩,⟨Z1380,(R (R Z5147 u63 63) u127 127),(R Z7851 u64 64),Z1380⟩,⟨Z2162,Z5738,Z2162,Z2162⟩,⟨Z2893,Z6696,Z2893,Z2893⟩⟩,⟨⟨(R Z773 u80 80),Z4442,(R Z7502 u88 88),(R Z773 u80 80)⟩,⟨(R u29 Z1480 29),Z5261,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u60 Z2258 60),(R Z5998 u68 68),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3209,(R Z6797 u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z161,Z3680,(R Z6889 u88 88),Z161⟩,⟨Z1004,Z4907,(R Z7667 u88 88),Z1004⟩,⟨Z1755,Z5432,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6368,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4062,(R Z7106 u64 64),(R u65 Z446 65)⟩,⟨Z1202,(R (R Z5050 u63 63) u127 127),Z7769,Z1202⟩,⟨Z1962,Z5601,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4224 u103 103),Z7273,(R u16 Z571 16)⟩,⟨Z1406,Z5173,Z1406,Z1406⟩,⟨Z2186,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2186,Z2186⟩,⟨Z2982,(R Z6722 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4518,Z7552,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1497 93),Z5296,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),Z6048,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3427,(R Z6815 u68 68),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,(R Z6837 u68 68),(R u65 Z26 65)⟩,⟨Z923,(R Z4563 u100 100),Z7606,Z923⟩,⟨(R u93 Z1534 93),(R Z5332 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z6130,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3756,(R Z6975 u88 88),(R Z294 u72 72)⟩,⟨(R u93 Z1077 93),Z4939,Z7695,(R u93 Z1077 93)⟩,⟨Z1820,(R (R Z5493 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z501,Z4115,Z7138,Z501⟩,⟨Z1321,(R Z5092 u100 100),Z7797,Z1321⟩,⟨(R u8 Z2034 8),(R (R Z5646 u63 63) u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2774 120),Z6606,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4318,Z7353,(R (R Z612 u68 68) u80 80)⟩,⟨(R u60 Z1426 60),Z5216,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2224,(R (R Z5846 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u60 Z3055 60),(R (R Z6747 u64 64) u68 68),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z6853 u68 68),(R u1 Z44 1)⟩,⟨Z968,(R (R Z4620 u63 63) u127 127),(R Z7634 u88 88),Z968⟩,⟨(R Z1604 u127 127),Z5358,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2362 109),Z6196,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3821,Z7011,(R (R Z350 u72 72) u103 103)⟩,⟨Z1138,Z4972,Z7721,Z1138⟩,⟨Z1836,Z5535,Z1836,Z1836⟩,⟨Z2575,(R Z6474 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z539,(R Z4151 u100 100),(R Z7169 u64 64),Z539⟩,⟨Z1349,Z5131,Z7820,Z1349⟩,⟨(R u109 Z2121 109),(R Z5710 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2871 120),Z6654,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z715,Z4374,Z7383,Z715⟩,⟨Z1453,Z5240,Z1453,Z1453⟩,⟨Z2246,(R Z5974 u68 68),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6770 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R Z6871 u68 68),(R u1 Z103 1)⟩,⟨Z992,Z4702,(R Z7653 u88 88),Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5397,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,Z6268,Z2467,Z2467⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3876,Z7082,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1169,(R Z5016 u100 100),Z7746,Z1169⟩,⟨Z1945,(R (R Z5571 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z6528,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,Z4198,Z7241,Z559⟩,⟨Z1384,(R Z5152 u100 100),Z1384,Z1384⟩,⟨Z2171,(R (R Z5752 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u113 Z2928 113),Z6704,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4462,(R Z7506 u88 88),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,(R Z6006 u68 68),Z2269,Z2269⟩,⟨(R u120 Z3310 120),(R Z6801 u68 68),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3707,Z6894,(R u65 Z227 65)⟩,⟨Z1008,(R Z4913 u103 103),(R Z7671 u88 88),Z1008⟩,⟨(R Z1761 u100 100),(R (R Z5442 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,Z4074,(R Z7110 u88 88),Z471⟩,⟨(R u8 Z1209 8),Z5059,Z7773,(R u8 Z1209 8)⟩,⟨Z1968,(R Z5610 u100 100),Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R Z6566 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z575,Z4236,Z7281,Z575⟩,⟨Z1410,(R (R Z5182 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2197,(R Z5791 u103 103),Z2197,Z2197⟩,⟨(R Z2995 u124 124),(R Z6726 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4526,(R Z7565 u64 64),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1501 29),Z5305,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z6060,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3463,(R (R Z6820 u68 68) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3545,(R Z6841 u68 68),(R u65 Z30 65)⟩,⟨Z930,(R Z4583 u100 100),(R Z7611 u64 64),Z930⟩,⟨(R u29 Z1554 29),(R (R Z5339 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z6138,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z298,Z3762,(R (R Z6981 u64 64) u88 88),Z298⟩,⟨Z1095,Z4945,Z7699,Z1095⟩,⟨Z1824,(R (R Z5502 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z6444,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z506,(R (R Z4120 u63 63) u127 127),Z7146,Z506⟩,⟨Z1328,Z5104,(R Z7802 u64 64),Z1328⟩,⟨Z2041,Z5661,Z2041,Z2041⟩,⟨Z2779,Z6616,Z2779,Z2779⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4332 u100 100),(R Z7361 u64 64),(R (R Z616 u68 68) u80 80)⟩,⟨Z1430,Z5223,Z1430,Z1430⟩,⟨Z2232,(R (R Z5862 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u60 Z3062 60),(R Z6754 u68 68),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z6857 u68 68),(R u65 Z68 65)⟩,⟨Z979,(R Z4644 u103 103),(R Z7638 u88 88),Z979⟩,⟨(R Z1628 u64 64),Z5368,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2382,Z6214,Z2382,Z2382⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3830,Z7019,(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z1143 u88 88),Z4980,(R Z7732 u64 64),(R Z1143 u88 88)⟩,⟨Z1840,(R (R Z5543 u100 100) u103 103),Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R Z6488 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z544,Z4156,Z7177,Z544⟩,⟨Z1356,(R (R Z5137 u63 63) u127 127),(R Z7831 u64 64),Z1356⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨(R u120 Z2878 120),Z6664,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4414,Z7490,(R Z721 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5246 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2250 60),(R (R Z5982 u68 68) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3181 u64 64),(R Z6774 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R Z6876 u68 68),(R u65 Z127 65)⟩,⟨Z996,(R (R Z4707 u63 63) u127 127),(R (R Z7659 u64 64) u88 88),Z996⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5407 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,Z6284,Z2478,Z2478⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3881,Z7091,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1190,(R Z5030 u103 103),Z7752,Z1190⟩,⟨Z1949,(R (R Z5580 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z6538,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z563,Z4206,Z7254,Z563⟩,⟨Z1390,Z5158,Z1390,Z1390⟩,⟨Z2177,(R (R Z5762 u100 100) u103 103),Z2177,Z2177⟩,⟨Z2942,(R Z6713 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4468 u63 63) u127 127),Z7516,(R u16 Z783 16)⟩,⟨(R u93 Z1489 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6014 u68 68),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3335,(R (R Z6806 u68 68) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z247,Z3715,Z6901,Z247⟩,⟨Z1019,Z4919,(R (R Z7677 u64 64) u88 88),Z1019⟩,⟨Z1770,Z5457,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z479,(R Z4084 u100 100),(R Z7116 u88 88),Z479⟩,⟨(R Z1223 u56 56),Z5066,Z7777,(R Z1223 u56 56)⟩,⟨Z1973,(R Z5617 u103 103),Z1973,Z1973⟩,⟨Z2742,Z6576,Z2742,Z2742⟩⟩,⟨⟨Z579,(R (R Z4251 u63 63) u127 127),Z7323,Z579⟩,⟨Z1414,Z5193,Z1414,Z1414⟩,⟨Z2210,Z5800,Z2210,Z2210⟩,⟨Z2999,(R Z6734 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R Z7571 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5314,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z6074,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3491,(R (R Z6824 u68 68) u88 88),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z6829 u68 68),(R u65 Z19 65)⟩,⟨Z894,(R (R Z4550 u63 63) u127 127),Z7582,Z894⟩,⟨(R u93 Z1527 93),Z5321,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6088,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z281,Z3722,(R Z6959 u88 88),Z281⟩,⟨(R (R Z1038 u68 68) u88 88),Z4926,(R Z7685 u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1811,(R Z5468 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2519 113),Z6408,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z491,Z4094,Z7126,Z491⟩,⟨(R u93 Z1287 93),Z5075,Z7784,(R u93 Z1287 93)⟩,⟨Z1984,(R Z5627 u103 103),Z1984,Z1984⟩,⟨(R u120 Z2763 120),Z6588,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4276 u100 100),(R Z7341 u88 88),(R u16 Z584 16)⟩,⟨Z1419,(R (R Z5207 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2217,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2217,Z2217⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6739 u68 68),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R Z6846 u68 68),(R u1 Z36 1)⟩,⟨Z936,(R Z4591 u103 103),Z7618,Z936⟩,⟨(R u29 Z1567 29),Z5345,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2339 45),(R Z6167 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3774,(R Z7000 u64 64),(R u8 Z310 8)⟩,⟨Z1111,Z4953,Z7710,Z1111⟩,⟨Z1829,(R (R Z5520 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R Z6458 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z511,Z4132,Z7152,Z511⟩,⟨Z1336,(R Z5117 u100 100),Z7809,Z1336⟩,⟨(R u120 Z2070 120),Z5675,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2810 u56 56),Z6632,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4352,Z7372,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1441,Z5229,Z1441,Z1441⟩,⟨Z2239,(R Z5956 u68 68),Z2239,Z2239⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6759 u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R (R Z6862 u64 64) u68 68),Z88⟩,⟨Z984,Z4666,(R Z7644 u88 88),Z984⟩,⟨(R Z1655 u80 80),(R Z5376 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2397 45),(R Z6245 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3863,(R Z7035 u64 64),(R u8 Z360 8)⟩,⟨Z1148,Z4991,Z7738,Z1148⟩,⟨(R u109 Z1906 109),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),Z6500,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z550,Z4172,(R Z7214 u64 64),Z550⟩,⟨Z1368,Z5142,(R Z7841 u64 64),Z1368⟩,⟨Z2158,Z5733,Z2158,Z2158⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6680,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z768,Z4427,Z7498,Z768⟩,⟨(R u29 Z1473 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2255,(R Z5992 u68 68),Z2255,Z2255⟩,⟨Z3206,(R (R Z6794 u68 68) u88 88),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3674,(R (R Z6883 u64 64) u68 68),(R u8 Z158 8)⟩,⟨Z1001,Z4904,(R Z7664 u88 88),Z1001⟩,⟨Z1735,Z5425,Z1735,Z1735⟩,⟨(R Z2486 u80 80),(R Z6356 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z4055,Z7101,(R u65 Z434 65)⟩,⟨(R Z1198 u88 88),(R (R Z5041 u63 63) u127 127),(R Z7762 u64 64),(R Z1198 u88 88)⟩,⟨Z1957,(R (R Z5597 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u120 Z2661 120),Z6548,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z568,(R Z4216 u100 100),Z7267,Z568⟩,⟨Z1395,(R Z5167 u103 103),Z1395,Z1395⟩,⟨Z2183,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2183,Z2183⟩,⟨(R u60 Z2962 60),(R (R Z6719 u68 68) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4511 u63 63) u127 127),Z7546,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6026 u64 64) u68 68),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3357,(R Z6811 u68 68),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R Z6833 u68 68),(R u65 Z23 65)⟩,⟨Z920,(R Z4555 u100 100),Z7594,Z920⟩,⟨(R u93 Z1531 93),Z5329,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),(R Z6122 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,Z3737,(R Z6972 u88 88),Z291⟩,⟨(R u29 Z1044 29),Z4935,Z7689,(R u29 Z1044 29)⟩,⟨(R Z1815 u100 100),Z5476,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2524 49),Z6424,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z498,Z4102,Z7131,Z498⟩,⟨Z1304,Z5081,Z7794,Z1304⟩,⟨Z2030,(R (R Z5637 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u120 Z2771 120),(R Z6600 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z595,(R (R Z4310 u63 63) u127 127),Z7346,Z595⟩,⟨(R u60 Z1423 60),(R Z5212 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2221,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2221,Z2221⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6743 u68 68),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z6850 u68 68),(R u1 Z41 1)⟩,⟨Z960,Z4604,Z7630,Z960⟩,⟨(R u93 Z1590 93),Z5352,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6180,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3811,(R Z7008 u64 64),(R Z347 u72 72)⟩,⟨Z1121,Z4967,Z7716,Z1121⟩,⟨Z1833,(R (R Z5531 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z6468 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,Z4144,Z7158,Z522⟩,⟨Z1346,(R (R Z5126 u63 63) u127 127),(R Z7816 u64 64),Z1346⟩,⟨(R u109 Z2110 109),Z5700,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2867 120),Z6644,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4367 u63 63) u127 127),Z7378,(R u16 Z682 16)⟩,⟨Z1447,Z5236,Z1447,Z1447⟩,⟨Z2243,(R Z5964 u68 68),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6767 u68 68) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R Z6867 u68 68),(R u1 Z100 1)⟩,⟨Z989,(R (R Z4672 u63 63) u127 127),(R Z7650 u88 88),Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5385,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6256,Z2435,Z2435⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3873,Z7061,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1158,Z5007,Z7742,Z1158⟩,⟨Z1936,(R Z5561 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2604 113),Z6516,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z556,(R (R Z4187 u63 63) u127 127),(R Z7235 u88 88),Z556⟩,⟨Z1381,(R Z5148 u100 100),(R Z7852 u64 64),Z1381⟩,⟨Z2164,(R (R Z5742 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u49 Z2895 49),(R Z6700 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z774 u80 80),Z4444,(R Z7503 u88 88),(R Z774 u80 80)⟩,⟨(R u29 Z1481 29),Z5263,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u60 Z2259 60),(R Z6000 u68 68),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3304 120),(R Z6798 u68 68),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z165,Z3682,Z6891,Z165⟩,⟨Z1005,Z4909,(R Z7668 u88 88),Z1005⟩,⟨Z1756,(R Z5433 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6376,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4064,(R Z7107 u88 88),(R u65 Z447 65)⟩,⟨Z1203,(R (R Z5056 u63 63) u127 127),Z7770,Z1203⟩,⟨Z1963,Z5603,Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6560,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z572 16),Z4227,Z7275,(R u16 Z572 16)⟩,⟨Z1407,Z5176,Z1407,Z1407⟩,⟨Z2187,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2187,Z2187⟩,⟨Z2991,(R Z6723 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4519,Z7554,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1498 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6052,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3439,(R (R Z6817 u64 64) u68 68),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R (R Z6838 u64 64) u68 68),(R u65 Z27 65)⟩,⟨Z924,(R Z4564 u100 100),Z7607,Z924⟩,⟨(R u93 Z1535 93),Z5333,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),Z6131,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3758,(R Z6976 u88 88),(R Z295 u72 72)⟩,⟨(R u93 Z1082 93),Z4940,(R Z7696 u64 64),(R u93 Z1082 93)⟩,⟨Z1821,Z5494,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6432,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z502,Z4116,Z7139,Z502⟩,⟨Z1322,Z5096,Z7798,Z1322⟩,⟨Z2035,(R (R Z5652 u63 63) u127 127),Z2035,Z2035⟩,⟨(R u120 Z2775 120),Z6608,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4327,Z7354,(R (R Z613 u68 68) u80 80)⟩,⟨Z1427,Z5217,Z1427,Z1427⟩,⟨Z2225,(R (R Z5852 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u60 Z3056 60),(R Z6748 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R Z6854 u68 68),(R u1 Z45 1)⟩,⟨Z969,(R Z4627 u103 103),(R Z7635 u88 88),Z969⟩,⟨Z1606,(R (R Z5362 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z6204,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3823,Z7014,(R (R Z351 u72 72) u103 103)⟩,⟨Z1139,Z4977,(R Z7722 u64 64),Z1139⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z6476 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z541,(R Z4152 u100 100),(R Z7171 u64 64),Z541⟩,⟨Z1353,Z5132,Z7821,Z1353⟩,⟨(R u109 Z2122 109),(R Z5712 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2872 120),Z6656,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4378,Z7386,(R Z718 u80 80)⟩,⟨Z1456,Z5241,Z1456,Z1456⟩,⟨Z2247,(R Z5976 u68 68),Z2247,Z2247⟩,⟨Z3158,(R Z6771 u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z6872 u68 68),(R u1 Z104 1)⟩,⟨Z993,Z4703,(R Z7654 u88 88),Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5398,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,Z6272,Z2472,Z2472⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3877,(R Z7083 u88 88),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1170,(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z7747 u64 64),Z1170⟩,⟨Z1946,Z5572,Z1946,Z1946⟩,⟨(R u113 Z2614 113),(R Z6532 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z560,Z4202,(R Z7247 u64 64),Z560⟩,⟨Z1385,(R Z5155 u100 100),Z1385,Z1385⟩,⟨Z2174,(R (R Z5753 u100 100) u103 103),Z2174,Z2174⟩,⟨(R u113 Z2933 113),(R Z6708 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z780 16),Z4464,(R Z7509 u88 88),(R u16 Z780 16)⟩,⟨(R u93 Z1486 93),Z5279,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2272,(R Z6008 u68 68),Z2272,Z2272⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6803 u68 68),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3708,Z6895,(R u65 Z232 65)⟩,⟨Z1009,Z4914,(R (R Z7672 u64 64) u88 88),Z1009⟩,⟨(R Z1762 u100 100),Z5449,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z4078,(R Z7111 u88 88),Z472⟩,⟨(R u8 Z1213 8),Z5062,Z7774,(R u8 Z1213 8)⟩,⟨Z1969,(R Z5612 u100 100),Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z6568 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4247,(R Z7286 u64 64),(R u16 Z576 16)⟩,⟨Z1411,Z5185,Z1411,Z1411⟩,⟨Z2198,(R Z5794 u103 103),Z2198,Z2198⟩,⟨(R Z2996 u124 124),(R Z6728 u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4527,(R Z7567 u88 88),(R u16 Z796 16)⟩,⟨(R u29 Z1502 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6064,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3464,(R (R Z6821 u68 68) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R Z6842 u68 68),(R u65 Z31 65)⟩,⟨Z931,(R Z4584 u100 100),Z7612,Z931⟩,⟨(R u29 Z1555 29),Z5340,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z6140,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3763,Z6984,(R Z299 u72 72)⟩,⟨Z1096,Z4946,Z7703,Z1096⟩,⟨Z1825,(R (R Z5508 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z6448 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z507,Z4124,Z7147,Z507⟩,⟨Z1329,Z5109,Z7803,Z1329⟩,⟨(R u8 Z2043 8),(R (R Z5662 u63 63) u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2780,Z6620,Z2780,Z2780⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4334,Z7362,(R (R Z617 u68 68) u80 80)⟩,⟨(R u60 Z1431 60),Z5224,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2235,(R (R Z5868 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u60 Z3066 60),(R Z6755 u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z6858 u68 68),(R u65 Z69 65)⟩,⟨Z980,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7640 u88 88),Z980⟩,⟨Z1639,Z5371,Z1639,Z1639⟩,⟨(R u45 Z2383 45),Z6220,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3854,Z7022,(R u8 Z356 8)⟩,⟨(R Z1144 u88 88),Z4982,Z7733,(R Z1144 u88 88)⟩,⟨Z1843,(R Z5544 u100 100),Z1843,Z1843⟩,⟨(R u49 Z2586 49),(R (R Z6489 u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z545,(R Z4159 u103 103),Z7180,Z545⟩,⟨Z1357,(R Z5138 u100 100),(R Z7832 u64 64),Z1357⟩,⟨Z2150,(R (R Z5724 u63 63) u127 127),Z2150,Z2150⟩,⟨(R u120 Z2880 120),Z6668,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z722,(R (R Z4418 u63 63) u127 127),Z7492,Z722⟩,⟨(R Z1463 u124 124),Z5247,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2251,(R (R Z5984 u68 68) u88 88),Z2251,Z2251⟩,⟨(R Z3182 u64 64),(R Z6776 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R (R Z6877 u64 64) u68 68),(R u65 Z128 65)⟩,⟨Z997,(R (R Z4708 u63 63) u127 127),(R Z7660 u88 88),Z997⟩,⟨Z1712,(R (R Z5411 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2482,(R Z6292 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u8 Z372 8),Z3946,(R Z7094 u64 64),(R u8 Z372 8)⟩,⟨Z1193,(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z7753 u64 64),Z1193⟩,⟨Z1950,(R (R Z5586 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2626,Z6540,Z2626,Z2626⟩⟩,⟨⟨Z564,Z4210,Z7257,Z564⟩,⟨Z1391,Z5159,Z1391,Z1391⟩,⟨Z2178,(R (R Z5763 u100 100) u103 103),Z2178,Z2178⟩,⟨Z2946,(R Z6714 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),Z4470,Z7517,(R u16 Z784 16)⟩,⟨(R u93 Z1490 93),(R Z5285 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2290 u100 100),(R Z6016 u68 68),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3339,(R Z6807 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3716,(R Z6916 u64 64),(R u8 Z261 8)⟩,⟨Z1024,(R (R Z4920 u63 63) u127 127),(R Z7679 u88 88),Z1024⟩,⟨Z1787,Z5459,Z1787,Z1787⟩,⟨(R u113 Z2515 113),(R Z6398 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z4087,(R (R Z7117 u64 64) u88 88),Z483⟩,⟨Z1254,Z5067,Z7778,Z1254⟩,⟨Z1974,Z5618,Z1974,Z1974⟩,⟨Z2754,Z6578,Z2754,Z2754⟩⟩,⟨⟨Z580,(R (R Z4252 u63 63) u127 127),(R Z7332 u88 88),Z580⟩,⟨Z1415,Z5194,Z1415,Z1415⟩,⟨Z2211,(R (R Z5801 u63 63) u127 127),Z2211,Z2211⟩,⟨(R u60 Z3007 60),(R Z6735 u68 68),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R Z7572 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5316,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z6076,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3493,(R (R Z6825 u68 68) u88 88),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z6830 u68 68),(R u65 Z20 65)⟩,⟨Z904,(R (R Z4551 u63 63) u127 127),Z7586,Z904⟩,⟨(R u93 Z1528 93),Z5322,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6092,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z282,Z3724,Z6965,Z282⟩,⟨(R Z1039 u68 68),(R Z4929 u103 103),(R (R Z7686 u64 64) u88 88),(R Z1039 u68 68)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5472 u63 63) u100 100) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2521 113),Z6412,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z492,Z4095,Z7128,Z492⟩,⟨(R u93 Z1292 93),Z5077,Z7785,(R u93 Z1292 93)⟩,⟨Z1987,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1987,Z1987⟩,⟨(R u120 Z2764 120),Z6592,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z585,Z4294,(R (R Z7342 u64 64) u88 88),Z585⟩,⟨(R u60 Z1420 60),Z5208,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2218,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2218,Z2218⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6740 u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R (R Z6847 u64 64) u68 68),(R u1 Z37 1)⟩,⟨Z941,(R Z4592 u103 103),Z7620,Z941⟩,⟨(R u93 Z1580 93),Z5347,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),(R Z6168 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z320,Z3793,Z7001,Z320⟩,⟨Z1114,Z4959,(R Z7711 u64 64),Z1114⟩,⟨Z1830,(R Z5522 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z6460 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z4134,Z7153,Z512⟩,⟨Z1337,Z5118,(R Z7811 u64 64),Z1337⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5679 u63 63) u127 127),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u120 Z2817 120),Z6634,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4362,Z7374,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,Z5230,Z1442,Z1442⟩,⟨Z2240,(R Z5958 u68 68),Z2240,Z2240⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6761 u68 68),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R Z6863 u68 68),(R u1 Z90 1)⟩,⟨Z985,Z4667,(R Z7645 u88 88),Z985⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5377 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2409 109),(R Z6247 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3864,(R Z7036 u64 64),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1149,Z4997,Z7739,Z1149⟩,⟨(R Z1920 u103 103),Z5554,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),Z6504,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,Z4183,(R Z7227 u88 88),Z551⟩,⟨Z1369,Z5143,(R Z7842 u64 64),Z1369⟩,⟨Z2159,Z5736,Z2159,Z2159⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6688 u64 64),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4435,(R Z7500 u64 64),(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),Z5259,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2256 60),(R Z5994 u68 68),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3207,(R Z6795 u68 68),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3675,Z6887,(R u8 Z159 8)⟩,⟨Z1002,Z4905,(R Z7665 u88 88),Z1002⟩,⟨Z1736,Z5426,Z1736,Z1736⟩,⟨(R Z2487 u80 80),Z6360,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,Z7103,(R u65 Z440 65)⟩,⟨(R Z1199 u88 88),(R (R Z5046 u63 63) u127 127),(R Z7767 u64 64),(R Z1199 u88 88)⟩,⟨Z1960,Z5599,Z1960,Z1960⟩,⟨(R u120 Z2667 120),Z6550,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z569,Z4219,Z7269,Z569⟩,⟨Z1396,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1396,Z1396⟩,⟨Z2184,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2184,Z2184⟩,⟨Z2965,(R Z6720 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4512 u63 63) u127 127),Z7547,(R u16 Z789 16)⟩,⟨(R u93 Z1495 93),Z5292,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,(R Z6812 u68 68),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3515,(R Z6835 u68 68),(R u65 Z24 65)⟩,⟨Z921,(R Z4556 u100 100),Z7597,Z921⟩,⟨(R u93 Z1532 93),(R Z5330 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),(R Z6124 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z292,Z3738,(R Z6973 u88 88),Z292⟩,⟨(R u93 Z1070 93),(R (R Z4936 u63 63) u127 127),Z7690,(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),(R (R Z5480 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z6426,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z499,Z4104,Z7132,Z499⟩,⟨Z1307,Z5083,(R Z7795 u64 64),Z1307⟩,⟨Z2031,(R (R Z5642 u63 63) u127 127),Z2031,Z2031⟩,⟨(R u120 Z2772 120),Z6602,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z601,(R (R Z4312 u63 63) u127 127),Z7351,Z601⟩,⟨Z1424,Z5213,Z1424,Z1424⟩,⟨Z2222,(R (R Z5842 u63 63) u127 127),Z2222,Z2222⟩,⟨(R Z3051 u127 127),(R Z6745 u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R Z6851 u68 68),(R u1 Z42 1)⟩,⟨Z962,Z4615,(R Z7631 u64 64),Z962⟩,⟨(R u93 Z1591 93),(R Z5353 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),(R Z6188 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3813,Z7009,(R (R Z348 u72 72) u103 103)⟩,⟨Z1127,Z4968,(R Z7717 u64 64),Z1127⟩,⟨Z1834,Z5533,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z6470 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z531,Z4146,Z7161,Z531⟩,⟨Z1347,Z5127,(R Z7817 u64 64),Z1347⟩,⟨(R u109 Z2115 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2868 120),Z6648,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z696,(R (R Z4368 u63 63) u127 127),Z7381,Z696⟩,⟨Z1450,Z5238,Z1450,Z1450⟩,⟨Z2244,(R Z5966 u68 68),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6768 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R (R Z6868 u64 64) u68 68),(R u1 Z101 1)⟩,⟨Z990,(R (R Z4691 u63 63) u127 127),(R (R Z7651 u64 64) u88 88),Z990⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5389 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2456 u64 64),Z6260,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u8 Z365 8),Z3874,Z7066,(R u8 Z365 8)⟩,⟨Z1161,(R (R Z5011 u63 63) u127 127),Z7743,Z1161⟩,⟨Z1937,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z6520,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z557,(R (R Z4188 u63 63) u127 127),(R (R Z7237 u64 64) u88 88),Z557⟩,⟨Z1382,(R Z5150 u100 100),Z1382,Z1382⟩,⟨Z2166,Z5745,Z2166,Z2166⟩,⟨(R u113 Z2921 113),Z6701,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,Z4450,(R Z7504 u88 88),Z776⟩,⟨(R u29 Z1483 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2261 60),(R Z6002 u68 68),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u120 Z3305 120),(R Z6799 u68 68),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3684,Z6892,(R u65 Z221 65)⟩,⟨Z1006,Z4910,(R Z7669 u88 88),Z1006⟩,⟨(R Z1759 u100 100),Z5436,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z455,Z4066,(R Z7108 u88 88),Z455⟩,⟨(R u8 Z1204 8),Z5057,Z7771,(R u8 Z1204 8)⟩,⟨Z1966,Z5606,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6562,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z573,Z4228,(R Z7277 u64 64),Z573⟩,⟨Z1408,(R (R Z5177 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2188,(R Z5789 u103 103),Z2188,Z2188⟩,⟨(R Z2993 u124 124),(R Z6724 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4520,(R Z7556 u64 64),(R u16 Z793 16)⟩,⟨(R u93 Z1499 93),Z5298,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),(R Z6054 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3458,(R (R Z6818 u68 68) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R Z6839 u68 68),(R u65 Z28 65)⟩,⟨Z926,(R Z4568 u100 100),Z7608,Z926⟩,⟨(R u93 Z1536 93),Z5334,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z6132,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3759,(R Z6977 u88 88),(R Z296 u72 72)⟩,⟨(R u93 Z1083 93),Z4941,Z7697,(R u93 Z1083 93)⟩,⟨Z1822,(R (R Z5498 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z6436,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z503,(R (R Z4118 u63 63) u127 127),Z7143,Z503⟩,⟨Z1323,Z5097,Z7800,Z1323⟩,⟨(R u8 Z2037 8),Z5656,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2776 120),Z6610,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4328,Z7357,(R Z614 u80 80)⟩,⟨(R u60 Z1428 60),(R (R Z5221 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2229,Z5855,Z2229,Z2229⟩,⟨(R u60 Z3060 60),(R (R Z6752 u68 68) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R (R Z6855 u64 64) u68 68),(R u65 Z66 65)⟩,⟨Z970,(R Z4631 u103 103),(R Z7636 u88 88),Z970⟩,⟨(R u16 Z1620 16),Z5364,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u109 Z2364 109),Z6208,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3824,(R Z7015 u64 64),(R Z352 u103 103)⟩,⟨Z1140,(R (R Z4978 u63 63) u127 127),Z7730,Z1140⟩,⟨Z1838,(R (R Z5541 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R Z6480 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z542,Z4154,(R Z7172 u64 64),Z542⟩,⟨Z1354,Z5133,(R Z7822 u64 64),Z1354⟩,⟨(R u109 Z2128 109),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2874 120),Z6660,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4392 u103 103),(R Z7387 u64 64),(R Z719 u80 80)⟩,⟨Z1460,Z5242,Z1460,Z1460⟩,⟨(R u60 Z2248 60),(R Z5978 u68 68),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3179 u64 64),(R Z6772 u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R (R Z6873 u64 64) u68 68),(R u65 Z125 65)⟩,⟨Z994,Z4704,(R Z7657 u88 88),Z994⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5401,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2473,Z6274,Z2473,Z2473⟩⟩,⟨⟨(R u8 Z369 8),Z3878,Z7086,(R u8 Z369 8)⟩,⟨Z1186,(R Z5021 u103 103),Z7748,Z1186⟩,⟨Z1947,(R (R Z5576 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u113 Z2615 113),Z6534,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z561,Z4203,Z7248,Z561⟩,⟨Z1388,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1388,Z1388⟩,⟨Z2175,(R Z5754 u100 100),Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R Z6711 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4466 u63 63) u127 127),(R Z7510 u88 88),(R u16 Z781 16)⟩,⟨(R u93 Z1487 93),Z5280,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2275,(R Z6010 u68 68),Z2275,Z2275⟩,⟨Z3318,(R Z6804 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3710,Z6896,(R u65 Z233 65)⟩,⟨Z1015,Z4915,(R Z7673 u88 88),Z1015⟩,⟨Z1763,(R (R Z5453 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2512 113),Z6388,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z4080,(R Z7112 u88 88),Z475⟩,⟨(R u8 Z1215 8),Z5064,(R Z7775 u64 64),(R u8 Z1215 8)⟩,⟨Z1971,(R Z5615 u100 100),Z1971,Z1971⟩,⟨(R u113 Z2726 113),Z6570,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4248,(R Z7291 u64 64),(R u16 Z577 16)⟩,⟨Z1412,(R (R Z5186 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2199,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2199,Z2199⟩,⟨Z2997,(R Z6729 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4532,(R Z7569 u88 88),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1504 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z6068,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,(R (R Z6822 u68 68) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,(R Z6843 u68 68),(R u65 Z32 65)⟩,⟨Z932,(R (R (R Z4586 u63 63) u100 100) u127 127),Z7613,Z932⟩,⟨(R u29 Z1556 29),Z5341,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),Z6146,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z300,Z3765,Z6987,Z300⟩,⟨Z1102,Z4947,(R Z7704 u64 64),Z1102⟩,⟨Z1826,(R Z5511 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R Z6452 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z508,Z4126,Z7149,Z508⟩,⟨Z1330,Z5110,Z7805,Z1330⟩,⟨(R u8 Z2045 8),(R Z5666 u100 100),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2785,Z6624,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4336,Z7368,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1432 60),Z5226,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2236,(R Z5906 u88 88),Z2236,Z2236⟩,⟨(R u60 Z3067 60),(R Z6756 u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z6859 u68 68),(R u65 Z70 65)⟩,⟨Z981,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7641 u88 88),Z981⟩,⟨Z1645,(R (R Z5372 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u45 Z2384 45),Z6224,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3858,(R Z7026 u64 64),(R u8 Z357 8)⟩,⟨(R Z1145 u88 88),(R Z4983 u103 103),Z7734,(R Z1145 u88 88)⟩,⟨Z1871,(R Z5545 u100 100),Z1871,Z1871⟩,⟨(R u49 Z2587 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z546,(R Z4160 u103 103),Z7181,Z546⟩,⟨Z1358,Z5139,Z7834,Z1358⟩,⟨Z2151,(R Z5727 u103 103),Z2151,Z2151⟩,⟨(R u120 Z2883 120),(R Z6672 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z724,(R (R Z4419 u63 63) u127 127),Z7494,Z724⟩,⟨(R Z1464 u124 124),Z5249,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 Z2252 60),(R Z5986 u68 68),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3183,(R Z6777 u68 68),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3658,(R Z6879 u68 68),(R u65 Z129 65)⟩,⟨Z998,(R (R Z4730 u63 63) u127 127),(R Z7661 u88 88),Z998⟩,⟨Z1723,(R (R Z5417 u63 63) u127 127),Z1723,Z1723⟩,⟨(R Z2483 u80 80),Z6350,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4051,(R Z7095 u88 88),(R u16 (R u8 Z373 8) 16)⟩,⟨(R Z1195 u88 88),Z5036,Z7754,(R Z1195 u88 88)⟩,⟨Z1951,Z5587,Z1951,Z1951⟩,⟨Z2628,Z6542,Z2628,Z2628⟩⟩,⟨⟨Z565,Z4211,Z7259,Z565⟩,⟨Z1392,Z5160,Z1392,Z1392⟩,⟨Z2179,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2179,Z2179⟩,⟨(R u60 Z2947 60),(R Z6715 u68 68),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4476 u100 100),Z7533,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1491 93),(R Z5286 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2291 u124 124),(R Z6020 u68 68),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3341,(R Z6808 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3718,(R Z6947 u88 88),(R u8 Z262 8)⟩,⟨Z1030,Z4921,(R Z7680 u88 88),Z1030⟩,⟨Z1788,(R (R Z5463 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2516 113),(R Z6400 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z486,Z4088,Z7120,Z486⟩,⟨(R u29 Z1255 29),Z5068,Z7780,(R u29 Z1255 29)⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨(R Z2755 u56 56),Z6580,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z581,Z4254,(R Z7334 u88 88),Z581⟩,⟨Z1416,Z5197,Z1416,Z1416⟩,⟨Z2212,(R (R Z5806 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u60 Z3009 60),(R (R Z6736 u68 68) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4546,(R Z7575 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5317 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6080,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3495,(R (R Z6826 u68 68) u88 88),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z6831 u68 68),(R u65 Z21 65)⟩,⟨Z906,(R (R Z4552 u63 63) u127 127),Z7588,Z906⟩,⟨(R u93 Z1529 93),(R (R Z5326 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6096,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z283,Z3733,Z6966,Z283⟩,⟨(R (R Z1040 u68 68) u88 88),Z4931,(R (R Z7687 u64 64) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5474,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2522,Z6416,Z2522,Z2522⟩⟩,⟨⟨Z496,Z4096,Z7129,Z496⟩,⟨(R u93 Z1293 93),(R Z5078 u100 100),(R Z7786 u64 64),(R u93 Z1293 93)⟩,⟨Z1996,Z5633,Z1996,Z1996⟩,⟨Z2769,Z6596,Z2769,Z2769⟩⟩,⟨⟨Z589,Z4306,Z7344,Z589⟩,⟨Z1421,Z5209,Z1421,Z1421⟩,⟨Z2219,(R Z5830 u103 103),Z2219,Z2219⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6741 u68 68),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z6848 u68 68),(R u1 Z38 1)⟩,⟨Z957,Z4595,(R Z7622 u64 64),Z957⟩,⟨(R u93 Z1581 93),Z5350,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z6170,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z340,Z3794,Z7002,Z340⟩,⟨Z1116,(R (R Z4965 u63 63) u127 127),Z7712,Z1116⟩,⟨Z1831,(R Z5524 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R Z6462 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z518,Z4136,Z7154,Z518⟩,⟨Z1344,Z5122,Z7813,Z1344⟩,⟨Z2083,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2083,Z2083⟩,⟨(R u120 Z2820 120),Z6636,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4363,Z7375,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1444,Z5233,Z1444,Z1444⟩,⟨Z2241,(R Z5960 u68 68),Z2241,Z2241⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6763 u64 64) u68 68),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R Z6864 u68 68),(R u1 Z91 1)⟩,⟨Z986,Z4668,(R Z7646 u88 88),Z986⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5380 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2412 109),(R Z6248 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3866,(R Z7056 u88 88),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1154,(R (R Z5001 u63 63) u127 127),(R Z7740 u64 64),Z1154⟩,⟨Z1924,(R Z5559 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z6508,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z554,Z4184,(R Z7229 u88 88),Z554⟩,⟨Z1370,Z5146,Z7849,Z1370⟩,⟨Z2160,(R (R Z5737 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6692,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4439 u103 103),(R Z7501 u88 88),(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5260 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2257,(R Z5996 u68 68),Z2257,Z2257⟩,⟨Z3208,(R Z6796 u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3677,Z6888,(R u8 Z160 8)⟩,⟨Z1003,Z4906,(R (R Z7666 u64 64) u88 88),Z1003⟩,⟨Z1737,(R (R Z5430 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6364,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4058,Z7105,(R u65 Z441 65)⟩,⟨Z1200,Z5049,(R Z7768 u64 64),Z1200⟩,⟨Z1961,(R Z5600 u103 103),Z1961,Z1961⟩,⟨(R (R Z2678 u100 100) u124 124),Z6552,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4220,(R Z7271 u64 64),(R u16 Z570 16)⟩,⟨Z1402,Z5172,Z1402,Z1402⟩,⟨Z2185,(R Z5781 u100 100),Z2185,Z2185⟩,⟨Z2978,(R Z6721 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z790 16),(R Z4516 u100 100),Z7550,(R u16 Z790 16)⟩,⟨(R u93 Z1496 93),Z5293,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,(R Z6813 u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R Z6836 u68 68),(R u65 Z25 65)⟩,⟨Z922,(R (R Z4559 u100 100) u103 103),Z7599,Z922⟩,⟨(R u93 Z1533 93),Z5331,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z6128,Z2329,Z2329⟩⟩,⟨⟨Z293,Z3739,(R Z6974 u88 88),Z293⟩,⟨(R u93 Z1076 93),Z4938,Z7691,(R u93 Z1076 93)⟩,⟨Z1819,(R Z5483 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6428,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z500,Z4114,Z7137,Z500⟩,⟨Z1315,(R (R Z5087 u63 63) u127 127),(R Z7796 u64 64),Z1315⟩,⟨Z2032,Z5645,Z2032,Z2032⟩,⟨(R u120 Z2773 120),Z6604,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z607,Z4314,(R Z7352 u64 64),Z607⟩,⟨Z1425,Z5215,Z1425,Z1425⟩,⟨Z2223,Z5845,Z2223,Z2223⟩,⟨(R u60 Z3054 60),(R Z6746 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R Z6852 u68 68),(R u1 Z43 1)⟩,⟨Z967,(R (R Z4619 u63 63) u127 127),(R Z7633 u88 88),Z967⟩,⟨(R u93 Z1593 93),Z5357,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2361 109),Z6192,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3816,Z7010,(R (R Z349 u72 72) u103 103)⟩,⟨Z1131,(R Z4971 u103 103),Z7720,Z1131⟩,⟨Z1835,(R Z5534 u103 103),Z1835,Z1835⟩,⟨Z2574,(R Z6472 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z536,Z4148,Z7168,Z536⟩,⟨Z1348,(R Z5128 u100 100),Z7818,Z1348⟩,⟨(R u109 Z2116 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2869 120),(R Z6652 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z714,Z4370,(R Z7382 u64 64),Z714⟩,⟨Z1451,(R Z5239 u103 103),Z1451,Z1451⟩,⟨(R u60 Z2245 60),(R Z5968 u68 68),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6769 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R Z6869 u68 68),(R u1 Z102 1)⟩,⟨Z991,(R (R Z4692 u63 63) u127 127),(R Z7652 u88 88),Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,Z6264,Z2466,Z2466⟩⟩,⟨⟨(R u8 Z366 8),Z3875,(R Z7067 u64 64),(R u8 Z366 8)⟩,⟨Z1167,(R Z5014 u100 100),Z7745,Z1167⟩,⟨Z1943,Z5567,Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z6524,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z558,Z4190,Z7240,Z558⟩,⟨Z1383,(R Z5151 u100 100),Z1383,Z1383⟩,⟨Z2170,(R (R Z5746 u63 63) u127 127),Z2170,Z2170⟩,⟨(R u113 Z2927 113),Z6703,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z778 16),Z4451,(R Z7505 u88 88),(R u16 Z778 16)⟩,⟨(R u93 Z1484 93),(R Z5272 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2262 60),(R Z6004 u68 68),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3306,(R Z6800 u68 68),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3691,Z6893,(R u65 Z226 65)⟩,⟨Z1007,(R Z4911 u100 100),(R Z7670 u88 88),Z1007⟩,⟨(R Z1760 u100 100),Z5438,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2509 113),Z6380,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z459,Z4070,(R Z7109 u88 88),Z459⟩,⟨(R u8 Z1207 8),Z5058,Z7772,(R u8 Z1207 8)⟩,⟨Z1967,(R (R Z5607 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6564,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z574,Z4234,Z7278,Z574⟩,⟨Z1409,Z5178,Z1409,Z1409⟩,⟨Z2189,(R Z5790 u103 103),Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R Z6725 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4524 u103 103),Z7564,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1500,(R (R Z5302 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u45 Z2306 45),(R Z6056 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3462,(R (R Z6819 u68 68) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,(R Z6840 u68 68),(R u65 Z29 65)⟩,⟨Z927,(R Z4570 u100 100),Z7609,Z927⟩,⟨Z1553,Z5335,Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z6136,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3761,(R Z6979 u88 88),(R Z297 u72 72)⟩,⟨Z1091,(R Z4942 u100 100),Z7698,Z1091⟩,⟨Z1823,Z5501,Z1823,Z1823⟩,⟨(R u49 Z2531 49),Z6440,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z504,(R (R Z4119 u63 63) u127 127),Z7145,Z504⟩,⟨Z1327,(R (R Z5101 u63 63) u127 127),Z7801,Z1327⟩,⟨(R u8 Z2039 8),Z5658,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2778,Z6612,Z2778,Z2778⟩⟩,⟨⟨(R Z615 u68 68),(R Z4330 u100 100),Z7359,(R Z615 u68 68)⟩,⟨(R u60 Z1429 60),Z5222,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2230,(R (R Z5856 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u60 Z3061 60),(R Z6753 u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z6856 u68 68),(R u65 Z67 65)⟩,⟨Z972,(R Z4643 u103 103),(R Z7637 u88 88),Z972⟩,⟨(R u16 Z1623 16),Z5366,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2365 109),Z6212,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3825,Z7017,(R u8 Z354 8)⟩,⟨(R Z1142 u88 88),Z4979,(R Z7731 u64 64),(R Z1142 u88 88)⟩,⟨Z1839,(R Z5542 u100 100),Z1839,Z1839⟩,⟨(R u49 Z2578 49),(R Z6484 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z543,Z4155,(R Z7176 u88 88),Z543⟩,⟨Z1355,Z5136,Z7830,Z1355⟩,⟨Z2133,(R Z5717 u103 103),Z2133,Z2133⟩,⟨(R u120 Z2877 120),Z6662,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4402,(R Z7489 u88 88),(R Z720 u80 80)⟩,⟨(R Z1461 u124 124),Z5245,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2249,(R Z5980 u68 68),Z2249,Z2249⟩,⟨(R Z3180 u64 64),(R Z6773 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R Z6875 u68 68),(R u65 Z126 65)⟩,⟨Z995,(R (R Z4706 u63 63) u127 127),(R Z7658 u88 88),Z995⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5403,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,Z6280,Z2475,Z2475⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3879,Z7089,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1187,(R (R Z5028 u63 63) u127 127),Z7749,Z1187⟩,⟨Z1948,Z5579,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6536,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z562,Z4204,Z7249,Z562⟩,⟨Z1389,(R Z5157 u103 103),Z1389,Z1389⟩,⟨Z2176,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2176,Z2176⟩,⟨(R u113 Z2939 113),(R Z6712 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4467 u63 63) u127 127),(R (R Z7511 u64 64) u88 88),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1488 93),Z5283,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2281,(R Z6012 u68 68),Z2281,Z2281⟩,⟨Z3333,(R (R Z6805 u64 64) u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z244,Z3712,Z6897,Z244⟩,⟨Z1017,Z4916,(R Z7675 u88 88),Z1017⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,(R Z4083 u100 100),(R Z7115 u88 88),Z478⟩,⟨(R u8 Z1218 8),(R Z5065 u103 103),Z7776,(R u8 Z1218 8)⟩,⟨Z1972,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1972,Z1972⟩,⟨Z2734,Z6572,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4250 u63 63) u127 127),(R Z7320 u88 88),(R u16 Z578 16)⟩,⟨Z1413,(R (R Z5192 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2209,Z5796,Z2209,Z2209⟩,⟨(R Z2998 u124 124),(R (R Z6730 u64 64) u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R Z7570 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5313,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6072,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3489,(R (R Z6823 u68 68) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3564,(R Z6844 u68 68),(R u65 Z34 65)⟩,⟨Z933,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7614,Z933⟩,⟨(R u29 Z1564 29),(R Z5342 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),Z6148,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3767,Z6993,(R u8 Z308 8)⟩,⟨Z1107,(R (R Z4951 u63 63) u127 127),Z7706,Z1107⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨(R u113 Z2551 113),(R Z6454 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z509,Z4128,Z7150,Z509⟩,⟨Z1333,(R (R Z5114 u63 63) u127 127),Z7806,Z1333⟩,⟨(R u8 Z2048 8),(R Z5667 u100 100),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2787,(R Z6628 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4340 u103 103),(R Z7369 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1433 60),(R Z5227 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2237,Z5942,Z2237,Z2237⟩,⟨(R u60 Z3068 60),(R Z6757 u68 68),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z6860 u68 68),(R u65 Z71 65)⟩,⟨Z982,Z4652,(R (R Z7642 u64 64) u88 88),Z982⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5373 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2393 45),Z6228,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3860,Z7027,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1146,Z4986,Z7735,Z1146⟩,⟨(R u45 Z1873 45),(R Z5546 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z547,Z4163,Z7183,Z547⟩,⟨Z1359,(R Z5140 u103 103),(R Z7836 u64 64),Z1359⟩,⟨Z2156,(R Z5730 u103 103),Z2156,Z2156⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6676,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4420 u63 63) u127 127),Z7495,(R u16 Z729 16)⟩,⟨(R Z1465 u124 124),Z5251,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2253,(R Z5988 u68 68),Z2253,Z2253⟩,⟨Z3195,(R (R Z6778 u64 64) u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R Z6881 u68 68),(R u65 Z130 65)⟩,⟨Z999,(R (R Z4731 u63 63) u127 127),(R Z7662 u88 88),Z999⟩,⟨Z1733,Z5420,Z1733,Z1733⟩,⟨(R Z2484 u80 80),Z6352,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z406,Z4052,Z7099,Z406⟩,⟨(R Z1196 u88 88),Z5037,Z7757,(R Z1196 u88 88)⟩,⟨Z1954,Z5592,Z1954,Z1954⟩,⟨(R u60 Z2648 60),Z6544,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4212,Z7260,(R u16 Z566 16)⟩,⟨Z1393,Z5163,Z1393,Z1393⟩,⟨Z2180,(R Z5769 u100 100),Z2180,Z2180⟩,⟨(R u60 Z2958 60),(R Z6717 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4490,Z7535,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1492 93),(R Z5287 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6022 u68 68),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3351,(R Z6809 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3719,Z6948,(R u8 Z263 8)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4923,(R Z7683 u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1789,(R Z5464 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R Z6402 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z488,(R Z4091 u103 103),Z7121,Z488⟩,⟨(R u93 Z1281 93),(R (R Z5072 u63 63) u127 127),(R Z7781 u64 64),(R u93 Z1281 93)⟩,⟨Z1976,Z5623,Z1976,Z1976⟩,⟨(R Z2757 u56 56),Z6582,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4262,(R Z7336 u88 88),(R u16 Z582 16)⟩,⟨(R u60 Z1417 60),Z5199,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2213,(R (R Z5810 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3041,(R Z6737 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4547,(R Z7576 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),Z5318,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z6082,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,(R (R Z6827 u68 68) u88 88),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35345 ok35345)
