import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s22316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620667334684) (lf 57349) (lf 57349)) (node (lf 12282355879) (lf 8264961087021922041886) (lf 12282355879) (lf 12282355879)) (node (lf 7047028745) (lf 78074452492296) (lf 7047028745) (lf 7047028745)) (lf 139104127590573)) (node (node (lf 10268778631) (lf 13087801408) (lf 10268778631) (lf 10268778631)) (node (lf 1581231) (lf 963865983540903982) (lf 1581231) (lf 1581231)) (node (lf 62128917192783) (lf 9002686725987477143566) (lf 62128917192783) (lf 62128917192783)) (lf 1007731)) (node (node (lf 12013707411) (lf 94565516541968) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 123158187999296) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 108863999754296) (lf 1827037) (lf 1827037)) (lf 3260711)) (node (node (lf 3825410069) (lf 963853888913047576) (lf 3825410069) (lf 3825410069)) (node (lf 12819292319) (lf 10403037198) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 8560226106682844512324) (lf 1925315) (lf 1925315)) (lf 3309923))) (node (node (node (lf 7158066364012550996100) (lf 107212987547678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279761125512) (lf 86868935475230) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5302231115) (lf 134149546344456) (lf 5302231115) (lf 5302231115)) (lf 131407344877742)) (node (node (lf 15944059559947) (lf 13086916686) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864357) (lf 918833287546896436) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 8781541969884674048014) (lf 14430134419) (lf 14430134419)) (lf 17249042656)) (node (node (lf 99516071190675) (lf 13422362640) (lf 99516071190675) (lf 99516071190675)) (node (lf 1007659) (lf 1135019264605585484) (lf 1007659) (lf 1007659)) (node (lf 6510321749) (lf 114362497499206) (lf 6510321749) (lf 6510321749)) (lf 3391797)) (node (node (lf 1269907) (lf 8264916049926136627228) (lf 1269907) (lf 1269907)) (node (lf 1597507) (lf 16845946950) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 9003074085033454960744) (lf 15638241477) (lf 15638241477)) (lf 3375485))) (node (node (node (lf 13221601413) (lf 819750800632234030) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 8264961094718503436332) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 1153035862943596552) (lf 114912724082829) (lf 114912724082829)) (lf 16309182643)) (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 17181081620) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 47832447049751) (lf 16912449552) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 16912449614) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 17181769832) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 8265060165114212745244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026930679425286276) (lf 1130511269615927332) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577798375) (lf 123158389325840))) (node (node (node (lf 10134610055) (lf 100066497511478) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 1008900880974118956) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 129751768203276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 135805995245751)) (node (node (lf 783713206178758790) (lf 900803493189845008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 918839882737614912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712729) (lf 114360215797796) (lf 712729) (lf 712729)) (lf 3440925)) (node (node (lf 118209782210711) (lf 8264925054926368129048) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 10402988040) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 7674728341350577111096) (lf 140752589668572) (lf 140752589668572)) (lf 3490127)) (node (node (lf 1351717) (lf 7527046288075924013086) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1130531062973005892) (lf 57729259987013) (lf 57729259987013)) (lf 16040960235) (lf 89620399128600)))) (node (node (node (node (lf 1204357) (lf 107212853608476) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 900806792127774750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 1153002877594271752) (lf 128107132035271) (lf 128107132035271)) (lf 1067481769849749676)) (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (node (lf 3691421747) (lf 11677581358) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 108861181181966) (lf 53331750395921) (lf 53331750395921)) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 95663149137936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 13422411848) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 130854232637496) (lf 1810587) (lf 1810587)) (lf 3375405)) (node (node (lf 101715094462613) (lf 123155503644696) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047702584) (lf 16845537300) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1153049061109858372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (node (lf 7181017131) (lf 123155906297886) (lf 7181017131) (lf 7181017131)) (node (lf 1053954476615417994) (lf 7674674271766769500168) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856946257)) (node (node (lf 24740152582149) (lf 7516831811) (lf 24740152582149) (lf 24740152582149)) (node (lf 93091568025198314593337364) (lf 1008905279020630068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 1153051256509267982) (lf 5704818709) (lf 5704818709)) (lf 17248813248)) (node (node (lf 99516071190661) (lf 13690830864) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548459) (lf 117661435084876) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 135253218738246) (lf 6241820749) (lf 6241820749)) (lf 3424567)) (node (node (lf 10478164980977407000588) (lf 95667980976156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 680003) (lf 16846258284) (lf 680003) (lf 680003)) (lf 16443547845) (lf 3473789))) (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856059404) (lf 8265006130714777223212) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510062301381) (lf 9003074032256896827400) (lf 121510062301381) (lf 121510062301381)) (lf 8389566517)) (node (node (lf 918828892453707914) (lf 15033720928) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424645268) (lf 8265060179407863906358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 101165136543766) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326217)) (node (node (lf 118207768879251) (lf 85772107743256) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389140541) (lf 15033172052) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 17181802604) (lf 6376054863) (lf 6376054863)) (lf 3342661)) (node (node (lf 855771350710796430) (lf 1008892084881047580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217785703672605851654) (lf 1130537657895387172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911047) (lf 286736))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1008900882047959084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61029271330887) (lf 17181016076) (lf 61029271330887) (lf 61029271330887)) (lf 135805928128694)) (node (node (lf 95668115988614) (lf 10200743952) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515577) (lf 105558754050112) (lf 1515577) (lf 1515577)) (node (lf 5704851481) (lf 135250937036836) (lf 5704851481) (lf 5704851481)) (lf 3359007)) (node (node (lf 7896026205551489900690) (lf 8264961083723387158552) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980091037) (lf 1130511267736879112) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 9002947957855609290808) (lf 843877) (lf 843877)) (lf 3391835)) (node (node (lf 10773348927598900822020) (lf 9297933719155262193694) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047028807) (lf 1130537660177088582) (lf 7047028807) (lf 7047028807)) (lf 9224444023324234301610) (lf 734173611149213724)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (node (lf 1515685) (lf 918821192918990878) (lf 1515685) (lf 1515685)) (node (lf 114912455598217) (lf 90169080578056) (lf 114912455598217) (lf 114912455598217)) (lf 1957999)) (node (node (lf 9597722763) (lf 112155823800387) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 1008901981559586862) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 130851414065166) (lf 123709085556937) (lf 123709085556937)) (lf 14020088513050675216444)) (node (node (lf 46731190509587) (lf 918833285130780688) (lf 46731190509587) (lf 46731190509587)) (node (lf 864792845495992472) (lf 123158724870216) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 108864805060676) (lf 1826971) (lf 1826971)) (lf 3506477)) (node (node (lf 101165338640532) (lf 6346391615862070296604) (lf 101165338640532) (lf 101165338640532)) (node (lf 175926223028280) (lf 11141341222) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 1153049061244076102) (lf 7047258149) (lf 7047258149)) (lf 3375473))) (node (node (node (lf 2483200005) (lf 819749701120606252) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 95669054717996) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 8707745983091911983112) (lf 59928820162573) (lf 59928820162573)) (lf 1657386792662138960)) (node (node (lf 24740957888517) (lf 1597518) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702322573461) (lf 117659824472116) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 82473304375316) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 810733705035423890) (lf 638992) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 2056383) (lf 13691125836) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 130855843250256) (lf 6241755165) (lf 6241755165)) (lf 3522875)) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 16509747227) (lf 1728707) (lf 1728707)) (lf 7449944167) (lf 13086916643))) (node (node (node (lf 4764803079) (lf 864790095440904244) (lf 4764803079) (lf 4764803079)) (node (lf 12684992677) (lf 918828887218683948) (lf 12684992677) (lf 12684992677)) (node (lf 130306960629957) (lf 81373255860236) (lf 130306960629957) (lf 130306960629957)) (lf 139104664461493)) (node (node (lf 25840603766799) (lf 917571) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 1135007169977679926) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 130851950936086) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3408145)) (node (node (lf 100615582834823) (lf 9297870665461944008728) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094009373) (lf 1008923971792142422) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 135256305746036) (lf 15101321375) (lf 15101321375)) (lf 3375437)) (node (node (lf 8191210140077751713934) (lf 10469670940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789314) (lf 1130538757541249062) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9076870068535266164902) (lf 734172511369134104))) (node (node (node (lf 13745036271621) (lf 105564055699520) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745419407) (lf 138550008840236) (lf 11745419407) (lf 11745419407)) (node (lf 100949364581849158054887438) (lf 8560172032700990390284) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 974953)) (node (node (lf 44531361898505) (lf 774706000279355408) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543159) (lf 963875879145603136) (lf 4362543159) (lf 4362543159)) (node (lf 598041) (lf 114360350015526) (lf 598041) (lf 598041)) (lf 3490079)) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 1130531058946473992) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 8781713129760258621496) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 99517413499013) (lf 7895990176750040891422) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 1130538761970434152) (lf 57729796874309) (lf 57729796874309)) (lf 68727060930637) (lf 819744752848519196)))) (node (node (node (node (lf 1335435) (lf 819744752982736926) (lf 1335435) (lf 1335435)) (node (lf 1515657) (lf 963857187447881758) (lf 1515657) (lf 1515657)) (node (lf 936859236700815496) (lf 114358336749576) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856700463)) (node (node (lf 13624270987) (lf 13690830915) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 100067638165556) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734856) (lf 7674674275065304383502) (lf 123159329734856) (lf 123159329734856)) (lf 9445872513900345000124)) (node (node (lf 29139004465157) (lf 12214255632) (lf 29139004465157) (lf 29139004465157)) (node (lf 516147) (lf 1008918473160114252) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 130855037943876) (lf 2056395) (lf 2056395)) (lf 3457327)) (node (node (lf 237595) (lf 86871887822876) (lf 237595) (lf 237595)) (node (lf 12953559225) (lf 16845832248) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 9003056057440805912656) (lf 7852564517) (lf 7852564517)) (lf 3539315))) (node (node (node (lf 10000343173) (lf 1135001675037114412) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 810742498443296812) (lf 15771984011) (lf 15771984011)) (node (lf 100344827885064449117683724) (lf 8707754990291166740488) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662547)) (node (node (lf 112710479093899) (lf 1335380) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996881045) (lf 1135006070466281524) (lf 103915996881045) (lf 103915996881045)) (node (lf 7986667543) (lf 127553281785876) (lf 7986667543) (lf 7986667543)) (lf 3416479)) (node (node (lf 1237015) (lf 14362001424) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 1008923970718318670) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 129757942218856) (lf 15101304989) (lf 15101304989)) (lf 3440961)) (node (node (lf 990895282651873420) (lf 109961632350236) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 112713432342661) (lf 2097307) (lf 112713432342661) (lf 112713432342661)) (lf 7986798663) (lf 13086867472))) (node (node (node (lf 4765048839) (lf 1008913530995081268) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 94563637772332) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 107761535320076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 134706416615604)) (node (node (lf 43433863667727) (lf 16913031292) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 712789) (lf 1153030366324899862) (lf 712789) (lf 712789)) (lf 3277079)) (node (node (lf 118208171532435) (lf 8264916047727113371672) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 1135030259722092640) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 8781713118765142343716) (lf 141302345490641) (lf 141302345490641)) (lf 3539277)) (node (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 1130538758749208632) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13282160193960349040712) (lf 918823944382414872))) (node (node (node (lf 9740205138888510980100) (lf 105560633008192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 105564793733166) (lf 16040452239) (lf 16040452239)) (node (lf 53331750412365) (lf 1153051256375050252) (lf 53331750412365) (lf 53331750412365)) (lf 7852597305)) (node (node (lf 1225023080250851336) (lf 10603446288) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825639449) (lf 8265105220901695832128) (lf 3825639449) (lf 3825639449)) (node (lf 761883) (lf 134151559610406) (lf 761883) (lf 761883)) (lf 3309861)) (node (node (lf 1677910025) (lf 8265060162915189489688) (lf 1677910025) (lf 1677910025)) (node (lf 12953575607) (lf 140747891343368) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 8560181070686570725444) (lf 1990887) (lf 1990887)) (lf 3490145)) (node (node (lf 10846928735012479320070) (lf 95668115193886) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 1130538762373087342) (lf 57729259970569) (lf 57729259970569)) (lf 110016824868412175078228012) (lf 918841536836894748))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212853379100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 100066161770526) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614661) (lf 6789041405042750504968) (lf 114912455614661) (lf 114912455614661)) (lf 139104127393965)) (node (node (lf 110511187370119) (lf 109962102440008) (lf 110511187370119) (lf 110511187370119)) (node (lf 1581229) (lf 1008901980485697582) (lf 1581229) (lf 1581229)) (node (lf 53331750412305) (lf 90169483231246) (lf 53331750412305) (lf 53331750412305)) (lf 1007723)) (node (node (lf 14161191059) (lf 1135001672419213328) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 12885819456) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 114361557975096) (lf 1810643) (lf 1810643)) (lf 3309863)) (node (node (lf 3825410057) (lf 10201235480) (lf 3825410057) (lf 3825410057)) (node (lf 12819226783) (lf 16845488142) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 9002947964452679057476) (lf 1925283) (lf 1925283)) (lf 3178857))) (node (node (node (lf 872488965) (lf 89620801552414) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1134993975838146590) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 135249057988616) (lf 15772262603) (lf 15772262603)) (lf 16040935598)) (node (node (lf 24740152582155) (lf 117658683621454) (lf 24740152582155) (lf 24740152582155)) (node (lf 64325255864341) (lf 9298077846437966217268) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089988771729391762) (lf 8781587005880947834894) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17249042624)) (node (node (lf 99516339626131) (lf 112155823800336) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 13690896460) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 127556637229126) (lf 6510321741) (lf 6510321741)) (lf 3424565)) (node (node (lf 1269899) (lf 774704905331245084) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 15570526312) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 9076897090125446414440) (lf 16443613413) (lf 16443613413)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 864786796906020910) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 100067101294636) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 8707908112678497615880) (lf 130305886871749) (lf 130305886871749)) (lf 2007157)) (node (node (lf 774704907278172292) (lf 14362632278) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 7527172402059630149686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 9002839851673342902292) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 6420169582758764707864) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575925) (lf 117655261069396) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 130857722298476) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 10551960982613777399830) (lf 918820093407363100) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026932878448541828) (lf 891802896575283236) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15638257863) (lf 7516741648))) (node (node (node (lf 11208351879) (lf 100066497560630) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 1135001672419541036) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 130851279847436) (lf 61028331806791) (lf 61028331806791)) (lf 135805189939383)) (node (node (lf 86871016292486) (lf 83568118398992) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 7896125303430559924288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 127554355527716) (lf 794709) (lf 794709)) (lf 3473693)) (node (node (lf 118209782145159) (lf 9297942723055982067736) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 16845438984) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 7674737348549831868472) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539279)) (node (node (lf 55528894341157) (lf 774706002561171486) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 1130533261996294212) (lf 5436416071) (lf 5436416071)) (lf 15906726091) (lf 1134996726496591896)))) (node (node (node (node (lf 1335429) (lf 1134996726765027356) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 900806792530427934) (lf 1515687) (lf 1515687)) (node (lf 114912455614601) (lf 82472499068936) (lf 114912455614601) (lf 114912455614601)) (lf 1135037413930401964)) (node (node (lf 13490004101) (lf 112155421147203) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 1135002771931168814) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 114358739402766) (lf 62127843418129) (lf 62127843418129)) (lf 2072701)) (node (node (lf 1220629) (lf 1008901980485435408) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 13422461000) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 134152767569976) (lf 1827027) (lf 1827027)) (lf 3391789)) (node (node (lf 101715094462601) (lf 1134990677303492632) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702584) (lf 10403102742) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 8560226107782356140102) (lf 1876069) (lf 1876069)) (lf 3342701))) (node (node (node (lf 1409392645) (lf 10603749406) (lf 1409392645) (lf 1409392645)) (node (lf 7181033515) (lf 1134993975838375966) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 7305793433487435923464) (lf 1679437) (lf 1679437)) (lf 62129856913489)) (node (node (lf 24740957921293) (lf 13087146062) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 98963563380788) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433429) (lf 9003083042754686468110) (lf 7852433429) (lf 7852433429)) (lf 141304157438144)) (node (node (lf 99516339626117) (lf 5637783568) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 1008918474234003532) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 17181491270) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 10478164998020038606868) (lf 7527082315773431414812) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 15973179502) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 3506557))) (node (node (node (lf 1006706695) (lf 11677491246) (lf 1006706695) (lf 1006706695)) (node (lf 11611234469) (lf 105564659515436) (lf 11611234469) (lf 11611234469)) (node (lf 130306155323589) (lf 1153056753664835592) (lf 130306155323589) (lf 130306155323589)) (lf 7852433461)) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 108861718052886) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178765)) (node (node (lf 87421443301511) (lf 711652309242986520) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074925) (lf 138546787516500) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 134156391448686) (lf 6376054815) (lf 6376054815)) (lf 3162439)) (node (node (lf 999886538786652302) (lf 10469621788) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821732469624815622) (lf 1130538757407031332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959) (lf 1335312))) (node (node (node (lf 13356032135) (lf 900825489529700416) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 9298167914032467279916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028197523471) (lf 7674674273965792755724) (lf 61028197523471) (lf 61028197523471)) (lf 135805122822326)) (node (node (lf 783713206178758790) (lf 711654505045000208) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558581) (lf 963875879145553984) (lf 35737953558581) (lf 35737953558581)) (node (lf 696345) (lf 17181212708) (lf 696345) (lf 696345)) (lf 3408159)) (node (node (lf 7896026202252887867526) (lf 100065759117336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 1130512367248523272) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 9076734934150581715000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473755)) (node (node (lf 12148121765) (lf 94568603549726) (lf 12148121765) (lf 12148121765)) (node (lf 4899528713) (lf 1044949473161969744) (lf 4899528713) (lf 4899528713)) (lf 1941613) (lf 774708756574732316)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (node (lf 1351817) (lf 9298077834343338311710) (lf 1351817) (lf 1351817)) (node (lf 128106595131529) (lf 101164197019656) (lf 128106595131529) (lf 128106595131529)) (lf 62129856929839)) (node (node (lf 11476770955) (lf 112163272949836) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 123156980039726) (lf 16308953267) (lf 16308953267)) (node (lf 14027423944) (lf 134149948997646) (lf 14027423944) (lf 14027423944)) (lf 14020088513050138345532)) (node (node (lf 29139004497941) (lf 98961684070416) (lf 29139004497941) (lf 29139004497941)) (node (lf 516157) (lf 1135017065582559304) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 114362363281476) (lf 1728715) (lf 1728715)) (lf 3522861)) (node (node (lf 828746454143238280) (lf 7526983236581629083676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223011896) (lf 16845684774) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 8781713137456840015942) (lf 7315693637) (lf 7315693637)) (lf 3408241))) (node (node (node (lf 4630683653) (lf 864785697394393132) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 7527082324569524437036) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1153029265873731592) (lf 59928551661581) (lf 59928551661581)) (lf 1657386792527921232)) (node (node (lf 42334217805837) (lf 123158389325908) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447573) (lf 1008905280094470196) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151175) (lf 1153003977911222292) (lf 5839151175) (lf 5839151175)) (lf 3219847)) (node (node (lf 810731505810817156) (lf 123151745450000) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466539) (lf 138552156323916) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 134154378182736) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 7896071240443822080028) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 16510050422) (lf 1613893) (lf 1613893)) (lf 7047274567) (lf 112161125400592))) (node (node (node (lf 1543626759) (lf 918833290969448500) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 918828887621337132) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 90169349013516) (lf 121509793800333) (lf 121509793800333)) (lf 138554908754148)) (node (node (lf 43432789811215) (lf 1597552) (lf 43432789811215) (lf 43432789811215)) (node (lf 30239992635415) (lf 12214501430) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 134150485868566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457297)) (node (node (lf 118207768879239) (lf 86871619387416) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107757) (lf 123159664394326) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 17181868148) (lf 14967038111) (lf 14967038111)) (lf 3391821)) (node (node (lf 303139) (lf 963856089681149980) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 1130531062167699512) (lf 963880284776317062) (lf 963880284776317062)) (lf 1908841) (lf 774708756306296856))) (node (node (node (lf 40133852274697) (lf 963875884313002048) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 98967723868206) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929465358) (lf 7674737324360576057356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986815033)) (node (node (lf 44531361882121) (lf 918821190502694928) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 1008911876090396736) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 127554489745446) (lf 778333) (lf 778333)) (lf 3522847)) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 1130533257969762312) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 9003074058645175894072) (lf 1876163) (lf 1876163)) (lf 3375457)) (node (node (lf 8412526040113556504708) (lf 8264925058224903012382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 140753058881640) (lf 44535120437257) (lf 44535120437257)) (lf 68727060930605) (lf 864780749122306076)))) (node (node (node (node (lf 1597579) (lf 864780749256523806) (lf 1597579) (lf 1597579)) (node (lf 1908921) (lf 1008893184392675358) (lf 1908921) (lf 1908921)) (node (lf 1044945627757707400) (lf 127552476479496) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13503516619794991923246)) (node (node (lf 13624500363) (lf 13691805772) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 105565196386356) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 8560117990604973473806) (lf 1728595) (lf 1728595)) (lf 9445872513899808129212)) (node (node (lf 46732801187861) (lf 105558753935376) (lf 46732801187861) (lf 46732801187861)) (node (lf 516139) (lf 13690847308) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 134153572876356) (lf 1663131) (lf 1663131)) (lf 3506479)) (node (node (lf 253979) (lf 7527046286976412385308) (lf 253979) (lf 253979)) (node (lf 17248559293) (lf 13154607172) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 9076843033735778336848) (lf 6778560549) (lf 6778560549)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 11544059948) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 9297969755648862617644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 1153030365385375752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515)) (node (node (lf 95118293049477) (lf 688195) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702859460757) (lf 12080513076) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 129752305074196) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 30238650343447) (lf 15033171984) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056363) (lf 14362001486) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 130857453863016) (lf 16980353229) (lf 16980353229)) (lf 3473729)) (node (node (lf 8117414155484147122316) (lf 918820091125661724) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649893058) (lf 2097403) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7986798631) (lf 10939432976))) (node (node (node (lf 9597689991) (lf 1135006073083625524) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 94565516820524) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 108861046964236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135041812513980596)) (node (node (lf 81605370723237347941498886) (lf 711652306021711888) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135801968418967) (lf 12214730806) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167513) (lf 8707908120375079010326) (lf 5839167513) (lf 5839167513)) (lf 3424537)) (node (node (lf 118209782145171) (lf 774702706307989528) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 15033303136) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 8707908129171172032550) (lf 141302345474257) (lf 141302345474257)) (lf 3359055)) (node (node (lf 1368227) (lf 1134992876326748188) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 891820488761327684) (lf 1646665) (lf 1646665)) (lf 15638257865) (lf 89620398899224))) (node (node (node (lf 9740205143286557491204) (lf 1135012670153392192) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 109962840309806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 9076870017950147264524) (lf 62127843434573) (lf 62127843434573)) (lf 958521)) (node (node (lf 1225023080250834952) (lf 810742494416699408) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543129) (lf 117660629778496) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 135251071254566) (lf 778315) (lf 778315)) (lf 3326245)) (node (node (lf 3825410071) (lf 112160387203096) (lf 3825410071) (lf 3825410071)) (node (lf 12953575599) (lf 698136016963354636) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 8707755023276515573828) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 10847144912193109418018) (lf 810734799982854174) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047094345) (lf 1130538762775740532) (lf 7047094345) (lf 7047094345)) (lf 139104127639757) (lf 89620667285532))))) (node (node (node (node (node (lf 1106053) (lf 1008895937198424092) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 8265006123018195828766) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 81372987424776) (lf 128106595147973) (lf 128106595147973)) (lf 1135037413930598604)) (node (node (lf 13490004103) (lf 1135017068199903304) (lf 13490004103) (lf 13490004103)) (node (lf 12886327468) (lf 95665028448302) (lf 12886327468) (lf 12886327468)) (node (lf 62127843434513) (lf 91268994875406) (lf 62127843434513) (lf 62127843434513)) (lf 2072827)) (node (node (lf 12013723795) (lf 11543085072) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 138551351017536) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 127555697705016) (lf 1810635) (lf 1810635)) (lf 3326247)) (node (node (lf 10330428896601853558792) (lf 117657945423896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864796144030826654) (lf 1130493675953225742) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990851) (lf 1153035866970128452) (lf 1990851) (lf 1990851)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 89620801781790) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 10603888670) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 17180983304) (lf 13758980235) (lf 13758980235)) (lf 16040902830)) (node (node (lf 24740957888523) (lf 117660831105102) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987297813) (lf 1008905279020580916) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 1153035863346249742) (lf 46734814781461) (lf 46734814781461)) (lf 141304157438144)) (node (node (lf 86321931657349) (lf 112157702848528) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564861) (lf 8265105227498765598796) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 129755660517446) (lf 8389402717) (lf 8389402717)) (lf 3359031)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 16846225512) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1153056760107286632) (lf 15906676933) (lf 15906676933)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 918829992434565166) (lf 13221666949) (lf 13221666949)) (node (lf 11068316684945203691532) (lf 864785692092792876) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 1153049057083326472) (lf 112713566560397) (lf 112713566560397)) (lf 8389566579)) (node (node (lf 918820095354028164) (lf 14362894422) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002839869819446395028) (lf 7896107283534492270646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 8707908119275567382548) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 87421443301523) (lf 702645109988229144) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575917) (lf 14362001492) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 134156257230956) (lf 6510338127) (lf 6510338127)) (lf 3195205)) (node (node (lf 10551960982613777399822) (lf 9298077833243826683932) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 1130512369127571492) (lf 1630279) (lf 1630279)) (lf 15638257831) (lf 13087146000))) (node (node (node (lf 13355835527) (lf 1135007172595253302) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 11543412780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535523106831) (lf 134149814779916) (lf 44535523106831) (lf 44535523106831)) (lf 135805928259798)) (node (node (lf 95667109314694) (lf 83568521052176) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 8265060184905422045248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256153) (lf 129753378816036) (lf 6510256153) (lf 6510256153)) (lf 3490077)) (node (node (lf 6715326495144419672198) (lf 95667712540696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12684992669) (lf 1130494775062216712) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 8560226100085774745656) (lf 140752589668560) (lf 140752589668560)) (lf 3375445)) (node (node (lf 10773132750418740527108) (lf 774706002963824670) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 1044943975603830854) (lf 57729796874311) (lf 57729796874311)) (lf 15906726059) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 1135014318951071772) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 109961766567966) (lf 1368201) (lf 1368201)) (node (lf 128106595147913) (lf 8707538817509052563464) (lf 128106595147913) (lf 128106595147913)) (lf 9298226494919463764140)) (node (node (lf 13490135177) (lf 112163272900684) (lf 13490135177) (lf 13490135177)) (node (lf 12148170899) (lf 11677630510) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 127552879132686) (lf 62127843385361) (lf 62127843385361)) (lf 14020088513050675347548)) (node (node (lf 29138736029715) (lf 1135002771930857488) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416622745) (lf 117661166649416) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 135252279214136) (lf 1827019) (lf 1827019)) (lf 3440941)) (node (node (lf 101715094446217) (lf 10201464856) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702584) (lf 11007123492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 9002947965552190685254) (lf 7315726437) (lf 7315726437)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 13087522846) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 10604118046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162629) (lf 7674728314962298044424) (lf 59928820162629) (lf 59928820162629)) (lf 62129722695761)) (node (node (lf 42333143965709) (lf 1335374) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025331) (lf 1135006070466052148) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 1153052356020912142) (lf 64327135043605) (lf 64327135043605)) (lf 3162371)) (node (node (lf 6641530511650192507012) (lf 7516831760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 9298167931624653324364) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 127557308317776) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 10478164998020038606860) (lf 9297969746852769595420) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630403) (lf 16375832692) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 3539325))) (node (node (node (lf 1543577607) (lf 13087653934) (lf 1543577607) (lf 1543577607)) (node (lf 11611234445) (lf 900814489111822380) (lf 11611234445) (lf 11611234445)) (node (lf 114912724033677) (lf 78074720927756) (lf 114912724033677) (lf 114912724033677)) (lf 68727329169461)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 1008906378532208694) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951382) (lf 114359276273686) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162383)) (node (node (lf 100615985504407) (lf 711652309645639704) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 917588) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 135255903092846) (lf 6375989279) (lf 6375989279)) (lf 3211591)) (node (node (lf 999903581552459926) (lf 1008892084881096732) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023060679) (lf 1130512369261789222) (lf 127008023060679) (lf 127008023060679)) (lf 16577781927) (lf 548880))) (node (node (node (lf 7305658333200028598407) (lf 918839888039215168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 123156845821996) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644900102929465414) (lf 7305793435686459179020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7986913385)) (node (node (lf 9346855575561) (lf 810733698323546128) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 1008911876090347584) (lf 3825655861) (lf 3825655861)) (node (lf 794697) (lf 101166210285606) (lf 794697) (lf 794697)) (lf 3440927)) (node (node (lf 7896026205551489900678) (lf 864774696573861912) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592311) (lf 936833943771676680) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 9003056044246666379320) (lf 1892581) (lf 1892581)) (lf 3490139)) (node (node (lf 11611185285) (lf 7379481342685233922078) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 1130533264412213352) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930667) (lf 783715955829489692)))) (node (node (node (node (lf 1597575) (lf 774708756708950046) (lf 1597575) (lf 1597575)) (node (lf 1908901) (lf 112160789856286) (lf 1908901) (lf 1908901)) (node (lf 128107132035209) (lf 107761266884616) (lf 128107132035209) (lf 128107132035209)) (lf 62129856897103)) (node (node (lf 13624254603) (lf 112157702848579) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 11677859886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097868) (lf 135249460641806) (lf 15034097868) (lf 15034097868)) (lf 141304224719085)) (node (node (lf 46731190542357) (lf 1135006070465789968) (lf 46731190542357) (lf 46731190542357)) (node (lf 499755) (lf 13422690376) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 127556503011396) (lf 2056403) (lf 2056403)) (lf 3359023)) (node (node (lf 101165338640520) (lf 711654508668895260) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575609) (lf 12349300792) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 1153056757825585222) (lf 7315693605) (lf 7315693605)) (lf 3457393))) (node (node (node (lf 4630814725) (lf 94568939372588) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 810742496161595436) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 7674737322161552801800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 111830139851395719213236274)) (node (node (lf 81000834017446539126980612) (lf 13087146068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025317) (lf 9298167918430513791028) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667591) (lf 101165002326036) (lf 7986667591) (lf 7986667591)) (lf 3293443)) (node (node (lf 810733704834072708) (lf 138546787287056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466523) (lf 7516880974) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 135253889826896) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 990878240020267148) (lf 8265006121918684200988) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 16509788278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 112155286855696))) (node (node (node (lf 2617368583) (lf 918841538447507508) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 8265060173910305767468) (lf 12684992653) (lf 12684992653)) (node (lf 130305886822541) (lf 91268860657676) (lf 130305886822541) (lf 130305886822541)) (lf 1135041812513980596)) (node (node (lf 43433863553039) (lf 16912769148) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 117659958689846) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 135249997512726) (lf 6510272597) (lf 6510272597)) (lf 3490065)) (node (node (lf 118209782161559) (lf 6420241640352802766872) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 14362214486) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 17181884534) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 1130534360702631992) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584161895) (lf 810737553325326360))) (node (node (node (lf 9739988966106397196292) (lf 1008913531800387648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226767) (lf 8264961095818015064110) (lf 12819226767) (lf 12819226767)) (node (lf 100949364644900102929432590) (lf 8560226075896518934540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 974905)) (node (node (lf 1224988445433233416) (lf 86867055984656) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953542169) (lf 105560633147456) (lf 35737953542169) (lf 35737953542169)) (node (lf 761931) (lf 129753513033766) (lf 761931) (lf 761931)) (lf 3178789)) (node (node (lf 31337759301653) (lf 109961363914776) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 1130537656016338952) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 9076897063737167347768) (lf 1876131) (lf 1876131)) (lf 3408225)) (node (node (lf 30239724199943) (lf 783713204097630238) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028805) (lf 1130534364192292972) (lf 7047028805) (lf 7047028805)) (lf 62129722466349) (lf 918823944650850332)))) (node (node (node (node (lf 1335443) (lf 918823944785068062) (lf 1335443) (lf 1335443)) (node (lf 1908873) (lf 86868935426078) (lf 1908873) (lf 1908873)) (node (lf 1044949476249747592) (lf 129751499767816) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040935654)) (node (node (lf 7453250302387237781643) (lf 10939433038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 109963242962996) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 9002839848374808018958) (lf 5839167571) (lf 5839167571)) (lf 9335178535360133824700)) (node (node (lf 83418980840614172431630340) (lf 12885426192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1007679) (lf 963882476215369804) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 135253084520516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522863)) (node (node (lf 1286299) (lf 774704903452196892) (lf 1286299) (lf 1286299)) (node (lf 17248559289) (lf 16845930564) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 1153049061915164752) (lf 15906709733) (lf 15906709733)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 13087637548) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 8560226073697495678984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577880275)) (node (node (lf 112710479093893) (lf 1597524) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 134150351650836) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 47830836387863) (lf 138546787516432) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056347) (lf 15033172046) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 134155988795496) (lf 14832738461) (lf 14832738461)) (lf 3506497)) (node (node (lf 1302559) (lf 918820091528314908) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 1130494776941264932) (lf 918844288368394372) (lf 918844288368394372)) (lf 6912794663) (lf 5637693456))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 11543363628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 114358605185036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 138554908639412)) (node (node (lf 96217938911371) (lf 774702701744422928) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 138550679928886) (lf 135801968320663) (lf 135801968320663)) (node (lf 794711) (lf 101166076067876) (lf 794711) (lf 794711)) (lf 3375389)) (node (node (lf 100615985488007) (lf 94568200896536) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980123837) (lf 138553498501216) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 1153049059096592422) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408207)) (node (node (lf 1400995) (lf 10469900316) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 1130512371275055172) (lf 44535120453701) (lf 44535120453701)) (lf 15638241481) (lf 107212584943640))) (node (node (node (lf 9740205143287027277830) (lf 12886237248) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1433773) (lf 112161863598126) (lf 1433773) (lf 1433773)) (node (lf 44535523155985) (lf 82472901722126) (lf 44535523155985) (lf 44535523155985)) (lf 860217)) (node (node (lf 1543675923) (lf 918828887084204048) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 1008911877164236864) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007711) (lf 17181229094) (lf 1007711) (lf 1007711)) (lf 3162407)) (node (node (lf 31337759285257) (lf 83568521494552) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 10403020812) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 9002902928456405270596) (lf 1892515) (lf 1892515)) (lf 3539297)) (node (node (lf 10847144907794593103878) (lf 8264952079822667284510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416009) (lf 76974940848136) (lf 5436416009) (lf 5436416009)) (lf 139104127639725) (lf 85767142006812))))) (node (node (node (node (node (lf 1138821) (lf 89620667564060) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 105563719991326) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 8707529810309797806088) (lf 110514274869385) (lf 110514274869385)) (lf 1135037413930598572)) (node (node (lf 10268778629) (lf 13422362691) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 1135002771931119662) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 101164599672846) (lf 62128917192781) (lf 62128917192781)) (lf 2056435)) (node (node (lf 14161207443) (lf 819750793317302288) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 112163608428616) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 129754720993336) (lf 2056413) (lf 2056413)) (lf 3309867)) (node (node (lf 84122774184073) (lf 1008889886931681304) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 1071934784895041550) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 8707908145663846449220) (lf 1990819) (lf 1990819)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 107212987826206) (lf 2483101701) (lf 2483101701)) (node (lf 3020251147) (lf 117658348077086) (lf 3020251147) (lf 3020251147)) (node (lf 15772246155) (lf 8707610875103090622472) (lf 15772246155) (lf 15772246155)) (lf 62129856946281)) (node (node (lf 15944059559941) (lf 10939662414) (lf 15944059559941) (lf 15944059559941)) (node (lf 93091568025198314593337380) (lf 12080234548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433477) (lf 9003056021156922195982) (lf 7852433477) (lf 7852433477)) (lf 141304157438144)) (node (node (lf 99516339658901) (lf 1135019264605519888) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548467) (lf 963882477960216652) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 130855172161606) (lf 6510321693) (lf 6510321693)) (lf 3408183)) (node (node (lf 10478020865789331144716) (lf 8264925057125391384604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 15838961772) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 9003083094431732973676) (lf 15906676901) (lf 15906676901)) (lf 3441021))) (node (node (node (lf 13221798021) (lf 107214061289518) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856059428) (lf 7896071249239915102252) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871693) (lf 8781713103371979554824) (lf 130305886871693) (lf 130305886871693)) (lf 8389566549)) (node (node (lf 918828891447050372) (lf 15033172003) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 91269531746326) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 100615582834835) (lf 8264843990133075312664) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575901) (lf 1135030259721961556) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 135255768875116) (lf 6510338079) (lf 6510338079)) (lf 3293509)) (node (node (lf 86441664369572064459407374) (lf 963856087936253980) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 47834058006599) (lf 1130534359360454692) (lf 47834058006599) (lf 47834058006599)) (lf 16577847527) (lf 138549404860432))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 11142328842320922066958) (lf 117659287601196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 61028331806735) (lf 135249326424076) (lf 61028331806735) (lf 61028331806735)) (lf 135805928259766)) (node (node (lf 95668115988618) (lf 83570400100368) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651826838) (lf 112163071557696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696393) (lf 134151425392676) (lf 696393) (lf 696393)) (lf 3522845)) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091053) (lf 1130504670667014152) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652176) (lf 8707800052675719594040) (lf 140752589652176) (lf 140752589652176)) (lf 3359067)) (node (node (lf 10773348923200854310916) (lf 774706004842872862) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1130531063107223622) (lf 44535120453641) (lf 44535120453641)) (lf 15772246187) (lf 10939990040)))) (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (node (lf 1908903) (lf 918821191039942686) (lf 1908903) (lf 1908903)) (node (lf 128107132035269) (lf 1153003977105915912) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413527748780)) (node (node (lf 900803497552822404) (lf 112161125466188) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 129751902421006) (lf 62128917192721) (lf 62128917192721)) (lf 14020088513050675347516)) (node (node (lf 29139004465171) (lf 11677319184) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526425) (lf 9298167929425630068808) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 17181376568) (lf 2056415) (lf 2056415)) (lf 3457325)) (node (node (lf 84122707067016) (lf 138548666662936) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028284) (lf 16845668388) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 1153035867104346182) (lf 7047258181) (lf 7047258181)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 138549069316126) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 8560172030501967134728) (lf 44535388872717) (lf 44535388872717)) (lf 1657386792662171728)) (node (node (lf 42334217707533) (lf 639043) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 12080283700) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 9076897040647423164430) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3187075)) (node (node (lf 702645114753925252) (lf 138546787237904) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564843) (lf 123158993305676) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 129756331606096) (lf 8389369933) (lf 8389369933)) (lf 3506491)) (node (node (lf 103914386137229) (lf 8264961085922410414108) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 16846323828) (lf 1663171) (lf 1663171)) (lf 9003074085041038983332) (lf 3383707))) (node (node (node (lf 2617319431) (lf 819754099167117364) (lf 2617319431) (lf 2617319431)) (node (lf 15906218155) (lf 109962706092076) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323533) (lf 6789041407241773760524) (lf 130306155323533) (lf 130306155323533)) (lf 139104664576181)) (node (node (lf 17043571204103) (lf 1335408) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772698647) (lf 12214452278) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 127553416003606) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375377)) (node (node (lf 118208171548823) (lf 7895918115857467949080) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 16912449620) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 17181818990) (lf 15101321431) (lf 15101321431)) (lf 3293511)) (node (node (lf 999903581552459918) (lf 1134992876326518812) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 118210990497927) (lf 1130537658029604902) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959) (lf 1597456))) (node (node (node (lf 1122313) (lf 105564055650368) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 11543642156) (lf 16040452267) (lf 16040452267)) (node (lf 100948774286038799349235726) (lf 7674728317161321299980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 974965)) (node (node (lf 44531361898509) (lf 10469212176) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558553) (lf 12885540928) (lf 35737953558553) (lf 35737953558553)) (node (lf 794649) (lf 108862791794726) (lf 794649) (lf 794649)) (lf 3473695)) (node (node (lf 7896026205551422750854) (lf 864774696976515096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 1044920334828765192) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 9076843020541638803512) (lf 1925349) (lf 1925349)) (lf 3539291)) (node (node (lf 12148056197) (lf 783713202218582046) (lf 12148056197) (lf 12148056197)) (node (lf 5436416069) (lf 1130537662458789992) (lf 5436416069) (lf 5436416069)) (lf 59930564993069) (lf 810737553593761820)))) (node (node (node (node (lf 1204363) (lf 810737553727979550) (lf 1204363) (lf 1204363)) (node (lf 15637717129) (lf 86867056377886) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249747652) (lf 108860778528776) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 62129856897071)) (node (node (lf 11476787339) (lf 13691543628) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 138550143057966) (lf 1482805) (lf 1482805)) (node (lf 15034097864) (lf 17181032462) (lf 15034097864) (lf 15034097864)) (lf 141304224719037)) (node (node (lf 46732801155093) (lf 12080021520) (lf 46732801155093) (lf 46732801155093)) (node (lf 1007677) (lf 138551887888456) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 129755526299716) (lf 1728667) (lf 1728667)) (lf 3408175)) (node (node (lf 101165338624136) (lf 8264852999531353325596) (lf 101165338624136) (lf 101165338624136)) (node (lf 17248559295) (lf 12349038648) (lf 17248559295) (lf 17248559295)) (node (lf 7852564549) (lf 8707908152260916215888) (lf 7852564549) (lf 7852564549)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 94568939421740) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 810742496564248620) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 8560181037701221892104) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577896691)) (node (node (lf 95118293049483) (lf 138549404860500) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839052823) (lf 107762072190996) (lf 5839052823) (lf 5839052823)) (lf 3350935)) (node (node (lf 810733705035423876) (lf 688144) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 2056371) (lf 688206) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 17181573200) (lf 16980386013) (lf 16980386013)) (lf 3408193)) (node (node (lf 990895282651873428) (lf 105563585773596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681115941660810297348) (lf 2097179) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927719) (lf 5235040272))) (node (node (node (lf 2617434119) (lf 98966985932852) (lf 2617434119) (lf 2617434119)) (node (lf 15906349229) (lf 112161729380396) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132676) (lf 101164465455116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 138554908754100)) (node (node (lf 43432789794827) (lf 16912449603) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855638) (lf 1008906379606097974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167561) (lf 17181098006) (lf 5839167561) (lf 5839167561)) (lf 3178773)) (node (node (lf 100615985488019) (lf 774702704026288152) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 138552827412566) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1153049058962374692) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490125)) (node (node (lf 352291) (lf 1008892085954936860) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 1130537659237564472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584161865) (lf 819744752580083736))) (node (node (node (lf 79791760533807327459983364) (lf 105564055928896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 100067235512366) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1153049057351761932) (lf 1712209) (lf 1712209)) (lf 958569)) (node (node (lf 1225023080250851340) (lf 86868935032848) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362543157) (lf 12885590080) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 130853024677926) (lf 1007709) (lf 1007709)) (lf 3195173)) (node (node (lf 1677910037) (lf 918817892505059352) (lf 1677910037) (lf 1677910037)) (node (lf 4228243487) (lf 1130538755527983112) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 7674737355146901635140) (lf 1925351) (lf 1925351)) (lf 3473761)) (node (node (lf 56628540203047) (lf 9297942726354516951070) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899512329) (lf 1108016358472204398) (lf 4899512329) (lf 4899512329)) (lf 68726792233005) (lf 918820090991370268)))) (node (node (node (node (lf 1597587) (lf 89620801503262) (lf 1597587) (lf 1597587)) (node (lf 15637880969) (lf 10603839518) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249731208) (lf 130851011411976) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 131407344877742)) (node (node (lf 1155085) (lf 5637783619) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 8265060178308352278580) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 9076626824669780443150) (lf 16309215443) (lf 16309215443)) (lf 141304224555201)) (node (node (lf 86321931657363) (lf 1008916274136809488) (lf 86321931657363) (lf 86321931657363)) (node (lf 417835) (lf 1008918473160163404) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 17181474884) (lf 1810525) (lf 1810525)) (lf 3375413)) (node (node (lf 1302683) (lf 7895981168451274506268) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 13288824902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1153056758496673872) (lf 16443580645) (lf 16443580645)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 810743601377476654) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 819749695819005996) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 8707800026287440527368) (lf 114912724082885) (lf 114912724082885)) (lf 16577880243)) (node (node (lf 112711552835717) (lf 117658683834454) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 8265006136212335362102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 135249863294996) (lf 135804116164759) (lf 135804116164759)) (lf 3547567)) (node (node (lf 47832447000599) (lf 917520) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150015983770) (lf 917582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 135255500439656) (lf 16980353181) (lf 16980353181)) (lf 3522881)) (node (node (lf 10551816850382935736334) (lf 7896125283639350624284) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412634141899923931268) (lf 1130504672546062372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 13086916624))) (node (node (node (lf 13355786375) (lf 900819991971561526) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 963864884029325356) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 127552744914956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986667575)) (node (node (lf 96217938911367) (lf 783709901133381648) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712777) (lf 108862657576996) (lf 712777) (lf 712777)) (lf 3391773)) (node (node (lf 118208171532423) (lf 7895990173451506008088) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058221) (lf 16912449648) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 7305793459875714990136) (lf 123709958095056) (lf 123709958095056)) (lf 3457359)) (node (node (lf 1466531) (lf 138548935098396) (lf 1466531) (lf 1466531)) (node (lf 4899528773) (lf 1044942876092203076) (lf 4899528773) (lf 4899528773)) (lf 128108541542600) (lf 1008913529116033048))) (node (node (node (lf 9740205143287027277828) (lf 12885450816) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12953444525) (lf 95663149400110) (lf 12953444525) (lf 12953444525)) (node (lf 62127843434569) (lf 7674521152677973508110) (lf 62127843434569) (lf 62127843434569)) (lf 1024123)) (node (node (lf 10134659219) (lf 94563637493776) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 9298167925027583557696) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 107764488110136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211559)) (node (node (lf 1677893641) (lf 10201186328) (lf 1677893641) (lf 1677893641)) (node (lf 12819292335) (lf 16845471756) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1153030369411907652) (lf 1990891) (lf 1990891)) (lf 3162467)) (node (node (lf 10847144912192639614982) (lf 98966650126366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 6789032397843495747592) (lf 57729796874249) (lf 57729796874249)) (lf 139104127590605) (lf 107212853329948))))))
set_option maxRecDepth 524288 in
private def p22316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172430e4e6b874a01641e5493585160cfa48ac6fd0d85244e49a89150c8e244a49ac6490c9624d237bc6f70f3f1e7c3624e698dfa1e0a733c3a5079201e43a5c74b1ccb1e743614e638022005c0714dcd8cfe3732730c36f07150ed61d183b49cbf1e743a54e5d83a6079a347c67f0d1d1a3633f868c9cb716fc2ef4e2b8d0e38aa727c5a30d2a393c3034e598746163c1f883b49c9f1a8c13f86229c5718e428e4d9b853e164401881e89a0303fc0974cf1839a0e0c3114cef8842148c21b40cb829e154c0e840c98192001c0654bb387022eca663c19b06ee03640e24c7d86de366a27ac3530bee1a4a21ec557071e1de43bd873c839b067c0e64439887213d421e46db8a5e17c46e6469b8a761a6a09bc6850d321a6c31b85a30b1104c60988009026d1ace02283bc8d631b1400186b30d61110604a8441018d0f6603483d88ce71e6c36d43d9875a131c2e583d881d316841dd4049809a013c028804b009203a46448ccb19de09c41078d2318fa173469486730416340263ec20f1a46076c10582091a020b743398d28971716440f340e9809a013c0258049075a33c45c58c7d198e09c42e780e907b238ac2a98381039933c6079804f009601247278c8b19e209c41078e2b041634b416e8d030ce634d2727c04f00960124727820b1cb639641078e5d1919396e10582711cb6397633e8c869cb709c41078c8c9cb338ac2e783ad01d205841ec4e5785260cfa72ac28b05c1366e1a4838e9ad7366c6b286711ad5366e33e86751b35394e11e82849ca303fc0b54e4f8092390c67983ad1ca20f642e58e4e9ca301247218cf3098e393e3388cfa9c9b0eac0ec80470041392e2028e409c93169422883c29c8f112c24947478ee21d1a722c79f0ded390e2048e418b8638e237dc101067d1ade35b86fa813b068c04e43d3875a0f4a71cc3ad07a938ce1d68e388de718ec32d46bf8de6155c35f877c8dd338cc3744e3f88de38f635d86ee9c77178430e4e398b9e0f5271bc0ff02c938d6248855e9b7b14e46de4e338f5e1dca718c3ad07b138be70585569c5b0eb42e783d89b7f06746df4e2b83b6173c1044a09833a28223adc7af0eb538a631b86529c4f1a1434d4e238f3e1d123afc6df0ee91aee35d875e8e171e943854e0b9b921dd2312c19d0c4936fe29e8a0986b606e24f6c53d1b7d1b86391879b0dc11c560a781948c4b14fc71142db833e068c07141cf8922156429a847713da073c58a8a7b1612186471386a3050a29ec56f836f0d0a248458486191c16188c1b38dbf13720d1c6488bab0c4a0e3c0e6871500c2039404b833f05b62822713c9211c161a7c58b86b91c4b0a0c5274e2386d206e2710c649069e1a4270fc5c10bbd38762b686669a0b19dc33d8d049c372a743248b169c33386468286751a7d386633e86711a19195e2b886569c2f342c33e8d3c9c2b15e42bf861c9c2715b42b7861c9c1b1b943d541cf8502073a3cac6bb0f2937c61a88df09c0b37246e0c34d1c09073e35189ed0922156429a8e0d15be073c0ce89b8839f1a1423b8df9137236fc1b481b9036e3844707809f088202e428e8103004224840e780cd00c2016c07b86d30d761cec1c882e905f606544ba41cf839e2c247058a4f1b822832708c0bd0371383e0ee81df067d38362488adf0ab212444f6847704fa293c58483471242382c6db852d1615382e06680d31ba22832704c4250a39381e34283670c061a726f2c67f1bc9381633f85330c921a42701c6bb0da603da700c7370dbf1e9436f4dff8d820e2a36ac73d01ee1af635e86d49bfb037c0e74dfb8e6e1c863d287209bf30ebc1d8851c9bef0a241544df5817e07c412e4dcb9b9618ca6e0c3451b8137ce2f982489be314cc2f986929bdf0a2c3d14ded81a637062a68dc68f4708bc1af833e8f23066429981aa8d83372439b46b98cfe0d4c2f9862f0f221e4c36086b90eb61e8c34984f31b8137ae1b08127036d37a60dc81b506c204ca6f3c3070329379629986909767067c0a681cc8e4b167c2ef471586de035439a873b0d821aec38a87250da61e54135826901f203dc6d5862f063e089402780230b1a17543388bb29bc716a41e04bb383aa2ecc64a867d01ce34340e68211027233a416b81e703fe376e37a86fd8f3a1bf24f6c49108ee27b44904dd981b237924f6c32f064a378c1c389ed07020e0c3518b151413188c584838714f62b1c06a861905e20e4468482850e76084430186bb04ba1b4c04f80f693db14d45068b0901a615346e38345068e376a312c0e70c4627b458480d31bb23242311c6230aee18924f6c9ed141203546f2c6191921378e1cb8ade8eff3244073c0e7001e03a239fc6bf0e7d1c7635f871c8d5f1abc3bf856a9bc30e0c1424ddf860e02046eec15103291c663cb87189bb726e46df8a4e9bb3186453d4dd784d21e446eac7af0e29374e07f80209ba3067c0e74dcf83de08826e6c62f0d26372e3c98dc98f4a1e8a6e3c19b06e20e3c0e28dc58e6a370e3d786e88de31dec3784dc189ea11ca6dfc19d018236f61b281b89b770dbc6dcc34703320e3c055873d035a1b9635e86e49b6f066405581ad1b6b03dc36f87a50da136ce24083938a8a155a0dbc19d036d0e461c98313072136c60cc8527068e06aa6d7c19b0a8e0dc40e14dad811a065a6d5c6190c6136a6177836d0721) (q (ReplayFast.packedGroup 6 0x3bf613c80e49df709e47454ef98b6a07f2393c6c50d86391437e81e91cba07f40ff834b053608941b983230e4e0b5a230c04f1db1116e22d850508c11d3e2de80590dfa1d3c0fe45e58bca3bca77bc28b057d08de11b85889deb15dc3024ef3812608ea775c53d1d5139662168e589d9b015c7664edd8a6a115a767c5a1077d3aa61ad81b69d470df40e44e9b851a0422740c5c11d6d39d62d083c09c9f14f40da474d8e9a0f2a710c50d0abd385e2a881ca9c23017c1e943d780be0f5a6fec42501392f0e5e18bc50a3937ce21783b49be3370c0e14de98b1e1762229c4531d6936de33e8ce29a0b15446e843d78b860f5a677cdf91db92e2e0d18e748b9b173474047af809e3a8a36dc67f0db51e960ce8de88f3b0d446db479b89e23b3a3ccc3531d351e5e2f08e4e8f030d4c6f9477b9a0a385a3bcc3ab1dd51dc61d58ea883a7074c5c544f58cfe13d23b7c47919dd06ae0cc81aa837f066c0df41c5833607123b6c53d1c2107960e981e483d3074c0f441ad833206b20d3c199034d06a60cc81a8838f066c0e341c38336070a0e0c19b038107e60ea81f887970e941e541fd83aa07f20fdc1d503f51dae1c18dfc8ed319fc6f847418cfe3882348c67f0d211a4e33f86928dcf1d0437347078ef61c1a3b0c77b0ef11d5e3bd87608e671dec3ab46c98e661b2235ac7710d691d563cb87548da71e5c36947238f361c8a356c7a50d590c8e3d283228ea71e943a9472d8f5e1cb2001c79d000518d63cc86348ad71e042b544ff8ede13fa3b3c76b09fd1cb63b384fe8e0f1db427f46ad8ed213fa191c72d064508b6383822c80071ab400146b58d6a000a778c57f0c0d3bbe2de805908ca0f22776c5391cf93ad602c8eb485930eb416441e78b2a079a737c0591cdd032e0cf80ca8d371a1434d4cc78a9a331a359c3ab0d6539261d58e4881d30eac0744dbd833a36f2084c1a1021108ee0ee823a88530ebc21441b3833a06ca0dac19d036906ee0ce81ba83e707640f943bd87560ef21e1c3ab078517a634485e88d331a1434c43d7875a0f5a14ac1df0529128e1d884a28397067c0e541d1833e07420e4c19f03911a76342869c9bcb0d546f243bf87560efa1ddc3ab07753b562e58ed4849f07741274e078a76381a775c44d077d3ace0a280209d430ac419f478f81fe3aca397c4ff06461cbc3b6414380ae07540a1878f1d413a9e1fa8ea69dd304b400b80c29dcf172471c4def86fe37ba397c77b0e5d1c1639987049dcb171c3324ee3812e0392734ce690bb13b8604c80e49d5b3ab42ec460f8a7a183a753c3a30b1e3a9a76fce0107113b76715851d020e128a138c2711d1538b60358e2c8207040c28e43b787460eda0ffc1d503fd3b360ea85b51d99093e2f2824e9db70d8c19f42dd81da01e2104c06703b60b741044ec18b463b0276cc02502fe01ea3c4c6c90f12176276bc74500f5050e07e8177028539962608e649dab0eb403484c707ad0f561d6805f07a91b363ce86cc81d7005c075472b8f5e1cac1914ec98b863b22769c35f058d3b462ce807c80ff016403f43c187560f02767c5bd00b20e9417984e11d6a114c1e54ecd859e07fa159c26d067d0aae15982ab067d01fe2dc845300fd096e12d860680ff075403f4eb181fa050a3a7c25f01c9114e758874e888b114c222851c9d9316847644e65897614723c6ce650f19093e136824f012e08ea765c155032939ce0ea804f00ff16ec739407d8bc21822000c07d000201fa764c4050bbd3b1e1d18029076d39460c48e509d8b16fc3104ec39d561812760c6370d2a194a75fc4c30a393af636f86ea8f3f08dc19f47458f3e1d1275dc02909a13ae60ea85bb05aa07fa75bc6370cc93ad60ea85bd03fd16e61d285b9096a0f2a126c255049a0cfa3a6ce230e993ace15b81329d631dc43814eaf84b211540634ead9cbe1e0a755c57f0ca513461d18597094e0eda267c4cf0a161342719c06b1c653aa631b85a90b113a9e25483b69bc70eac6f14e75807a005c0498e75067d1b1e03d82e78ee21b1a172c2e5065a0b9a6cdc1d31b353a96329828f0cad3a8e0ea81fd122a01ea750c5b500ae07fa1e8c3ad07a11e3e38086d98f1e1b62164c06507a90b16164832705893a7e2a7855e82db060c0bf8cb482d305b400881688cbb197465a817b196119760c081771991195e32b865c8c1f005c05c8de88c17183c2b7860a9d3b124429a84609d3719fc29780af09ea17dc1248e998f521c3e3cb870e9d2f1a8c2b247138e821c4a74ac22504d11ae624286b89d2702440614e918c6e1952747c5370d4536661bf82de994f161c0104c9b994e326a6b4c0ff02cd328e2428ca29937326c33b8c9c994f19f433d8ca69947035430c8ca296331214247848b16311e2639987889acb35a46cc867b1ac9079e0e9802d0486079a6b4c67d0cee35a2746c0ff02653a2e04880e49d130244070466b8122031a334c6690af219aa0b5c55302d508262e682089d0f0394118809104b9159e1d58535078515962b385010ac91cc619187410e611ca63cd87289d0b197c4b54e83875616a41e14e818cce199416e84ca9cff0b6426541b9833a06e273ec5510abd39ee04880c49cf3068c0ce80c49cef02440714e75855604b2733c0511ccd39ce16881fe9ce3004c2c44e6f8b7a0f261d283c89aeb19dc33e8d749cdb) (ReplayFast.packedGroup 6 0x16a47dd4f678a963f6a7b2c3671ecd3d561a68f548003008c0004eaf86be3d92230c40108c137ce0168df28c6b0104757422d8d0218d20ebc1d704593c5e1a88fd89db70d54802427180c609c201ac0351e2d3aee02c8eda8b930fdc75d44c38b92130a46dc05d11b53cb61be8d049aeb19c46ba476d833a1db23b5c19f0ed50ac61588f2ca00716a48014f9386ba3e4a7d8c53f1f6140661be8fbea02f148c24385569fb314c47ec50158a620e347008fd8a02706e47ea80c6a02308046cc500f868a0e227ddc3bb0a7a3eea806c52d1f6d110e29884428f4f0d943d3500b85f60e42804c14d07020b7a803c3491ea5401629981ac8e9b122c07b45b38a7a06e2228c6030d35110e05681ac8797110c228851c876f00a42c785b30e9a01ec36286c31c46397c1db84d907951d362d980290b1e13ac270874d076d3cb60808f2c9df3013c77c5003808a0f0a800c0350b360eda761c5a31d853ffe5be80ed17010f2602c83c89ffb001471c4e699cd207f25cfcb9b07be2e7a738c3df00fd397601a859b1cb91b1e00a8e70806700cc0be86c70df13fee22784928067166c0194e6788ca399a7fcc11703d13fde2c783b49c5f38bc3494ff5873a1a8a7f9c15503213b663a28ed8922323ec05989109fe3376c72e4fef807a030a7f6c037018909e613c80e69fd7146c0ce850903460324061804108ad3fa62c685d89fcf016c16d4fe58a660d543494f739b8a0e3278fc3ff0b223c7a5f2c70f0e752f7e2998f728e9705e425b874a88232f7c1fa841097bf2f6c1f48bde88230f7c5f243bf8b4a00ec20883be96f702b40698b7a9d8b17847624e3b8b7e38ea2d5c0430b553f8e2d28fe28b8f171c71d4fe3889601f21e5c05107953f8615e8134994f06840d18585194d0efe22583be9fbf0144758c18300f505ce0f386f905ce0002026c04d02e63ac27eec37107193f6e09e81c09fb302cc0d64fd787620eb42654fd188f2148c05981ad1e923f427eac625007a3e920afc15902be00822d5c2bd0b553f4e1d583af08ad3f462918f849f9f193c32885889f9b0e042a9816103993f2e2a18afa9f9315e42b686589f8f107c20c85c31c613f162938fb69f870e040a681c89f83154c0a781ca9f7f154c0a781cc9f7b120c2a2875f8a4e3edc3af85569f7716a478d83c1017a06ea7dcc5130a1a13327dbc351015606b27dac3f307e231127d9cd8518660ffc6c44fb186d21a62391c53f0e453e9629f8fa49d4b3a9415f470d85ee1c327d7c3451f1116ae2d581f29f4f14fc7d34f9786c23e5a7d6c20105c93eae0a981949f5314e46f54fa7824e3e961b481b69f470da4312844f0d353e8635185609f2714dc7c94f9f844a1e627cec35d0d3e3cf2713c35d1c4d3e6e1ab830b073d3e6611280d904d13e5e09381b29f2b1a7c34c8e271e67168c79986089f271a7c7134f918a5e1a4a7c7c5f5160d3e3604f851f03711c6e13486f18de21c6a7c5c5ab0b4e1a727c4c22504911c8e1b48e2689eb14bc27a470d8c960d1418f873707160c6c18c824905521c8c386431f8e161c8418f4f8787160c641544f85884210ea7c1c54f0ac50c7e124831f05513e062d1807c9eff081c6cc456b8d6a15aa7bec7ad1e9d3dee0f582be9ef316941e04f779bfe1a42101c20305bd3dd632687289ee70e2c7b8c6c10d253dbe289845c9edb1ccc21a47a78a7236f40db803d016e047c0104729869e1e9a376c7290dd93dae6ff8f5a8f4f0aa439187a70d213da6187808103293d9e312853f04b2389a7b2c1eb05813d8e3ca86309ec3153c2b04473884211ca7afce2108b93d7624985649eb714ac3a04f598aa22eca7abc5cb07a138ae71586589eab044c0d54f538a56191c3484f5189f610ea7a7c6471bc9276e2fb89da9e9b14e47544f4b886e3d263aa86e29e8f172c1ea47338e661eaa7a2c7a90eaa10ea7a1c6bb08dd3d0629c8a089e7f14e40dc43d380d20f4a79ec379060a0e7a79dc6d30ddd1d2e02783eb0b7a01ec3a583ca91b7061c6b4440d91c6237c06c88da87af10341eb4cef8a0633ba0d8c03d026a06740d8851c9ba701846e94edb8b7a07f23b2c6590ca60a2c76d44af8e5a1d942574f3982020a52060c1f3018204c2075c06101d605ba79bc591004e1b143618e450dfa074c0f48ef906960894773400180f601240004ee78b6a013c77c81ff05120dcc19187178e2e09a276bc0651dcd134601481831dae1342753c0251db21d147534f358d761d9a799c57f0cb13c86395870904913c1601283f71e0916b62d68f209e631bdc0f44f2f8aa63742796c63b05293cae02083bc8987130c7184f298b5a011c1e14f278e6e0e32792c02900f53c8e2bf856f0cb10b76011804b05b93c8602383c09e3f008c2d880f30c561e263c480789e3b10fc28e43c98b6218ac23183c88ef3168420787789e3701146f1477980821de2725c43b0eaa1d9a035c06b1c953c561508f149e3301a47204f178b360ed2365c5c30d953c562cc81e89be7166c6f94f1385160b8a788c5b703f93ab62db804f01e2098c03c891503f91b2e20482c8816b000c36580b487933ab41e44f0f80b602443a7403380660a7c0f442cf80ae0b3c0ff4f0d8a021332785c56d1c713c260a481089e0f142c2af4f0589520eda75fc4bd1d7d3c0e72282ed03d13c0621584929dff049c1b0853d036d))) (q (ReplayFast.packedGroup 6 0x2684143828b1dc61cac27b8b5b1f6e1b8c3878f890bd617d434e853b165d15ae30789c883ef27645ae853312b22a4c6dd908c83eb07dc0fa856a8dbb0d4436e8709034e25c412249a186a20b0416181e1021641740d34971821641ca4acc94712b22bfc52490230dce1eb47a78af292b30d5c0cc8203152642341a8822512b20a1c1458ee312e21cac33f8b5c92e302ac1a889470dba1c24849907492b302ac1a8894705820b0c0f0905d2125080e4ec90c906c61a1410189471526256405590bd1fbe2c041b78971051643444d08b9518ae321c74487371d260e04385803d2049434658082fb13113f7e7ef8a9292e302ac4b4897094c338048054959928e2a4c5248a6117ca0d1c1b78959219f0e3c7009080a19b1b041c74e8998ae321c74490cb800a3a4a864c203204d431e3608de48407080c85fc98909d62d22853c42d00693df61be8dd08ca304547be4203928e429c342864f0ca2431c1be8a6d15263f7c1018ee3217e2762771c37315b1080e0cf828b1f86080c77187648c1f186430750c7a11a2a4c6018a2913b2034485fc22506a202ac5ad8b490a5a40343ce86dd0dc6375438782690c520922169c2d315b11ac6358807aa14f190c84689d916ba41be8379022a11b251c536505da0da0912601c37714512a464ec80ab14d929d60798c02928f429c4a382830d523d923efc2fb0fbd270606a80f6930f0adc7d2451b8a361b8a4bcc9d912e30d1c1c687370dbe06b42968b48928f429c141835f04fa251c3548450928f25c44a382ff14ea0ba485f90c713b1251e4b890bf130e25e44a389c105f642324bcd0bf068e25e436f873707220e3c1b7905c930f2a444c389d706de0bec863c3471dbe25e24b8c283217e25c42758af2a1830d7c7d282b72189420629690c0939b0d1c8404979868e25e429689cc92f30d1c4e681ab088604544bc50c58a7e189412c869ca18714b41a390c1822a06aa85fc283217b2f945804f7f82a23dfa85dc57b0b02187285cc37d073d42de7ff8b60835302b40d450b58a1a02dc04e50b386aa110a3c8c3550f2106160858184a16333f41688d0ea15f0a2c16f4eb386aa14cc7594c0982ee3022856ce8b039142ae32982c0a15300dc04750a78506409a852c5c10ccd3df61aa87910dce3df2851c05b1d154286251851ca13f186459e509d8d420e7a157c2af067d080e0ae8202a0d70db4177838c8d230d243485025868a40924d7c9af068e41aa848c3011fe5421e16d8b80a07f17ac1244faf890a3eba592c48b164929061c8838f05e20d145205025857e0cfc0f0822304893ebe82080d30e212f9681f8127204a3e945ae44fd97ca3eba169cdc301a20b4c27e81c4a07f40948439091051642741bf8b5d06c61aa481f89d914da2d6c5a48347015640345dc86e3067e1c3c111869b849217ac2fa869b165d427614290270d520d8c22889d915262cbc84dc34706de426683384429d7b3af42215091861a424484bc6a91a1d42560f782bea127042c0d581a70a5a02ac530509185e22b62847cedf0885423624584951a05184e0568db4845708ac3098268a117121407b508981a63132843c68516b9421609482be93430e2480783471341420e1a38442a10314b40d6507f9776383a83ec05b00c2063a83dc371208140b68168b5aa0f3175c319507782a60f3c267445f8a06144c22f5075848a41ce0f082c4a0c7077c38d4eb38d26383476d42d38336370c6ea82d30e55052e0a58eb2a0b30d2482c838e9c07265c06889a69b8b152c83147119c061bba35ec6bd0e2132866e281c2878f0f1c650507186ee07123d1c1a1051a1e8a81ec53306aa41bc0d54a5581be2952399c4f50e6640f281ac0d106ee40d2837ce0d1bc941b638786e2a0d726bc2218ac8a0d33a24002866a8257048c095802092d30bec1788968a0cf38041c750659b8a0e3a831c38f20c337140e2503d8a5e17dc81e505f8036038a82ec2fb12c13fae6a78d410c4e352252ac0dd00411dae2f98a548e370a34010460f998e0ddc38d42d384ca0b4c0df451b8eaa40ec57644258a7a0d843b681b70ed6183c09180208477108c212823a8a13142428d8feb08b941560db9055037108de7078237067d416e1b8836d140129d61b78a74a0b31cdc6e49006a0af019420d5055807a031a829c1b9036e00f433550519c020e4253ac36d14e9413e147833e963f32343388c94939b27342218b1ea09b0cfc70782330b11412e8258a8301a627ca825c0d101aa286a824c1cd1ba20184072504780820f0a822c53d1a6e113c0dc4ddb9bb607a2821c63d0b114106069854d038940fe5dc8deea07b02bc81dc47d1f0940e605780f6a06f07a46ed81fea06b152c0e2503386e20712818c0d31b8d40be068813b037d40b681089d88f330d2427a87990f5a0c6c39f838ea0570e0419f502796ba40965808349204e40941a4839118fa0e3c17882fb15260dc456c8989040228a41459008a0531cfc805502796020d241748391204b1cdc6e48f5316913e462f88f90a04714cc7db50218ed214cc7068fb6a03f17cc6a4501d8666097280dcdd50e694016093836103753fa61b081b69fbf035459e40c1807a0302677c51319dd0ede1f083b687930f941e44fdb8b6a3fa27e8c3511fa13ac60278eb082e70fac7ef402d805a05ca753c3f51d4d183e003860e9f77) (q (ReplayFast.packedGroup 6 0x26244da834b044a0a240cd80d1205e0b4c37586ef0e121c7c19187191f12091c15486810d06099405480a303c604340fa495986d229a235ec6bd0491179600183330bca2c023b5cfa51faa04ca2f2c7231f620da4342819d06fa42e43128fa506060ac414082830bc90cce580828316ba0a040018a6b0d362b645498333051229b433f835316b617cc1128bb712b21daa535c00306b629a61bc8303073d25664ac8f208ed7182c6a4876b165a29ac2fa8b588ed729a42f8876a94d32cac534445186ce1142520c2f520a23d52502cebd208128061b3833e93fb08041839008935f381439b89a785ee0e424b0c5a90cb1089e1a6822712d121d600c801301c1185e30b879f8baa18c23c5c01700220392382c7050f151c5e3258b468dc31b847aa464186aa21d2135c64109420a52001c26b04fa000a387c289054d1bb6205808e8dcb15f42c1861c8ad7005c06244f7868e0e3a135c26b0d522a4c00184f706ce1144135816b0e1e276455b8b01157e2cbc1a6908e8a370d1c84c44f784d62a4c0b5870f13b22adc5808abf16ba0d1c54842e392d238347ad426b8506000a122c9611525089e08d879e834f0a4417141198a661b92001c00314d9032e36a8390800715ac35489d90ad6269c00180cb02320db41a8816b034e2a7c8338fd8834f04641b6835105d640545974119815626bc56b8ac90dc617d43aa8716819702ac28d4003934e02ac2b58003140a416c065811905d6403c39b824518d2343c84682190422325c6128ceb01e208fc69b844f1a9104660b589fd1566413c55240cb94022b5c7d78acc8007269c2b5800301560d440b58ad9156e2c044c482eb06da044c8078e01034d000e0b8826b070602ac1a881990ad605ac56c8ab716b6231c58088cb157e2cf4144836d0dda29042428fb7034e1cd439d84f7021e046439586d3044e03dc07d80cd0096032c001866915ca1b0c6cf807b15db0f6c24b4abf85ee2c024ebc0d31ecd269e05583510ad605ac5808ab705ee0e4484b8737060e1b7c4d349b585da2b624d3c1a7022626224cbc70b207d1c5e5648acd0a6240ea2b5c28104d729b4135856b02d62adc38b8a92930f170c2c4471784d6412c601871712c3427c5ad426b94da2764549816b04d62ada38bc225048a1c5a135c26b0e1e258411282450e6e0d44524496184d62c02122c0ab0dbe091427b8fb68e1f0dbc580429b9f1241b47ec426b94da2764135870f05351a6e7718a92853702ac1ae837d0d0a0ccc34d830f073a0a6c4b0811318d226d4660429b81560d74112829a8d3702ac0b5869b203219a456c8ae505da3432387c303015605ac55b8a9316b61a6c7e18623167a36ec30c8c628d37262408982f9130d0a6e1a88b5b1312044c0d386e30e1e1a6a122c35103321b7c3858323034e0a6c122456b932e269c70182250ad6275a548ce051e4d292617b838c936b2e2c7f7498798ae32d401e8ee892f30a44808426ba05a2d72133c26b0636099a372c6e51b8125a61a6852d023606aa4a3c53302363dd243ad0b31c1a3e423efc56d0ca91bb636f873707222c0216bc1410a960b5c37681c28f57167c32a479f8dc20aa2372c7ab0dca3d52199c16b156d0ab620584ca83ef006400580c482d7409c0b582ad03ee0ba417e898683ef251c8138363055a07dc0b5837f05161a140ce833f046a1e7c707901104020a0417086a91f4a048c7ea8fa70a7e0d8c7d885ab066621d43ef8d0e866704dc01085c100ba0882156c16b05fe07dc14086a9204e0d8c0fb816b0516251c342837f055a31a44a38a90855b3a4c199416ba04e05ac7d3907515d905ae0fb9075055a25a40b5825f128e0a5c5488a48855b41d40b581f712f20e0c4a38fbf17ca2be43348abf136a197c633416ba0ea31ac4b49027128e032429d81f712f20e0c0cf83630d0a1aa434c9097055a0cfc11a826d018637440e48009000a05aa572c65f16a5292662b82110416086c10c8c5318aa317c6ed8bfc92f3409c64c8625128e2a444bc49b5949202ac4da451b95fa2b9429885f50a363c5a64cd07518d6409c64c8aed92d2261e35489871a1d28165028aed157d326604f897998d641d44b48c9920b625e264cd075160131ae83a90bc95db2bb457e4c2998d630a40768c98a12b0d1412450938586010c1605085801e001406343338666030c0d1833e83df07bc842508da19639da83ac28103ed409e813835720ea0bf40fb837f2139376e77c8591004e376a83ad027061241d2576d04f15d941d684690750d4e343c4b4d09312d22afa849cb0105de2622846c1f706ae0dec84e5075a17a07dc1bd86a11f352cae2fb8b2a9bfb08d405c8dfca0e70db41c4505d847e1a3a111c22304f540b68168a6c9d330d4c2f987811d321a3a3cfc6890f3d413e06984850e22409281cc5770c0d40ae0ae8157004140961ba90409fbf1a1c8274333866608d40618e93807a4252744c00501c936ee8658e8a83ef251c0fb8284930f261c7d841f7861207da27ec4fd15e52e5631b8e1d0ca52bfe250851c95e70d141c741f795e607dc29f8deb217d2bce549908d16ba2d6c59e86b98c32035435c49c9851640aa307c2250c1d268623e903892e30d4c7a94959813e36fa2f2c5e5067d1b7679d80f483ef07dc4ec4203807204ba0fbc19903ee0d8c1018a93211a0d4405582250dba) (ReplayFast.packedGroup 6 0x353c2a8846b01c6325a3a1cd49175218522cbc19d0ae616144068653175911661d683ab08b21d0c5cf85968e870eb45d083e10a862e922cbc5970c2a19161d6854316d518561d783b10ab2156c28e459788b20eb41ef8d2a88b311641d683ab07c6344200fc01f075a0eac2a185971a220fa468a4597803e0f7c00f8543075a0fd4691454387b615ec2b985de895b38343c844a785160d7c7bd442d9ad23c5a10bc301172d007e00f842d094e222410b84ad1125129e25387c0895b1efc32088b487430e0c0e6401f803e14cc2a187c1003e1dd43bb86df1b9212b43ca8edb1bca3f9401785970e8622d42f688b511421ec41d086450d5e18543cf4855815a3d2a3e0c01f08b2332c34586a08a87150c2ab445988b2332c1d585590ab62e745cd8df888b30eac68944318af616143324217892210c200fc8891d6611dc1d583ad082e1064046821f042e007c216c7c105c622ca00fc477034a1a2c2c08573003e00342c2801b025e194c16284310c0a0314216889305c62152218c53508b110b621684308f831f040b5885888630eac5db84311a2d2ede1d58c588a8715042a385431fae0eb45db81611059150e2a2854311493ace27187bf09062282216c42f085a3aca706ce0d1fc912b636f8dc90f2212b46f244a98c86042c81e4459875e0eac7e984590bd6027c75944a7894e12a481e4ccb8756347a363c6c701c901d6076807480f3012c07883ff00f1164e2a88560805f164c0174cb7996e332c25c8d28996f12dc25a8cd4895712ac65b84a7197912ae25584a91a352dde69a86751a052dae5b58d2d07d234825b5c3fb07c6348a493c537124d1dc62e5877096cb073c2b04ac58a1e14542648b6516ee2dac16884b515892fe68168bee97bf0d545ef4bd58cea2fc22dfc5bf0b822fe433a8bd49feb1a147fa4e69809e39a21dac25f1df100be01783b488a71704229502d8cf62f4a813cb090c322c5280ac67d0cee2f5a809c21120253b1e2c783f91d8d114e34386650cce12c41658452a0273f8410a8ba4a01f0a0c351445388a639aa4c3c6890d0e0eb44c34fef807e094c3354fe18cfa2e627ecc6850ca5011e0238fe08867008c0798078876b10cc1da4e6d8d1239b2792c3f91e493e5671185c896d33e545b483eb17b93e561ef83f716d53e0634390a49eeb15b43324ea58cfa19c45ec493d8b5a1244794492786ba3a92492c927127a17dc49249278bea17cc4934e698b6a39a2134c31504d13d9e1b885470879183e06c860e9eab0d4c2f98e029e43034c24189b49e130bc48394ee98aa20df40e64ee380b6023a75ec02700f139ae2de8e6a9b63419c6d84eab86ae30041cf4ea58d3e1a62749c3490be63dc45794e8985d60e2a1e8c5c307a139ee35484509c5f0d9c86241a98a6206a21dbc051076d05ce0138172838f0dd40e34681860e1a02261c06909851c9e01887269c0b14dc7ca431f86960c7a701c5251c5d36ee1a38dba9bff0dbc1b68a769bb70b0478d82be9b830d440d64dbb9dbe06b2595c1211655203640186471019367e2a38543144d35a670684f480cf019c6b44c9981a241c2564c00f000a030a22ac455159108e611c85e898d70d440d54c0386c61a72600c32d064a0b0200bc0170012031a5f2c53f0d3927260cf89c8976f0ec42c2857b0cce1322269c3b10b0a15ec33384d29657128459549238a4614844914b9782aa42ba5c5c53f0c4a0244809460d8b463aac3064b5986a2405222bc4dd09c62d12161c65116450a3e29d8456851b0a3419b828f214104ae1b0906305860b040ec812a965b07640ed8220932302b44c84b2b851a3c22580c371071d2bf61af904c95f314942938521139d2b5e80182c0959b16941dd4ac98b4a411a55fc35f1d492ad655a8abf159231724c0c4ef13012b260768c18957f03bc0788bfc956b322c62680f31801264e05780ab13252ace1b89060930313742718980954b0344421471b86c20674707871b067d2a7e2bc856d0ca529ae0ec81df14d5253627784e312992a461a490cd0d2129ae2c385752155283e80383491bfd26d62a383710dd3155c37481c492df13bc4b7497989c6283a4b7c4e312dd256600880050269071e2a58141038d231e78b8e0115e51d362c285730cb10a6e05985f50535089e7d88f810e45081e325822682a3054410382e48e2f2454230410d821a1c5c55a410d8c920432019c0290065038643a80e10b11059e0308166836702ec09281b28e3f0b641884719806e39ea34dc0071d111a4e003800501c51a3e6fc90430a390386363801b01c11a0e31f829485af0dd416b42659f4a047c1328fc285a714f409282d28d03051c4bc45e58e161e02199c34905d63d6c3608e6086470344051874c821b191c55440a3813e1892001c003021a028c1c3816b156e2afc5ad83910e6e37241918f6516b90c8e55b83431f2227b4597410d8006028c1c3816b156e2afc5ad834307221cdc6e48a6d021a2d747d886430e4617ac191410d8be60432154c34305510c8e3128fa5013e042c18f42d3817a06d2132cfd514a9091e1a1838e83eb0d2434941e38cae354a086c6490d1d028e19985e51602000c141828112b21c8c2f58fb10c8605ac34d8ad901460c3c312809f14da2adc5498a29136a0d2c112828903362e5c79040a395b21a6c0b58a6d156e231c4658a931452)))) (q (q (ReplayFast.packedGroup 6 0x1622459c08901060082458c091007a0032455d0511f6d229629b855106d206dc79f8fd51a0a0734048800c914334d464a80f118451b061a48b0085b70d247a986c105b5226e0208455078616a434e45e38bc60254214400d801a374a095c00d025522160068afc91070034831471b801a1c6a440c00d2055052e006814a84cb00341324425801a109242fc00d14a908de00682368f4f00343d3415f801a057a423c00d1f9d04de00681368b1300342c44021801a00821f9c3f3214d0bce2da804f004e211c0ff885f05e601ea42fc5911e061b12423c04f0b22009c37f87031c8a0b9c0f482f900f520f612c866a905b013c79b87fe90431a84001481381e2399a3dcced91e091eae3d58c1707be30523d5c3f707d634423a2c03b0779114e2298b8e8b7f404c5c745b98d0e143c28a85cd1d4913467a384ca80a301443e78fe080a32e9410e805088a72e641508bae85a30b442298a330be228e2229c5f70be62a82168caa3147617d455c4051974a1f3c0288b6720261a1c19583310d0a0cdc10782d116ea1eac39282bf0b82170c78d82e116d22b12168c67b16cd01465d287cf041e404c02882d10b7e114c5e442d1a0262ef45df833b06620cdc1fe83f707d633845e08bc50d9639b42d087b9130e2e1413d8bc705c22f2c13182d11081114e8098bbd009e2efc28c850f0a0e14542688bc10b4216e45e1807f08a62f2a2dcd013177a2efc19883370f72261c1708bcb05a2217a028cba50f9e083c01387450b7e01443dc881310422f642dc8bd0904319d45cc481397ae2f3c5fd8eb1122a39ca3dcc331066e3b5416f8f808def220c2f9888480a32e64013805117d22f342dccf150dee3ac2028c02700a205cc36286c31c8a397c78a85b9179e114c5fd45bf974a2eec3e786850e4a1a8c2df82810f711d163a283eb17411d165d28ec907ee2e72219cdf30e8a10ca3ffc04f1d791f760138ef903a6097c72947cf9fea2eea3e0cb3b151e18645aa47b9a04e29ea3a6c5c10cc9017601c805d030e023a1c9c48307251b1e1b883470a4e0eb683381ac802b11544b0869c801b00341d6882d002a23343e788bd0a423c8445844d3868e3c221d6c015119a0eb426987fe801b003444045858a0e143c2b143ad802a0eb22b9c3790ae5160617e8e54801b0a0c006457b99f635341318c948ae70bf4789400d802a00341d6c7dd1199006e62d8cdf04863492006c7c1001a0d6c140830f002a1a8485c857b0b0216142b980e121760eb46a78d2b0f72325a006c35b0d8e003400d86250a7e3e9c063844f0e9a1a723e0c2810d8e11dc00a88cd0f8240643ffc4dd11891f063ff87cf102620f43e0879c8d8f00544668eb3217616042bd8573075a161400d8d211a620a043638c8b08d622c23dcc46b1042211c06887b891270dc4579488d9aaa35043368d5291130dbc1c748599f6a3eca14dc3510535213638881c4904f17d47e8480d86e213da404c13d1999200e29383471ecd1ffe293852110051fe63258f868fbb13bc27187dc89a70eb42a9814f1f9a134a3e2c47b1f0918563608fdc83770da40dd44599f2217c43d4875508710ec6354800285af0a24176865f05ad0ebe1a48f7687570d3c7b542db869241aa0dac28b05fa0de416f401f81b232b200ac7cf075606d422c8415003e1a141d58459092218541d584590922007c3fc8015075e0b6c0ce819f1162226c4168b7b10250ebe29b8685002a0ebc1d8801b0a3a1894458889b0aa2204c07187c510591fe6006801b018e3d940624615802a003430a8e790f3d1f1605690888f3f0b6c85b43ab875a0eac22c8419043a06d23a1c54f099106d60da88890e86007e00f88d88e870eac1d68417075e0ec434285370ff21f14455879f104e067c3a1479f802a006c0de80d301c62e043cf47f98b020eac1d684170af6187429b86850922106c3fc87cf0f3e067c7f38b8101a620b23fcc88d0f721a1400687ff0c2a067473c87f916f91ffe44685810ae63fac30482591eca31a43fcc0ad0ffd1f0641680d110991ec614489468c8b153c265454386fa3cba233c6850d4506d60da84670a861ec2233c7c107560eb42a18411036a119c1f48be10c2a2bb2233c3db0f8206d41d583ad17b62f742338644836b0fbc1fa83df0f8206d41ed83ad075608742088be708ce362a3e0c1b5075608743e083df07d236223e0c3ad075635fc1fa8d908f7f154429c85608f630eb41d587b11af20fec6bb47b187d20f8c6c047438aa21472302c3831f7d165e28081b688cf185424b41b587560eb40da854308cb0fac20083f71af110c61ef83e9185d06d62b9857b07b60eb421883df036910c62b9857b07b60eac1d68c2b07d2177c617425b87ea30da0dac3f50bbe30da00fc01f0d1616042b98597036a14d429c86050ff220242f88d2f08f61ffa0dac5970d16007c22c87bf0b0215ec2af8e7d0c3a153c21881b504b61d0c6a641b58b0215ec30e83ad0756106469381b508ce1ec464441b58b0215cc1d688ab0ffe22943148cb71a4a236c0da425b88ca12d445241b5836a096c0db446588ca118c3d88c908f7f0eb4690855f0a9e10c469a84b511891ec600a905e8e87118c45845978b2e116622c88888b2f124444d868b003e165c24885810ae618143a185f111a51e7e2c0857b0c3a0eb400a83af0762006c30a851d1a56) (q (ReplayFast.packedGroup 6 0x2f7c40087370c86192436f885d0f22042c163835f1076090c674481985e2219a3ddc7c71e9e1eea405c35f04b920161928a6a8c2b0d2417b86150e811a4629286909003431c1c647f5868e22f23f7c7370dbe1f9c86188b88fb70dc41b688188fb3218c50788648fa31494548461d8c3a1f443ed461d8c3a1f6442b41bb8a7e06ea3f1c54719311f863248b668fab0df41ae8e0e8fa31f5408d87d08fb3044c40047d38aa2004c00c8e17039a0e0c07241f983f220a23b2c5351ebd196e6758d0f053e196a11bc85d046e41cc43343c7908621dc2c1857d0026006429a8e7d01ca188443784911f82035430c886b1c720f1c4394725901617cc3f5471781a6422a37bc3711051196e150903c8c3b045408b87ee835f066c2a681ae88a712442ae41f780160064061845103ed08de43e82eb10cd07e63e59041115906be2108e4a80e312442b240558dca09ea018c19d0d0a0da4707401b8062015400d8643043a1dea00dc03103b6077c00d82df1b322da200dc1d903b600c402a801b059601c46298c5518ae2ff42cc82a1004e07a437a86f90dfa0b9c75a8e7318b6319c76a812b87b63ac2038c03100aa190c00580130032030c09580710c3a07640058019018601c432181af050a114c23441af8c9206742be85750b0e077c0ec837f050221ec17b8b9919ba08dc15281af196901c60ce868506d211a437b405596d6015400d8575001607742c3801900e2030c5bf8b7d0ec901c60ed803103be0b842ba85871fb206742ba800b03ba004c0ef80190e360cfc1b48e9080ab002c00c801b18ca030c5d78469175a1f4c00c800b0062004c00d8c65018604ac5d784691a160154038837f10ea324c0fc82f7154a206a0fcc81701a220fa038c0550032002c009812b175e11a40ec8ce71a162eb40ed81dd03be0b7c19f8139035e32f414f882f10a2216c40b837115e62a4439a84f31be1015600c800b002604ac5d7846903b2339c6858bad03b607740ef838120120cfc0d78cbd053e214417d87d48063006c2ba81db001607742c381df00320b2c17f830700e2030c0ce865b0fb219545d78cf900620e0419f81af197a086c10c8d3d184216d4027871703fd00c62ba858705fe1f6432a865b00320b2c00d8303060e01c4009828506fe038c0ec8ce70016006406181dd175e06740ef833f035e32f4018825f03b633e406385830aea324c02a821b043207e469e8c210c0e1bfc2c885b51a8a388c72288b50e4a3fe40788d330436113469e8ec71a351f6600580190596006c17f830700e2030c00e876a8cb7002c00c82cb00360bfc181830700e2030c0ce865b0d0a1f4e1b486f7911e383a32dc2ff025b04b430ecb6710b504b632488d480e304b431280708a1320bc324883880e315d42c3865518ca187432d850900e208645fe465b83b2314c005801d054a04cc628461d8faa19243f1412d83b2314c2ba800b003a161c0968c5100621424152865918c914260ed8c5503b2314c10d821918be2ff42c885b5009e40da234c19d15f9006e2348509037a21d400d861d190e0344424461d88d20c0c142450988d220ec05580af013e004c00c850901ca20a40cf90491a0a140428785411c1e0d04407809f0c4a282443e88d5115a2124464836f0906149421e45b381da3092284c32507021fa42d9881c88d30dfc2c1857d03b60774009801908d2038c30e827a88d320ec05780ab013e077c4fe880f0fea225a054cab30721006e41d82e903b6077c165865b16d60b8416f8b8f03b21f645bd80a90156027c00581dd0026077c5c2833f0fa611a40478ed5003614241218c110e4a01cc37b47258fc217cc3f1450985d215f40ed81d919ca33d475a86ff1c8a3c546a28725165911a60ee8b8503be07643ec833f0a1211a23eccb8d04862e9a234c0ab015e027c1a087d30fb21fd400981d90032201c40585f3191e34bc77e84911a860f643fd8805003611a47014509970a02ac057809f03ba077c23b8509067e1f643fa8807090a1fea3fac00b003a14f43d247d98fea1f641b0835b10a60bd44364509833a14243fa4b8f8cb62dac5bd80ab0b0615d40098b850c0e1f4c8438e0e96f702ac0768b7b0b0615d40ee81df170a0cfc3e9860703b22e3c1218c11043a36da3e9c36306d20d743f787d305ea1fca5c7cc1d043a19f469c4b858b0615d40ec8685171e181c1218ba896f7067c0ce8b758fd2034c3fd4b6b86fe2da61bc8284911f0dfc142465b8cb602ac407465b813e3e5c312865b111e216c32588b6911f027c7cb82e903b6077c80480af0026076400c8b69111e2dac60880ed01c6320a447c8530c9a223a5b5c1db03be14f472781b9030e0c9416f4b6985422d9e32388568cb7027c7cb85750b0e189432d858303b2339c12186071a892bf61bc835b1c1d2bb61bf827a8fa71f4405587d288e711ec2394a5b84023952492c48f0906296a481c0af015a2692480c6750cde35ca47ec92511fa24042f88902958b123c2418a1c957310c46154aa3801e00140624aa19ee6070a52ac531015a36ea356c67f0a561ab251dc37120ca326251cc3831a09234e1c188d292c3167c714494786b614e479f81b71dd222c4796491586923dc41c748d982161b7c3c848d38aa2341400681cc919b370c66348c5868e433a45ecedf210122d6013804f1fe207fa31fc5c10c7e) (ReplayFast.packedGroup 6 0x1f2c234807f04c507de1758289055101fe0fc8625013e00c403f8237068a07e4018836900fe0a3c241874103ed0a3e0fc803100fe20d43a08f64846f0dac1c787351b8608dc14788a7103e123c7b3852111390a3e1b59041105108de39d86d307060c7a0fcc80f046e0774342828f078e0e0c0ef819f067e0d9c00d800b0032030c1a0826303b6149c0fc80c518aa06b436f87370eea0e441c78393059a2182062c5270156031441a892506da151421e43c788d2098c1e387e90a8e184c5ba8dc68c2711a41a287eb04fa0a3a1e3c46904c6149c1a383c70d8e06b441286df0eea36cc40f43c788d2098c0ee81d9013e02b4055846b078e2072235c34706e2151c401838f01de4182234c23704c6138c43843c7902a0d9c3dd428f846e01fc1478e7b05090a3e11b828f078e21f2147c28f10f9098e03f88c883ef18942c1857503ee3d948228608846f0a0411b8829046e098c424887501a20e5c64b4263846e21d41ae86850b0615f40ed8e0f0c3e21245c88b8104c62eaa1c2c3471b6107de39181f6863f23244568849090627020fcc7f310663ef443740c58fe202ac418407f88d20314018831f00fe0e0c1bf87d706d607e203fc0c500620e141c085870afa199c2c1861f00fe21221c2c469063e0314018836b0fce0bec0fcc1f907210c7e2348387018a00c4309831f070638bc142431f88d20314309831f00620e1c1c28e2f00350c7e062803106fe03147d4885d117211a40628fa90b0e0da430985370d3a17ac7d28625013e0054018836b0c960d0c7d4884f0b0e15f4333810b03b607646858d1b1aa2339c67c838d031a06242cd85bb0e6e308466982d5063e22d2234c4690d3e21f2234c87d018a0da401886850b0615f42c38469046e0dec333861f10ea11aa309c5750b0e3ea432c43c786de21220c5c48b0c26420a062c18b018a18a41e3869f06ba29a21e3c0130032038c37286d503ba076400d861d06ce097430183c68dab076c0ee8aec878f004c00c80e30daa313405683c710d91b5637281db0f6602b462a8c6304c62122314c5870afa199c37280130032062c07181db03ba18a413d836b06f621f43ed880e8c531b9400980190316038c34283c710fa1a7c1ae846b83b62ee464b8d551a9e33f47078263072a42c442043c78dca004c00c80e30dee1f6c30e428f851e203a0c5c5510a6e062c2af4237833e1a143ea418b88ee15440cf80c50a6e1a140ee81df0ac21a7c0c5823706ce381c19f880f06d621f4147c347071e1cdc36f9083112d08de34f819f0d0a0a1451c8383019a383c1a08363003621f4407883b046e02ac36a418b833e1a140ee81df03b21a5434b825d1bc20cfa062c5370d0a15f42ba800b03ba004c0ef8019013e030c0fb80c506ce180c34f846b051e11dc0e784910bbe38e42328411067e0dac31483830fa615f40098e390016077c0ec87ab01f6023c0c581870da60f1c15f873b048e2172314c0130dca0064071887d01f609f4369861d0e7613da147c1f70016006406280c30c061a1429b869f06ce11ac2af850d0ab20a3a235c6e500160064062857d03ba004c2c381df089a1f1c28885510a9e0cfc071887d0cca0dac31480130afa38c469a8d311916348425a846b114518a6009857d1c62006407186e50fc2324464a8c89191e12d431488be8fc32dd43edc347071e07e639a8dc303f11f1e0058019018a11342af407f8aa200c41be853f04be1a140cf85830aea076c00580130b0e006407287d30af60a144f68e2f08523a0c28e8cef097a196403f90c119ee34646938e711a1101fe12f8013003203947e087d30aa200c41be83810a7e1a140cf85830aea076c2c3828513da38bc214851d097a39f432c849321820f6c3e38c87190a01fc64447c783b60354131886f0fae33b23ddc60304b91d061cb86a88e231f8c06887108c3b201c3f687e91bb21fea240c48110050c6629b8e7c854b0d542928db1054a2a42171c2e30e82203c18c88d50f8e18743dd881b10751eee3dd87d785f60bc43eb47bb83b607644028325215e1eec405461d91aa0b8c30e880e8f8f2354171880f0c3a235418c87e1101d1eee1b686f702c2219a18cc2e905c6203c3f7839085c71d04421880f05c60c0418c82e9068e15d42c386530f8e22dc299838d0e6e1b7c6e481ab021620fc41b8db90f751f1e2ba85870ca61d04421880f05c60c0418c82e9068e14b41c687370dbe06ac085883f0fb620e46dc87c68fb7203c3a0884305c60ba41808a0f06330dac7df87da85c70ba4096834705c622dc400836b06e23efc41142e3868e0b8c42d8969040e1b7c18c8f2685c70d1c40082e306d60dc47df88169087210c3a08845101d213e17b82f1109d211646a884506d60dc47df8828908b14cc0968a90908723540ed874114d60c945cb8fbf0fb6203c0ec880b8a660d1c1c7880b15211ece422881d01a21eca3f0c35f100918763f0861d207920fe0ef81d91da5206617f8a5a9017190c39b88d9058920160ef81d909530b0425482be8e83203c40c85870afa199446a88c30e82076c0ef82e905ee0b84402885c8e8314cc0ee81d9103620ec41f86df1b923b6c7f28741013e17ac405885c907f0d1c39b8fdd10523d6427087e6903714cc45587ca9033161c2be8665101e0d1c0ef81d911aa230c43388190a660db432f84d31b76))) (q (ReplayFast.packedGroup 6 0x12e0168c23004a34fc0118d1d00963a9c65f82dd1e4a319c0b8818302f200f4686878f19a901d60168c23004a34fc0118d1d00961d2436486b71e4a060c6868d550422082c1ce8ce90fba33ea023c597039900d60128d3f0bc604ac6948035008e008c68e80251a7e163c0b9802d184601d471180791a8e17643c186fd00523fdc2158e45042233a472e81e9047a17dc14b820b1626126467d838d0fb901e603c8d51004a34fc0118d1d005a308c01480751c463fdc21580f31aa901e60168c23004634747ca8074808f00940238d3e806b00d46aa40478b6a0f9a01ac02d1846008c68e80251a7e00a403a8e231fee34d42178c671cb2351c0b9842b1d8e163c0238d4d0b6217643c382e700f2325401a8fef19d100d672280231a3a009469f858f03d2192c6a886950069011e0118d1d005a308c01480751c46009469f8d351cb2351c0b9812b1a52163c76b8797192a22846a8804b0cf23434023878882e7009469f80231a3a00b4611802900ea388c7fb842b1d8e39142c781731a6a10bc3158e5918ce35346a38d5504b217843cb86091aa2169c32581e919d105ce0168c2300ea009469f80231a3a00a47118f011fed04ae0128d3f0046347401683b7184503ce34a8ec280eb1bfc362802d1846008c68e80251a7e163c33b867d1aa234346aa861d073a01ac79287b902e232fc15b820b062233ec16581fe80d7013c1ff4047804a187469f40359c46391401a8e5d085608f430640338afe1822016c29f004b079402383c9041e33ec02780231a3a00a45d88bb50b3600940198cbf005a1b143618e231c8a1bf472f8035200239740f48f150a5208f414c829d00d634d403a86cb1a523aec75a8e6b1cde0894166849d0a92108439740759aa2167c11e80231a3a00d421590011cbe1bf41078cfb0b3607541d18bb1176a325403a807d1a8e00bc11f85ef18ce42147218d290b7a3aec73586af04c21274398822c80eb33ec6a6857b1e2101ae0118d1d006a10ac1078cfb009e00a421983f318ce351c01e8ed1107a35347568c94805b083c67d80231a3a00940148eb0804b008c1fb8d1c8047009469f802303c9009601186131845008e0128ce90046085469f4025804634fc0168d29080a01ac67d8f1919aa05e401280f31c81009601280231a7e00b4694806b080a3c6c6a88027025634d403a821b05423432095c025004634fc0168d2900d633ec02784051e36354401383fd00f61b147228f15008f086c686402d805a33ec011820f1a7d00b601280231a7e1684022802d1a6a103c1e0402d804e1d2c2de8cd503fa3254030802c80831664013817305423cc2011c02308c233ea011c02308c6010436186fd1df2097c3628e450046009c0e9823d1aaa0e741424041809e0b3c1ed806f004a011c67480270ffe01ec0b8804102f2335412080ff008a113422487a51a01010669a80411141011e1088023859e0f6c0128d0d05e633a4023802318ce094c2d58620808f009436186fd1d9a19e466a8d5101fe400c2d589ed008d008e011812a8483400c12044618cfa187a167c0251e36090203bc44d1e5500962b48d0d08c601dc69f85691a1a18741678c23197e00945d88bb50b2218a467d804f08c21c9c36286c30272391437e818f03d207fc14b82cb06220e746aa46298ad2187e1058d0c8c3b16d41ff456980ee19f469f4463842233a21ffc20b19f50f9e7198cfa859f01dc14fc6131a7d090633b8d5083fb0f9c409407780ee079610e8c2280ef090464a8cbf00de00940bf821b042a083c686819719d20a7c03a8d3511420ff403b8d29080a238203accfb192a012c3bc8c6700ea1b143618e450dfa07940f481e7047a15a46a381fd1fc615ea03bc04b00ee1b0c72f8eef059d0906120806319f603cc1e4424184820f2610a8ce884830904167c20f19f509061208d290d9600b469a42418b4200b469a8779081e319c1208d4703ce1bd437e8ebb04be039400383c08483103c72340f3843a308c013806100ca33543a58d28805b010469f821d18460ff40208d3f043a308c10d8d0d0306009c027807b0d8a1b0c72286fd1cbe3c546a880f3197e3c6c2028d290e9e3aec7378091005903ce0208d3f0436343410e8c23004e013c0c1807b0d86397c3628e45053e07a42b485950f5e351c12f8ec91a5239bc231861c805b097c2318c671a9a00b47628d46808303cc63380910c6a351c316824118460fec02d80410b6a16442ec87850f06391437e8f0f1a52101c04782191a1a366c167861e848303cc63380910c6a351c3168591019a2ec45da802707fe3f6c73487850f06097c72286fd03a607a4120823f1dce0f2469480651d1503ce0668bb1176a184c611804f07fe03cc78f882c8c4319e46a8461f997e061c66a461d9d8a3532309c2190bc719f4686458186d22f9227ec3050cd110c61f5843088d3077c31f403180622292223c3790b01109622385e2878f3bfc212438d86ba381219ac36f09f90a3619a828c83df0c340f7434185ee02a218fc369208a1c8a147c8cd0ee5098e171887c83f31a14500412d84be160c2be862103f2353a00ec87d03b633f41b583250afa15d4009801d0b0e077c0ec834910920e0c1bf86671aaa194c6a9812d14d60b1c174810b071a1cdc36f8791101e049c0b28cd705aa1f6211bc07f0d4507e630c88ac80ff) (q (ReplayFast.packedGroup 6 0xfe623586c686ab09fc533404b8c92012a033c57300ce111a0f3c5391e7e06dc01e838103ce024468241eb8a9a186406c8cc71c7a11ca0d6c8c70bea02cc78b831b20da425205ac35f03d60a2c254402b8dbe372411f83550a661e440d68f9101fa00ac05a43b987723f1a1d4c5a9077508fe1d4823e87e708d409643e786e236ea1edc61906ee3e621e4c11305f237da1c6c37d0aa60e342a143c79bf607da1d2c44d05e50e8e1b483a51f760e8c0dd43b782a6189405ec0b9017a00821dac59f0b3a16021d4c4e311750e9e048818f20fa00dc01043a5808a3c6c7bc8580874711542c043998aa6150c1be86251f4a0e3600581cc863b12840ac81231d350c661c180c503910bce1b4853f113606ec0229003078616942c0406586fa0194754423f847e232a173c69f08a1050e16a814285c714dc34f856085bb14d45b2855e859b014428e41d386ca36f405b81b70176074a161c3bd0776001478542a58cd2000214cc03b00be023a11fc23f09ce22ea11fc23f110d09a623d846c84c33a7c747856484830bbc3fa423f91a21f34457823f054a090414c826108ee0e941d3881100620dac1c0838310d2212c17880d50c3211c43b1873f0e3a09a47304261848208fc2488260853308fc24888990482235c1a4852f058508fe11f882b06320a62130c261059a226214cc29911ad0b3e334801e85870e8c1d3848b0be23db47c8429985320a94776881085430bc45074241854221fc46b824105330a942a8827105310a9611f882a848308fc120882a854321fc11f882b04af1a7c29b8592848305cc408423f859e124423b823f054a1f3429b819b07460b0c43f8899048222bc18e8f9304ae17ac3ae82a10ea6204421c809f14110b3e11f82a510fe1a7c2b242cd87460e9c841853110a90b0e1d283a708ee090445787cd01a638fc82042a5915e09041b883a5074e23443e680d32082121471f42a187520e9c29880ad1c950a7e39a82fb06923f7214ec52f0be22452132c53508a508fe46b8265033608fc1388541053a0a7c7a6810b117619fc1d183a9074e14ac32384ae853f19fc0cd83a9074e2044299872d0f423d3c45d429d91ae099411f84911d2d0a6644c8355074623443e6848b053108fe120823f04c3098414e8895090a1ed214ec47d08f61f0a130c88b1152122c3db423f83360ea41d382611116095c11f86ad0eb9098633f819b07460ea41d3852f0e5a1d4421a84370be2027c43c8f4104c10996132856507460e9469584031a3d0a66056845884e314d471a4265870e1a8a131c3471409098613085330a5e1fda130c67f03360ea41d384ff0ece1b9c35d825711161edc85987fc84af0e941d3846f01a61f32120c54d115d08fe33f819b07520e941d38891113e1ef4297854d01a63d0c3b3423d86ae24d211bc23701aa034450e4237950a034c4fa422d85aa22d20e8c0c503a108461618b3283fb17ec03541fb8a6e1a72097c03d0ad604ba0f3c551025a07320f2c5570a8e077e2718a2483bb0da45c541db808a0f020ecc4b51a4d002e00588b083ab002c45941d38016234a0b9c00b128d057e0058770801b002c006414b8016261a09bc00b0d1d04b600588808257002c0a540e380160992070c00b078d0316005885e80ff002c0af407b8016211a03cc00b0f4d01d6005813680d7002c2c440218016008202bc0571d71019628081cc80ab14e474f401f8cbe000200ec619003d006e7d988591b3a0fe462040198a4a0e4a009c48f1ea9002e467800b00fe2352005c07f00aa1a8c00580550f9601fc00982630006123c43e81d919d62eec5dc81db19fa15f42ba858703be203c096801d1c1e0934442825718d221746a481e70cb60a9437a82e906da1bf41c881fb0e7616d42db8f62802701fc02a800b033a0d94096801d20fd002e02a807f050a006c032825f00160774009801900d617cc03a801d17761c6a03ac5750b0e19542848d5280d715d42c186071a91019602a82368037015403f87cb00160064061801b0d560b8c41990210fe5006e032834905c6006a032c5750b06181c41987f30be602ac63c401b8aea160c30380030036352463485f30e4a0314419405580fe01541ac835b06ae0e6c1cc85750b06181c0ec8d490be61c9432d882e80ab01940358e0f0a1e0a0402a8019209220a2035c055033e20a202ac06b00ca06f4009801901c6076c0ee805480d706f403287cb0b0615f42ba858701c221240688b811706383a032c5870aea160c1be857d06f603841cb87cb00fe0a0c30388291092034465485f31075012e17b83ae806b0e0c0fc402f992e16cc634402d87ee306a014c53b0d3900960f88882804701a47184001804a34fc0118d1d07ea00940008023005a106c01a4001804a34fc000861d0bc500060118d1d005a308c01480251a7e000437f87031c460b9c763867d09d63434035807a8003009469f802d184619dc6a8804b192a0194017807518ce00040b8818302f205fc6868cd5197e0adc10580ff19f63be412f80e5000e04ca03ac02d1846009469f82711d160ed467d402f804634740168c230052009469f86c505ce388c3c38ff71bd210ac6aa80f31a8e00bc3138c671df63532025c0251a7e008c68e802d184600a433b8d5100ea3fdc215804b0d8a0b9c72287871bd219f46aa8d0d01e6351c2fa81d308c5) (ReplayFast.packedGroup 6 0x27c159429385261d321d6c019009e004449c853f1412027c34f828105650d5682a809300670cfc1588f390b0215c40194295809e0a54008828114ce2d545138a8f0c1e2cea159cb53144e2a3c5aa848f0e210a5600c8f650032013c4f6853f1412004449c869f052a09fc5a9809f05661c44277895e856713bc4a74295895e0ffc5a84011803214fc027837d1faa28241ae8011008e0a5405c80bd02563da214ac04f0032004449c81730a7e3aa415982951412077484284950ad63a8c3348e5116ed0ace202858f16a1004600c804f0a7e05cc7548fd512720044099898102d5004600c853f009e2824754837d033a0d74342801101fe040475182b321590a560278173127227b424a827f06aa2d52128cfa30ac9013e5aa8afb1272094402789d5068e11b2131c0ab1f5d06a62a68590809f094457d893904c606a400c89d5168a013c533852d1b7215f47ac823f1309013e3018e0706ce27545a28551033e013c1c1822f03f218ec11f89851eb228e40e680dd028a04ac6fa8294847f0bec088d0512185013e59d848511820d1c5a2852d0f82118c547838f075a035439a87370e7602840538dd50dbe1b4c3ca8267210206ac07c8631009e044411f43ad93aa2d141a3852d0759098e5aa8afb035224e41288b2908d6098c4ea8455130911ae28489d484a32bec49c81a900320944229857308d509460d480190f82188c1288031070219a400086710cea34ec10d8d0884a324e40738251192111ae59d8a2701463eba229c3830061098e4ea8573144e098c59d443589c6297a0d4c1a916a50c7e05d8020862f175430d878d1e4906a65aa8317003224e424781a9086a39ec24c8b2913aa420c36f877508a506a618b8019127226cc7e5875f148e06a473d8ae283530c5c4d9893903522baa18bcb55127200643548317091e0c7a18bc939062e2bec533858916510c5e13e828516aa24e44f6846a8353149c1c987730eea1b7c3a985450a4e0664056844303521dbc21083170e5a12945784591868a40c22c7c485167116261a2848f0a4602bc2fa858f202e13ec21d87590e7e1c4c2c4458f868a1dd43be870b0e7e1626124831b15e5092605785f5049113fe30c8e94820f18f408384a2895312543548d368933149c29189be88e71df4238c73f134d0bb630c8472840f0a24176820686830e0c11783650366011c18c80c5025642d46e84047828a047c023423f8bae08fa00ccb5706820a0400c44598ae23bc20fac5350ab212441664097954639da00cc4a9003211c422c89390aa2025c5aa827114ce2c343b485d70be612346e5409783ea00641a084710aa209c40288f5908b2025c5588ad509321ec45a240978aa214d4796835906fa067c8248099012e0a3419f447192721624141834088b30d041408019068211644ea801903ea3ea432b8fa90b2224e407382510c461f04655445982e627521a0c01903ea24e457d8349068211b42998f590afa13fa22acf590afa146c594434195f607d400c84591272115423889d512723ea459d8a2706822ac2238c551070637440e680dd02560b4c4ea445588e215cc4ea8fa908aa164454844718b1e074c4ea446d967637b4513434181a615341a0445995f611b439b8dc9200e2d1222ac52b0a5e2c7221bc2f11cc10a8e2458470803300641c3845480332d4c57d834903ea24e429280191b3e15cc21e87d1071e122439a8dc3144e2ca42c881c51dfe03bc36389d4803300640cf8afb127214941a486a7080a2eec2298d37167610dc3ba877d092a151436f8dc90e7e27b421e89d50f221a441c8857d054611622c8cab10c9a2d1200ccb5315f624e4236873d0ec200620d9c365036515ae1ad856a8b1f2cec5338733165115ae5d9856b1f8516265338b291f3e2a3a2c3c0bd1b7d115622a828115f5160e24690788a77138c5a141d78a76075a2bdc5250aae382c27a449995aa0bb45584251893227c406a8a188497092c128833e8ad7140482945698a8e1afc3f144558d421152257c48f164911ae24a83559632188c3e08d3083eb2d5c4c284af06aa24e40fa857314ce15ec57941f5886615ac257856906aa24e453381f520161cdc36f902313a907d62a8819f01c211ac39b8dc916aa17cc5a2852b03e915ae257835512722ca43cc8a6688d711ac1c844af8ad627b4257457d86da2b522bac6871cad15ae1aa856b0ae624e45138575053d15ee39a8a270aeb370c8208b3a8ae70dc4513456b8ad20d5449c843303a627542848b2883a714e40e9456986aa2a3c1b782fb141e2d122a1c387050908fe11f86b08a7708fc35a450994c2420a27fca910c8e2d1218ac0d50c320c521aac355130912d6056847086ab0d54257c9d50ca22d1218ac5f109161b6c31783150626375a237cdb51db50d562378afb08660d5449c8a2716aa3d044f6809f14ce2cec7d78717063617943684355895224e45948b3b0e660d52254c939144e039c31187c11922126606880d3150111c606880f70d9e1b446e187531ea23262237c46f08650d861b081e688df05cc57d446d98fa2a3a235c2f51561118e1b78a8e88c303146fe44599bde2ac222ac6230f82353a229c393167510d621a89d4886710cc5a9444995ca000221bcb3b14ce2d542a28012886b2cec7de8a66886713bc4c2440589062cea1ffc48f09122c9a00cc0191675))))) (q (q (q (ReplayFast.packedGroup 6 0x92421c80f701f618cc3178229019e0c5a212c97b12ba06b44a442cf931a25ec13e822312e61b1c1b3896511d2122c212895303ce25ac6de82f1013e032c0668e1701760b3c00840a38146032a2e3c5c70d93000433786711a791b1e4b289731292426c47446119b020fdc61e41f9845e0dfc0fc44b58c46353c1ffc3ff12c90d262328ab8854714c425a4223931225ec111898f05462574474873312fd0a8e4bd898d05460d240b9895286930d244c742a384fe263c2f8852f0c223d0404f8965054623a2308c9490c82237c0f588e2869323a432089488447088c4c4897312f626344c783491f221eb439f8c7d12ca0a741b8895303a623a43cc895c844725ec4a4898d131e190447441d18c22088a096c12d03a11b1617f90ae8bdf0bf477b447988f217ba2c7c2350b1d1b0e1a2834314790fce1f989c88d7f3a340d381328d770a0451845099faa3a347d2401f8cd2007c560413f827e04f450144af891e1d7a0f9c50909de07cc35d8159095e23a47de873312923f544c746bb8566257235bc345068623ea284c94d0a8e13bc29182b30a12155c3ba898d11d225743a985f5015e40ec4bf45f793ce17dc51546b591fa34ba341c2010441163e1bf89348af723ac05988f0890f11e42438a1c89eb17d44ed44e58bee2d7a236c54514b910960f5897e83e711b40f98489084907ce34181f309ca163c05784f509de258a27ac5230af513960f982b309de25520f9c52303e61a0c2c7856905661ad47cf80af0d6e154c7be80cd01ee1b4436987531b921ddc2ab84fb087617d427a84e516951ade27789508d6b0acc358c4e314c91abe05789908bcf179c21444f592b613d44c546ad8be217d44f4468388aa1a0a355c90311de02cc48246838aaa125434180e7069a322a341c55503e6125415983990192188c34186ab15291a0e3568d3118ba1a0c0578a6e8d5b23bc482829b127d1aae54489a9104e28c2341c61913960a6c52e45e78bce0cfa284c4870912239a1e4c47b0a110d36266868285730d341e442af85720aba1dbc149076d08f61bc823c8b130dc42c444078566115a14cc40705311a9e1bf88188d3b0c2432b468f86e22a82070c19d01c112661b7837113f107ce34781f288ab126422a41f3963607cc24184548d1f07cc244845483e707cc34746918a8a287a0f9c4ef0d2225cc0f98953136a03644bf42338a8a2872118c231046610a22f7c3770bdd0b1e16385eb203915ee2bd84f50bee13ec7a246918a4614844bb468f89de25922f0c36f15e5142630c850883e73f340f945098bea18ba213c3451cc101fe03f81ca847329bc2f88a7083e70acc0f98455123a178411c8545124610f42ab83450efa40a446e423989de238a0f9c499056625bc2848dff095e15141c9843d0efa0d1439f895d1b52290a021c427047100fe0f98043007e06ea341c90f11f20364498467d8b86132231fcdc30c7e243a32dc647126d195601d83c28c7f24c466388f88c7704c465e45bb876a177a116c5bb045918a631484ce8c6b0de42ba462d879a1704267462b8ae23872159c283056518a624f86668c4308c404e406d879e01b230fce331e8e0b9230dc5270a422742303c0d10c35133626680d10c0d133650f80d513f109ae19f826b0d0613320c0c1972006106a0b6c16d180a0604609461d8ada3bd228bc51704d5186e0698a868c27068437d460992ca034406a894a84d71454135833e8c0f034c54445fb88020fd461642a98c860aa22ecc5d91a8117be06c85aa85670acc18e428f851e36ca159c2b30b2d17861b6836f120d16261b68a02856709f415983470a4e11ac1c9877d0e7e22243ba86df210637242aa86a914fa11442c444a98b86133a159c4a90bc20acc2aa86a908a22be41c987750bcb37244ef900713a112a62f084830aaa12a22f1c4e3155d178615989ca8bb30f8469545d58dbe2bdc54d8969136d16f63528d52806b08bc01a45b786de091a2dac1a115fd16ce01d8045031d16c61b882468b57151c37445a781a2034c53f459d8bfa3c8c2c04099813210a20b1c2211e52106a0adc16302b60082159c2b30b2d166e2818f0c8b2f138c49b45918ada17041e1841a8b1f138c27788e4855f404c15740bb816e02ea2bec57d12d60bac4b34589951a401c54b4499890612620e8c38303a115f617782f5153115ce2478483167d02ee05d807e8ad708cc12e446382a6118a18fc0b7063d1426291846d89de25ea159c9ed08da0acc18e8f2108d512be27784e312f907e614881f8894b017c376449989122c6a159c2b3074f13bc1a0c4e313050c762718af682b3154c1c18dd1039a056406242b393da1554159848f09510ace4f682b3140e285451284890a4607943ba877d0e42372439f9007145e3e947d3810b13fe0bdc1a187f8856727b42a9814f1f8212643be873f094a0e9c18e8341056629cc63e8abc874f3f040a78a9b063b0c7409383a71f2d12964f684990efa1cfc7df836b048e2c0a24cc46b072611b62718523164511ae2718b368567155435482b288c7052401044559252109623c8930880b00840ea8faa87ff18644bf43ad85120bac39442b3833e14fc31287231f6210943008e2a852b0064027869f08ae2d4a008c019075a3ec4027853f1c4e0a546f5801112720acc1ff82511e650ffe00c83ad1ec90ace29f8a090502) (q (ReplayFast.packedGroup 6 0x7de3ae89f883e719243258b4e83cb13645a741df850227ba0eec1551bcd06de1e381b683730dbc4fb41b786da3a22071cabd01c62b720a2c5f3166504ae26c8a248207040c18e411d860e1a0a081c11d0256011c2cb814502061cd46e1907b0e95040e2d88053020505164f28521072504ae2cb811d008e1dcc3be873f13d6370c1b8907b023a014c1238a34823b04742cb88930e6a370c83d846a823b011c02988f90256047402980470d2227fc39884730aad04ae562852103ca1df423889fe823b120c50b410986ee29e2081c4e3146d038e1758486814b04d40d0810280971aac4944047814a011c2f180e3169e2a3429284dd00960472052c0a50c4a027c7d2810b008e178c0718a8d09ba004408e8fcd03e5011e07180a5008e014c0198937169e299459b8733164500ce019804785a6011c0a284610255011e1c18319039a047c023850b0211038e05281b70372038c80c8fc10c0a2b9c48e8a4b14f207747cf8b0481c7029426a801080670e0c0cf86851f4a14fc071836920aa08d401941b9836e029402986c309aa00447e08fbf0c0a3f3406681dd06d6178c0dc838f0e6e1cec6e486d308aa03dc7ad8a71015e2cca0dcc941121e0ccc48c41b7836e115c80c831c836f029429e852100a615541c384571f7e18147e6832506d6178c0db81b90216027c0ef86570d4a07dc10b8d530a8a19345a041f79282246432683ac83bf07dc10b854508da2a240ef8ace842f014c3618573087907de482890f03be24620f9ca6515a6077e112834305d610e421381f70e6e190c385903f0b01029605284e30b2e29947de8b36824f0c1c7d6411d95ee40645a240fd8cbe26c206dc69b0f1604d40c84053852e014c0f940b18472295a029c3a700a6049c1e486e881130a2c8084053881a014c4f580530ad2022426e84348113014c27681df06c61a141d38b2b01620a2c1808f7f08f211940aa8089004102c629380530a460dd4244874080a7014c2068a2d081a1d42029c053014b138c4e84053842e097c14b83a702e2138c5a683f90a4e0dc42a38af309020e1439a87371b861b7c6d781c51b82014c07e80b1014a047406d86cd0dad085e21589d1085626dc1bd89dd11de1484206848f03ca1dcc6e183a70b1e275410b89b1204a272a215c4e3169a151c257893683bf165c0ef8af9074e182426e842b00320dec10b853a8c13183c0ef860913bd183e7de846a8c13151c00989dc8b5716241c741df881a077a10bc201042d163e26a89d0885710ac1fc856989c626721c9c39313c514ee2918375091312243a544ed89c613b2291c4e3147d147e357899313c1122624180d30b55121e0a0868e88f30a2c7bf812108cb068c2c7443185763a82044c089032510362068383074e3efc376442b89c62912206c3a720320e0c38d434986ea25aa0b3ce6302cd096e1a484650862096a159c5031edd0a3e2ed85dd00d508de31484ca83e713740f942338c1210320f9c4070bc61bd40f98a270a7608cc293872d127108ce00889d3133e183c4e341f38dea08cc14782b3085607cc291856883e70acc21581f31f4e148c3a48479125a241414d88ee84670a3c37a85e3046e0acc4cc823311e20a6c47b423393d612243af829b046508de147842b03e6178c7d384071f2e41a4215860b0aaa121c24a8d2f19161ab411b88fc89db13b4526428f8e9a0e9c37a851f0c36138c5a6872d051e24aa28fc2b31bd63bfc7d3851f0ad3182c2aa8455092a15a435a474d8bc61d343a7475d943e1864516474d92f20acc77f874c8ea323e44f58999091e149c7e286df0eea07923a7c5e312991d364f588f90d222b143af89988e97138c52c4749891215a206cc0d901a224ba3a0c4e311fd1cc62908a248e5f14942908a228e5b123c2b445cf8602055433182e50b9e133a378c5790fbd178e37885e28e5302b40558a328e4f1a6c771471da1463a8a378c3a70de21c72392c65f12311c7618e837d20321c6e7cd84dd05291c3e30c8aee871b14f4754838d03711c3632f8adc8e0725fc37fc651166d1bf6334800114ee197c54746fb9652197c56546f7968218645af46f589c62a32378c4070a851bb626e804e868b0d144d246e989da138c58546e589062cd232dc65b075d1b6e144834b0e6e1b6c390870e8db719fc39a87370e56372482e41a7828e069a308c37101af14cc749402b81ae014c0154109864e0422004c009000a05ba2fdc6db0bf6184236dc3ef07f60ff461746d5996205e460246cb987a0fa461a46c7800219c465c443382e210ca118c2310a39158e0ca82b7031d154e8328cc684830db4120407f8aa601fa25ad09f152510ce2708432889319a42248ad8838f036430c81c70de23a520e8c1d10c5d00fe1b4853f1f1600fa21cc7210e6e109a1e4c30d1b59046e08d83c8824304840948020884b17d438643c98c9607da19ac53f1bd61c8c7998fb083df07bc01043178a6e1a7c2b141f183e20082025c36f00950b3e194823520a9088e3498ee281f714c42fa80b31e2e3d243e240cf9312088c07d80ce8453188c64840fb931a0a0434f84b4819f088c167898d12e625ec4ae80cf01f606b44a185e10e761e541e4894481f7033c2fa8625013e0cd44b240cf92e610944bd845304be25744a988e90bea0d144498371091602bc39b873b1f5e1c2c3a986d30f2a) (ReplayFast.packedGroup 6 0xfc17b8246805b01e40198284802b00b400d8369002a07ec312853900b200447fd8e9e805b006c312853906d201e402c80111d3e00540fd844f0a9e17ac7d2807503120ba40ce86851faa110428e849b013e042c23b81511cca0c1c093836b01c6043409b802d007f1b0c1c587350e76370c3ca8633167e41ec516402d8cda000200ac01b1f4a01d40c482e906d2189429c8059002206742a786851d3e01e47ea84410a3a127c00a810b007e158432186951f9219642c5816b035e0c1c333802d05ba06cc2c481368367139c57b402d8366082c0168adb0d8606dc55d402d8372175c0168d14837300043388cf31a72338c60d8ccf045a17d416a8ac283672bdc2738ade835f190c7d2807500f2042c183891d0d6e24640db891682d7006c02c8011033a153c29c86851d3e01e43128fd5088214743218fa500ea062417483690936027c0858271060e049c1b580e3021a04de361838b026e1cd46e1907b154e06dc5674137940606dc4ff410d940e2a6c57b8ae714962c0c577834b035d038e48e8905125224fc48b8425126d01d600d853900b2004474f819502d60edc249401b8026038c00d80750d523ec47e485ba803704dc00d8013021a078a09bc6a5003701d47d2805900221aa47d887230b46006c0c38136803701e4354807500260e8c19a80031f46006a03ac6251f4a047c03c83690a7e016400886a91f623f24791807520ee02f419a416b8c4a3f547d2811f080a025429f8685033a065475f8151883a0e9420d401b8036247a09bcfc90cb218dc1ea84ce824f005c063809304d504760098b1080f30a0c1128079010714e402c80110a9e3e8203cc0590022089403c83650a7206cc4f68dbd1d3e153c44d859d0d0a003c02c8011033a124c2149077079e020c0ef841b076a04da071c657021a16f202cc01300b23ea40b580591f5206e202cc38d01c60a0402c40e386e6038c34586a30f7e099c08e81270cbe280c1768ad2824f12c408e82a481c7099c08e8373024e1a8c07187bf145d038e1a1854b01c5049e02c845302560b5c312809f00b2114c2c48adb12323ebc567411d823a1a2c35186570c92354a08ec11d0c4a079208ec12706e6136408e8b4e824f09f402c411d807e01642588681060e049c05e80811efe0544149811c824f016410086811f4a0da4342837f1eb214e4258819d20a60b3c82a82f3066a09ec2ba80951dca128c28e81270986156446d8e130832396c08e43ad80262d721d5c01314510d3e1a7838b075e13e436d4321802629b20d7c485015e17d429487c5035e1d64190871304910e9e3858248844b004c1d880d880b308947d48059071b136455742258026016411284d907190e4e0098ab6871b004c5548fa7168d0e16009816a86ab004c56c42258d16208449d4059844a0d5402c81730d461efa1aac05902e60ccc02c8173050a3e9408f86250a721a142588551052e06742ce80b70852147425186391c5d0d0600983b0844b004c0ff80590962000c41086a9044a112218ac62506d214fc0ce8354844b18940a683050e3a065202cc315044a016424c82f70756289218ac54b044a126402c834f05ee0c5451d8a0f15190c5602c822509320bdc1d5893685db14ac30a422b8026034c0688a82844b089426c8a8c844b07fc1158267062a01641768f41013e136453282250c923a62176c2ed062b13645a642ed93da136418a8b2284cf136457b4251844a1e02115c01300b21a2c41081b980261364499419b80262a4a06cc013127501660dc8059033627dc2a5834301b2371a0dcc059145e08ac0cd834300b206e481a8dc30e6a2922115c94100b3066c02c822b09320da479f809f152a243c4fc8faf151108ae009834313e6242c2a58dc701a62a0a02cc19b04563e9408588f906de0d0c5128a2d0b6e192c39a873b036e37543ad879500b2287a115c3430a9628ec0ffc4d9126d01662a4861901aa121427f82ed0c5e099c318822b08ea185c2c685f900b21c140ff419b83360d040f283730d3e09421b9c01309b22d221a0c19b066727b4142432580262cf20cdc31d06660d040738549145e2a5c5998b5f169e0d34311819b0dee0c921a0c29701ce0d0434f8f93124e3d9479943418026188c24a8b5b1276328c549433381ce15245038a7915ee2b9c581834d0c46066c3878325893a14a421082ed170e3cd218ec4d9166d0c5618a8b3685230be41ce8d08802713bc009834083e30d7c1808465046a0a2c77b8f7f03e1036630380d883730dc40dc412d852204b2009c40700250c662e282e481fb03f44ea40d981b22432175c0f71e760702169c65f1581092e53c83731581091e1788a988473053c0c74235860211e210bd013049504261b8810883f30d6c1c641a1834207e201ac19f0069077e2e5859083ab26a430c89ca820710b4494405383aa377401040479202351a009c6b10b2e040c271804700a6155411c865703be151c12380131696192410b401380a6138c2cb8239008e040c11a835b03be151c247801305022a2c3968f8d0e21091e55680131555077e4fd872f1442288c1a5848f0be637340ef8619142d08e62cb84e30472123c37242398206138c11a85970c4a08e404f871105022a3211cc4e3008e289211ac04709c608e42cb8547046908e647a89951f7a285a11ac9d1095e2d3210bc6a11aa5))) (q (ReplayFast.packedGroup 6 0x1a7c0e94207962e17c458341d3805a2b7a0e1c539037e124c7c1402b86e2035c39a87371b8600aa016c1c3124200b453d8b15023a2c24813862301aa12140e98207149e11440e78d30840f0dbc2f0901b09fd074e58a892116121214016862314f6409c2498d30838700b453d8b1716160dbc82c402d838600b458481a91241070e0df8a0d07063efc4ba81c3162e3f3458582db158d070e08e8a0d08a626e40df83831f7e070a016c1d3141a04740df854f12422c5416e802c8387070c4ba402b8a9a0dc4015903283a7074c52789b90706067c0df8fbf12ea081c58b8035050e08a454e8a4102260bd42988391160e1cdc7038721055108a602883871bde08a2103c0510a66290454e8def158e081c17787f51615074e08e81d3149d02d617f80b483a3122c15141c3847e2c2a0dfcb0d038607440df89b9024e248408e8f9d162e2c548108e2483a32484586811d037e26e40938f59141a152c56f83471b8e034c58441bf961a06fc0e1c4e112e900b60168b06837f016458641bb91da240c4d541858e52244209dc51f0af623ca086c903137a02ac52940ed82ee033a051c50d0ac100b61208371053a04341c383710a3626e41a08083019e0bec245802d019a028a016c3710a3626e41c383410106033c17d818507221ce4339873b0f2a1cdc3a9870b0e6a370c1b8851b1372122c09d80ed04fa00b20c2c2fb07221cec36983710a3626e41918a7a827704ec563813909160dfc13e82010d8a293c01686c303a20922076c1c3037e13ec279843b013e03b40c281ba84830e1c1b8851b1372020c06782fb07221cd46e19041161108ae2d68dda84532b1c4ba8adf13720904585420786da2b1a0a8c25f00cd049e1528b0d0cbe2b1a009c127002608a201fc03f06aa03641c28393040e05420b5c3570bdd049e115816b01aa049a04dc09b067d0ae637082b8864302c402342ed85da033a09fc13f1d090c562b88f7485db04c40b642d78de23ada169c4eb161507f62ff81fc859f0bfc25342c79a923b0c6a942bf86be2a4448a8643058d0abe15783fd07f60f8c61b42af8d9610041f58d8a852709ac598424f849e2c0a148cc1f02f2334213dccd102f6342210bc5031e0d0096012821682ef1b540bf8177181509ae53e86191635093e3878a78848f0d9c2fe856a84630ce411840299ef20ef46f180288443141471042098b363a7a102c4a1026507e62a782e283371864567417d85a62bea0b9c5651d1e157a0b1c3711b890516127833e810b0bfc044406780ce0a040cd406785020214033825713f1019e1408067152d02160338281152e02140a2828102c606f448784cd151229f424280af01ee3ebc368831b06260e9a0b1c281121e0a047c9869f06ba02140a2816313523d042278a69062e153c37e41639f2617ac1a880ab15123ebc38b810186361af2042c2830d75019e14082831462019c0a2828305020214073834d192d02163458551203e182c29a856080cf0a04487839b073a0e5c0a282830502019c042826a8183307463080ed191d021631185f30d16182c5d38f411e9a14e482a817d002e00f404a8093008629ec06081331fbe2ea414784310109030629c8ba700b237ac04681950032195c02384c5098e08240ee84bf02c63e0428e40859a0e351433c8d3880cf0e6c1ce8397028a17cc3458283050214d40b981f9048e05f453d8e9f0032019c334827b1e823d3402c82910cca15b42bb85db040a3bcc0608221010a236c2c3810105bd030615780c0852315fc779863484f70a04135814480cf1a2c29a8e9f0032019c02c826a80cf09ac7a6876d0dfa019c35f426ba04226a2123c5351cf907e61408145039e05f61a985f30b061e4c6e48f53151905ce0cf8ba701ce05cc53d817d1c8e113c7ff8b61043a10441ea81af8ada40e20bec5110a6a157a0b9c51104e105161408a94816302c40b985f5028905ce2728b3082af266c2f989c4820b1ab44f085f3142503162fb8a10817b268c27a89c2812323f47c980d880cb0e742b04063866e404c15f400d82e60364141800d02e607e41cc80bd06420c9439983ac801b0034082400380060362006c35b14d205cc008805902ae3a8c1be81cd001a004c09b8501141202440728063036a188c1488392801b055c751837d039a1404504809100ca00f4062826d001905766838c1d02fa32ea0abc15d002201640ab8587019e05cc219410582e606ba006c37d06b606741238f7d039a0414006833f0a0e3aa2123c37d06b6140428786131d51091631180131a6107961c280d883c715340e141d783ae1caa0dcc413036f00ec1e04013802609120d9c0130969033e00980ce835f004c224418980262082001c013000505ae00989f282a3004c5a4413780262622093c013143504360098b0e81c7004c5ad40bd80262cba02dc05b20ad020e29c8deb002902062a7827080d71a1c344806a80eb14e47f4402b8056070a01fc01313b1006e1b883470aa5005600a8083003500ce01f8074802b3e9400a8625023e00cc04080bc80eb35d46b686751b4500fe321866f1aea19ec6b7403380b2004400d80150a7202342498e9e805b3e3c527401580b200440ce801b0a9e14e43428e9f00f218947ea84410a3a127c24d809f1f4a042c1b48477005a00542e983b50cb207ec2f5844f03ba0c541b580e3021a) (q (ReplayFast.packedGroup 6 0x30e41778c30834300b41928d7a82c30a74359824082af0e645aa40bd817a26942fa8156826f0d1c1a2412d939e044c087caad022a26b2070c323182d037e06f8d85067630ca06fc2a9005a310206ec3b71835035e0f28535014e032e08e80ce817f083c22340a783ca05541808365032902861b9855b070a0df2044c301036a08340ca40498a02140c02440318062022468a82dd1a4502261a183171a21012673f84c8806b042c16740319a42344c17a8d2c804b0094474823312a604dc018898f006a2574024896706c225248378647130501261e48031131e25cc17b83c7072100d61e48031131e00944b980cf13da25244d780b512cd00c61ed823312a602244b280dd004a04dc2a880cf0062257401a822f0c060d9c09680bf03da0972018c04907b608cc4a988e9004a0e0409b8031129203343ce852d130502261e48973011201241198953004a0e0409b803112920d1c444873b0f2a25fc1f0898c8113012409b80cf09222634044862307fe34c2044c3c912e623a4024823312a600941c08137006225241ed80cd019e037406f80890196027c055895d045e180c1b381a11d3a393412e40898d0a00941198953079225cc17482f70112259c0b0836304010126474897f090a2632012c98d0466254c19983c912e625ac1b681370aa2033c012894913da114c070895d131e259c2be834f0c9a260a012c8e907b608cc4a9833312fe12141e4897301be037412f896b06da03343f28199068e07844c7867f01ae14cc237838f12ba245404f80a701421cd439b873b0bda1b7c369879101f2042c024802512ce0a2408781d6804b0e0c0cf8025057d07861e48973068e25ac1b681e105e20e220f0c3c912e60d1c47483db0466254c199897f090a037c06e838312d603340cf80cf0e6e1cec39086d301ee027c055895d006a08bc3018e0706ce0a1c12e864303c2009417882a6866725ac47483c912e625941ee898d06920ccc4a4834707be1cec3ca897f07c3096c6d543df879210dc4b9433387920ccc06743dd931a04dc067849111d225fc1ff8623090a34c2100c28b0d4e08041f9909301163a046e743db931a08cc4a9813714722594474897f07fe188c06a8c90878f1cdc6e49007130508ce4c681bd07b6257413e8233078d02261e4897305d20bdc1788967011225aa1edc97f079225cc0d488e8879323a44bf83c912a60a0c4ae83db13190a9e153896687b704dc082894906a2121406980ab08de3ebc38b898f06361b444cb8f9287930a0409b898d11d2095c4c7896512fe1ae4141895c878f039c31183ff19210ee6622835518650ede1aa8c14876b31141918c3a8763305c1778c14875f0ebc33a866f19390ebe657867b193d0eb6637835518e90e9e54f8032874b19bc33a8d0a80b3016400843a398ca19dc62f43998cbe2b6a1c9c00507810df61be8d1486a7096c1a98daa871b304c0bc8cc8847708ec779845c86ff14e402c8f610021049e1bf812686b30d6479e438b8b363d821b7c36f1a460bbc68a438586aa0b4c689437d855234b21b9cd1f06aa35021b7c32306aa34421b4cf6106cb140c2cd8f470c890d7e0ff804e86bb0d7417f82ef1b050d766be82a91b19085e2a7821709a20822051c505014500b61fb802c86ab0fd4016435388fe00b21a5c4e700590d26246802c86870fc4016433b87fa00b219cc4df00590cd626b802c86570fb4016432587d600b2191c3e900590c5e1f2802c85ff0f8c01642f587c200b2177c3df00590b761ee802c85b7100401642d387f600b2118c33b046102462f58090837f40140df42cb870e0052125cdff0495041e25f810680c70cac03141b98b4206e2114c22918050b1e00283b8855f38441e8824085530fbc01642a589d200b2151cc1b1a5a03c46464275852a013c7138018838f0a8c49f41458bce14720a0c41b03a61244801407380e600b2082c98d020a23a4242897e820b0414165800d12a60d2406789ed12ba23a429c835b1e9a067415286851f261a7c4938fa31f060ac44c6897f002205a40698141038e31fc4b2827502890a9606789ed12ba263c4c685f31e820d4c006828112a6027c4b28f890e1237541ed897e820b033c4f6898d12fe23a44ae8105131e1ae41408964820b25ac1ad869f14d1031608280c48377159c74f4185830a06ea077cc2901de29d462742a392621864487429d832e05b406740ed831e03b212dc5d7005909062fd841f005908a629b81e4805700ac3604207805a176468f41f18e4a24e201fc00d007d03be07880ef17fd074e20e82af0059073e21981368387096c01641bf9412005208ec4f1005b00b408e8ade824f1e8c0f8411d823a0b4c4ba411d823a049c0df81f91ec214d40e1830b039e190c5838b17162a17c416341cf9d5608543bd41c3837e04740fc81270cae386c6a941278386047434f8b07162e049c4dc8b150c8224820e1c11d0a6a073c74f81be824f070c29e81d306b60474093820700b23cf47ce8019039e3a7a103c9750452074c08e81c3037e2c5c2a782068453070c0e9811d04523d0404f89ed1242293c5858b151612191c74c831b1f5d08a60e9800d09d6282a093c1c3023a049c2a782dc840f1a7c7d1831683872c5408e81d30386081c5838b170a5e08a43468647161508a62978f41013e1ea43aa87c51611081e10381c38386) (ReplayFast.packedGroup 6 0x2c28c833d0a2a143c283856103ea033c049800b014e2e2414b850f067a146428a85070ac208045b181b5056e2ebc2df8599004e07a437c87470b922e7420786771749029e0bf8b628127002c28c833d0a2a143c283856103ea033c09880930016143c28385610d0a403a049c6850c162ea416880bd02262e2200bc31f002d01ae0358c09181d01ae0bf81791965010e20d81c2807f054403540179b7a002a009c6751a8d002e06c800b07560d0406d803e80170d0403381bd01c6097c068862303661dfa001c0131e82027c00580030506019c00b80d106ee03d436786d11b861c2c8208a5d167e09445a04017801a004c0108017020a0a9451240218506004c7a0809f0016000c01080190126010c03340938026000c0108019002e041400684db1449010e06886dd206900860098017020a3d347a0803d0a72000c1ad800d033a3a7c2a7808108821584305866b018e42141cb839d012600840b2851d067e38dc24f82b1008501ae605817b0719010e14080670c4609ec021875d051e034464d40218502019c01080d117050086311860b018a07dc5fa401780263d347a0803d0a72000c1ad819d00f20dfc7d480591d3e047c1cb839d0a9e11040108081080a024c00b808d0171005e02c803d002e145c0c382ac8043153c1ce8397040200a403b85170126118c010819500be019610e836e8017000c0c4800b020a0dfc1ce8064802f195c220819d20aa182c2498093002d0196005810500de016429c8e9f06fe02e42ac8f411e9a00f403c8fa900060d6c0ce819508c6029c049860b0cae00f4220806f09260e5c00bc5170a3a0cdc8098065099210241e684030b5e01aa005c5391e9a3d04006817100e6002c00b854f010215841ce81511c6e0a0c84240658c56077c03586670c7a051200bc00b02e23d047a6803d00de000c006819d00ca005c1ce83950b0a03c473180e7026609b415540f18cd205a400c8001027e086c140869d054613343368c80802f01cc03281710922005c7a08f4d007a0c2409940179e820a0c00b4065801605c4006816902a1002e0058539000603c42a7806481e3138400c400b82a206d47a68f4100160d6c1bc839f00e605c40c18c8701e2340c248815b09c20a520adcf411e9a00f40ad809502c906d60c18b9882cb153c7a08f4d007a14e40ce851d047a08120a8c06f03060e3205cc059060a3b2a009c1890007004c3918625000602e422785648173004c1ad8a690026000c1bf8fa50c4a02e400b853f06b641540498227210a041404f86990d0a00340ce82b102ca0cfc1b5837b072a019c00182e30aca09ec2a0847703ee034442640b99eca004e009806704be0034073401382a21a7c0068012814f36fc775876d017203fc746802102a60162044cc651a6610bc68d40498b4a195201dc4a10c8900a60148497007500a60248051007600a40aa854f0ab60774183861f1fe6191401c80890a2602940df8077036a0dba024c03b02aa085c24b837f1ec20e2c0c781950092029c33189591c71085e01d815506d2125a0fec2db005a362201dc03b03cb159400141b5860e0a2406b83190bbd00ee0aa803b099e06d406b81d2839f0cec17f82a9185506d60aa821701b20c1c01d8155099e00a407180d70692359201dc15500760c1c30f403b82aa38cc01d82e5060a0824354403b80a2055426084bb01ae090401d8195031e0c1435983cb088a1d9435440d78512387a01dc03b17d60b6c5b6403b86760b4c5b74029839e00a47ce803a805300a401dc1cf00a205540da86568053073c041854f01ae055429b86950d2e157c24981dd005207940fe8fc907aa1912014c03b005107f625081e508be00dc09a83071fe507960e7805102aa06d62b181b52121073e06c81cf0682019c24b825f0489073e06c834901c5035e00180d70602073c32b40d79d9605541b4408981ae3d840aa83010c3e035c74f84cf0cc2173c24981e501121a8a0f2c1fd045106d60aa854f0602187c2658513099e0da42e782bb1d8208d41808623041a42bc0da832f0d4617a403d41d79f520b2a081ccd90972365205ac3871282036404188ef0a6602d447c8fbf1eb20dac48c82f10cb502d61c380d9010623bc4a081e5123202d448281d7020507961b882a1126d02d61c380d9010623bc2998615016a245a0ebc0d90a6a241449f838701b2020c47789410c221a8c2c988f88237241406c891909a61cec3ca82f106da2d642a78929127e046c302893104e20d4c487411b920a0e1c06c80831232134c39b872103ae245c08d893683af23e448c836d09a61cdc36f89370a5a31ac08589310a9a075c09c830d0321057e22e82b308b63ee4211815f0c89073e29b8f608393240c52880ab1375053634f808280f33ea403c40db844a00341c081e5039e053418281c900ce097c06d41cf9f9a073a0b5c28b05fa0d5c56b816a828b026c0a2423d833a0d5c1bc828b047a09340499054857f011473a42a78512177a14ec3b1005a0c9468842898bba086c2d0859f043a0a2433d8d1b005a3082144cc13005a33fa143c287064a00b46bf428798760bbc6194233846630b41928d76846700b41778c34845f39947ab42018ab60b320ebc13703ad07b66b88d59188e364c0208da683c3078461883551885078601682db1b0d075e65085aa8137026c28e41a18342)))) (q (q (ReplayFast.packedGroup 6 0x4e141805505120204046819503f2004c083849f0ca60c82009c013011a06540a48197010205fc0898063019200f422081830361018e0fc80550026102403189610bb602340ca8155010240643338e150162085414081ed01ce012606081c6802702040468197028606540fc8049030e131c14180b10026359a02ac1b9061e0152077c4cf008618ac0ed405582fe044c0cb819502a601541ab8121024a029c04080ef040212f40948043065a08aa092c12500aa05840cb814100863ca460081291d5504960c8819480ab06540cb80ff02fe07e408986570376059402a8079024a11040d88107006506ee32b80ff026a011412b804282c3124c0b04129832e06540a9812102520d5c0aa817f045e07fc04081bb047908be0d181130086090425e84c7018e00cc158809a83ff06540aa8197200600cc022862b078505fe283802102fd066e0ff893882af19a400087c10cbe055c0cd8a7681db0234076408f811e306c1928d2283fb1bfc5a041e19b860a7a0eaca15015a26620e6ccf104f1072e15581308197032c17f82a918d907261d682d3055231c20d0c02d07aa0dba0c3c1d3083201140c3409381262cda096c0b902fd03ce09680f31251057607a81e48297055c0004143829604b40a18b3e829724a459884851635050e245893080ab015402c412d88f611f449f410f839607341c1869a81c3043c14b81170259015e0ea89dc80970724025404d809a307402b8d25065634e202bc04d0342015c15f821b02ba009202bc209009b01341d9806f03c1013611980e1029608bc68b81431c66356c0538ba70676365c21f81fd1a8e01341e982750972336a026cba70962044c28e84bd19b60b5402b87010db201343378cc51e3636820a1c1431a2d08ce1618d1682972fb45f185a1029508be0708c311886050e2d083931c8103865d382db18622dcc1698c3f0cee312478d8c070752029c21f81fd1c66351c61380e10962044c28e84bd02863032110c1fd0b9638e400283bc83fb029c21f822e81c309d41e984b91819009e01382c881bb037461d82ff1881037619d83251b1d032e63982ef18dd021e143806f8b860a9a02fc1fd077100c65668031054e124c2e1806e806300c40658acd0926090402f808680632b34249803081972b34249803100920aba016c0dd05b600b468a408f85b60382043c08f010e032a10fc0e907761d141de856d1ffa074a0e7c1cf046501066998d03183234840208ce08413082410e829c81a303441d742098436087415f8196840b2e5470c41bb8226118c25f80ee837306ec04680870372378c10c877a837708740dd808d04323d1c70c41bb843a02341b74191898e3862061c0c301920254110418d822608da0c3c5a1037503ce2428b3081df029c0d18e088143044c15380d70cf9024e1b8905881130a9c06b84a8809309140f2817f0172029c049825f0092093430e82a701e6182c0898259011209fc0b94089883206541ec8715079e05fc05380b9040a039c31081210142022449440a181de19d4000408992260222049c17f009209340f28241031a061c1048ec10ef5012602485a30142094410f817f014e02e40498abf0c19024e10982508093094410f819102fe029c02480b904be095c20b8092814309440bf80a70172097c0504093812619ec1ae425f8c3a023415340a182fe02e432b8251043e064405380490142105c12bc4c70065087e0bf80a70092023410f80a084a3065c0f2839d03d109360228e48848b0c3c0f44093848a0bfc04942459ac20bbc6b1423d9bc600ca01dc5cb074d002e01d800a83af075c005415f82be002a0a6c14d001501e603c800a81430284005422786fe002a112c2e7001505060a0800a8103020400542219dba002a051c0a30015085e132800a80ab0154005420d84ae002a104c209001507e60fc800a837706ec00542058442002a0b9c173001508067b0800a80eb01d400540838106002a0fdc4530015079e0f3800a83eb0b8c00541e984c2002a0efc1fb00150776138800a80e301c400541c39472002a0dfc7bf001506d67a6800a83673ba4005419d927a002a0c4cf2d0015060e7d4800a82ff3a7c005417b9f3a002a0b4cf93001505967a0800a82b7341400541519eba002a0a2cf59001504fe70b800a8267159c005411f9cfa002a089c54f001504162a8800a81eb1a7c00540f18922002a071c5610015036e2af800a81b3157400540c78ab6002a05ec559001502e629b800a814f14d400540938552357a037c06f1a420bbc689406f85fe0aa468840638e86002a013c56d0781008600580270a1e0cf428c85150a0e158410081f50d0a018c14182810042182c31181c711fa2fd2031c00b0d0a143c2838fa0804f002c287833d0a321454283856104021a243438027051e002c342850f0a0e158419e85190a2a080435181f50126018c037839d030240545fc40638016024c342850f0a0e158419e85190a2a080435181f5073a029c05c8bd30d0e143c1988685066e145433d867517de2fc42e6806281730cc43428337202a3a942dc806381720b7c0aa818700c60b5a05cc6851729029e0c0901516e1024e005850f067a146428a85070ac208042058ff5032a0f647528bd517a5009e005850f067a146428a85070ac208040fa802708161f3c067820d17422e4c3cd8b98804f) (q (ReplayFast.packedGroup 6 0x35c0f18139017e02cc04f83e705d20bc417b8193123208d448b402b926e01e447788f9018e250449887c9005624fa03cc07901bb13ac01240d79b861cd440640d1817a24e419a8936819b021448b40c7923a066c0048025018b020408e40bf81e20d2a002c03d000902f600f81dc808f1d5c023405f802a017a059c0a702bd02c600481e8814b06e42b1406780ce1422051c0b911350286033876a813b06e4101409981ea2d7a046c1b9031d021e0048ae680cf053411340158306002400a405991f20dc448e403991f223bc01c8936809b27b4573403b809a0a5c01d80e10cae0024098864b1979013614b803b01c2195c00481311642273c17c853103e60ae4661830315a100ee08c89d10c9a045c14b8657001218ea00fc04d02262d5401d801e809b0134089801f0082138449c404d8226013418e8b3a809b0134069801f0502007c08280e70c46324430c8066809b044c082812b144d007e082801f022604ac0274047833214c4210804709661c1a00fc01f020a044c0438059021215041a681c51b861cd4026862301ce32444068056809b04141a6862301ce023200fc113010e0164027801f127e2cfc58189dd01a60d1c0b1401f803e0dc40898267009d007e0898087009e143c04c804d123a2bbc1318a4b013a049c00f409d8226021c02c891d15de41042ea86ea809b0134089835e81370ce4027404d81320d1c0828541101a371c39b80d30dbe09f452e900d00990266089808700b2013c26c89d0812306e40ca408d849e3242019c033009d021e012811300fb13840274077881201ba035c1a3013501a60c580cd0386426c53b40639c76171a013c69b004d017e0c785b30269015608980b90d0a053c046871504723f0408783a1061a02944ac8ee080a707ec142404d944a24dc0d48b36808f108413440458cd2052a01cc37111890016002804c802704140874005800a08640b8804703ca004c0028045007212941034045808a335a026c005009306e40124047843a0012022cd0f02ea3302009c1e5000a06e40028299077e054405380e30226004c13a4005800a037406f8045008e367419d8c44808f0b6c1698c40808b0f4408980d9014e03a2002c005008a011c1da82db064a3642023c04700be0144110404796f20b6c5f94045823a001402f8cd7008a12e402184cf033a391c03b804d1c66011c3388c44808f0b6c6ab8c771aba1654121822c808b312c16d8da4800b00141e28287008a0afc0354045800a335c25b808900870104027400599ae001461d81790112010402780d7020501060048024800b01040028e428083021c2d08ecf089604cc037808901ae040c13a403d8226085a01dc00900671384012402f8832073a011c023005e24fc49488ff05360a04484402f80460324086802f1662294c8108033164100be5a68641005e298c019c0f518d100be29884770f3a03340c48a250502169a011c02315ea2b8452280fb15d1008e09b8023021a00bc23b86e30dbe1b4c39b80f716020e3c0668a2506d6056a017c4431645008e49f892911fe06b448d4021901a38044e640139a5612dc66b400f8286029c06d4009801e0234004400f801e008400980091c220dbc009800f0b520c5418780328043003c00480131c2206dc1b7400f8012004c1eb820880130c3c0048023002606541e98043032e3c6c3bd400980260164011802103a6010c0788009073a0e6c05e80c70302065c0ca804501fe04d40098f2907860b040b5856f051a02642148189001e05ba004c0230042074c078804300120c2c7cd8f2903023002004c023002600240a2820d0cae19a444640098146008c01081d301e2010c009805900120c141ac8f3d032e06540648329008a051c029809d0502039a004c0130cd2008c01081d301e2010c009802f031e0024741888c805f008c0a0888c8043004c02c8023004201c4017830b008203b401d801309f900ee01d803c80830c2c009802300d20f64718803b9f922232017c021002638b40118197032a03fc03483d91c6200bc0b7820d007500be1bc82e1064e3cf2010c0131c5a01641ce8197032a03fc03483d90042029c078811f058e05bc22381348043004c1ce819500d238c42bb857907b2065c07f80f51c5a008c0178241004202f4063804102de067c0c480992141010601184470de200ca017c39d032a050c1ec8023080635aa011c013005e0c1402c819706f2008c02081a702f6051405f820905120a0c107806705020b8437980490c16039c02380c501a20242024c0f1058e04d2017c02300260164104802f03ba03c40388105073a065c0ca80ff02de01841418ac9156a066a017c02300260164020830f0506065c085802f01ea0152017c01300820164144828305020124064830f032a00bc00c80130c46055c0ec8000805f004c10680eb005d012606481f1125224140488d4700fa071c63d80b311dd0106031817b060a0514009804100b2035c078828101ce0a0c10a80c90c163a0431180b10091018e00986688083170400981e502ba035c33483151d6e199427e841906f215fc0cb8ddf0506011422c8ca702660e6c10a82810aea08ec0a18040809301240f640238b86004c18780230329015614a80010e1a02c425680fc807b2564718401380aa004c0508089097a0822009c30f010207e400982830c15) (ReplayFast.packedGroup 6 0x2c8a004cb050ca22bda002cb03047e2d32001c00900060014581400980a2006a001c009000a006c00180990ca22d32004c003034a06f4004801901e2007404b8005166202b463440198042031c0148c8b0032050a014c019037a00840028003034a03cc5988097015a317200cc0a70121002600d8073004205c406381bd184a088c64b40058036047400c80050006008401981690bd6040400484510059002600280190042002406381bd005209fc073826b0c4632b2019c0190042006c0288009016634dc0788ae68033001400d8051001203d401b8ae7010201f2002c0210166006c0b880c7037a001400c8033006f047400d403381e20204645829502ce202200cc0030012084400d40058006006c028800900322c14328800515c1007601080c7192d00660018021001206f400c80d3000a295c13f80e714fa188c00e4005804202cc00d8171018e15340de80050382335c37786d3019a01cc078803d02ce329200cc003004202cc063854d00122ccc002810501560a0c5384005803604e409e8005003100a60048003004205a40148a56805b006c01e84e114cd00a62f581008037008400d80fb1b861cd440680028037006c0208b02803701040018021001200b40128087014e1a8c01b825b0672010c01481b915820dd400d8a4b1c0e01e40de803300721a4c6f140378012009404380f100822bdc26c80b1008500ce01080c7191a01bc104402d804a002408c80868013000c01080ad01da0374368831300d5000e00180370065000e0168003004a00244db403780060084087827d134900ce0018021018e06f4073862300ae3242016c003001f13ac4e84003801e005401080c70a9a00940168003160600dc525804b00662b9a025c021018e043405786d101ba1c2c18d831301f100ce0198015004a0084063854d0c4a027c082813d018a004201bc003009a000c581802103d609f453c4033802a009400186a30066012c01b807300a22c1402f805d04fa292a02ec015004a008406c805d15ce1e8401e8dc30206004202fc021037a039c311801d14f101764b88af680a30084063854d0059012e0108b5f1606078407d40378042031c06640338d4600540128021018e153436786d11b86372407d80db020607045818b050626004409c8f91000a2b9a010c021006313ac59b402d85f602a2010c0211396005401240218042017c0d2809301ea00b4064804b18d100b60108009005a00941528b36805b03c409680210082138459d4021804202f4074808f0042017c01680f1019e00be27581a5004500b6016805f034a00bc025814318b900be05e8020805b017c0d280c900420204019402180be0694017849300422b24226802d215200e2016c493089a06e401c4021805e124c05380510042020c018802d00de06e462d832517f900c602f80ab14b9008608e805f12ae25b4055802112f900be018805f034a0174032845b1592030c01b802e80cb032402580cb00de072202ec079014e087a018c05f00ee01e402f8031089601740d782a703410176018844b00720174708806480bb017402f80a500620144044802c80bb017c0528031089600e434a805d09562cda052c08300ef029c05c860a80bf017c07f80cf00ee0dc417d80a480ef037c02f8b3f16362bbc0b4827f0bd601da06fc05f16822cfc06f8b1a80ef01dc54440ff811e017c074c37101d62c6a052c0e91635023e0048aee80bf02f408d811f08ce0484016c11d06720d2c14a80a700f2049401c843f01fe023c59a897d04b62e8c110802d0d92029402f4125837225f2090c06f023a0d2c104897c823f08940fe804082371144049cb4101262bbc00487028233029c041410186a202ac00d810101d9035605c808280d71b7c06a402f805e3904120401b84c6006a00fc01f00d501a6034801a822f075400d4113803e0732001c00300350306060801a80e701cc00d410f8352006a086c9a10035042e00f82308213007c0b9410585d6006a081c9d7003503fe00f85b481f741ec00d40f98492006a07bc01f03e903b638b801a81d7146c00d40e994aa006a071c79f00350386841801a81bf190400d40dd9f5e006a06dd04100350366399801a81af403400d40d58886006a069d0210035034600f85cc819b03e400d40ab8156006a063c0d3003502fe06a801a815f02bc00d40ad815a006a05ac01f0a3902ce242801a8123007c06c4083803e038a03cc01f01b501de0e8801a801f007c23b800e808f0a04393402d803e029c06d8051011e00b425e8f1c80730a7403b802c8037006c49b8047001200e2023c0471239016669d86771a95015635181be808f24dc03c8059028a2464023868b016a066a023c01f070e01640b9808300362504023804f00aa124a023c05901220d1c0a2893f003624a425887250cd202cc48784370e7a24c431181c70a922fdc02340b3816601661c3808311de006c494893f035a241413e8091068e0e1c02c838f0c7e1cd2059c605033502461c3808311dd01e600d803989d6033a015c14f0121006e00d8937014e02fc08f401b926e0344063838700b2006c482802b11de00e40128af302361cdc2a181550dbe25a4066403991de0e1c02c88c48057031c0eb80dc803723e4063838700b224dc068807911de14b401586851c0e180c1b38039004a06e4498801b121e))) (q (ReplayFast.packedGroup 5 0x140244003801a004407880070006002c00a8a0713322854004800e8023000c1a58a24801f0014001800f004a005427b8998801f0014001836b0626162424c802507220c1c34082f713fe0a2c35380851efe2894083800f0dce1eb48038a2f01721a141b1801f03dd003e0028003004a00544cc852d01ae06ac01a89ea801b001c084400b800a0092003c041000b000c0108019000a0a0c007800702da001407b81b500760324184800a800f000c010800503660624030800d02e23404003828101c9003e001802100220014006820d0076003c008c0bd0021003e0078011800a06240b88046801f001400681b3041a05c40458d01001e0d5c1848213043a3bdc10282c4801f00140c4800d0e320a0c005c005041a003430582d1030a3182002c0030042002c17d800f000a00441c885e50e6d002e005801180aa003e007801905e600a400d836303ce18947ea801d00ea048c00b80b709c20474008807f01760f3c02d862d0319007600780530051006e0018021001e07ec03380a10f1604fa007c005001d006605e811c801700144db40098e6e1b7c070400580fa047400c8005043a086c01f40058032002405c81a5000a01e4205800b013a086432e4005800a00640628009017206940b8807902ee044c0978291003605041e684eb0262069415e807b048e008a00dc1a5025e02e40418131045200b4056801d04fa0a4a002c019018a002434281a502e2006c0bb802f025e001413b827304de01b4071803103961dea018c4310261001600180090172069404180050062045c0164031852203043138c1b02f2333a017c0030c4607dc148401b827e0066004812d0032006a016c6950745007605680ab14ad006e062802e803300b400d80c5001202e40d2817106ce00640ef80310066082c01b803d056a09f4123801d0c4601ec25e84bf0ba100f6001817106221c7c7e686c7022a289201bc2b7026100ce70c816d07b20502018c009034a05c410d816d02620d9c0ef82bd0c9e091c1474019805a031400481a502e218042fe80310d2a018c019821b0d920b6413e824b00320162019c77b074a00042348eaf05d900c606a8008805b105420582190006002405c80830426006c06281a50ef6386434b8695097e18dc068801d050a022c0ac813b18b6315c3cd8c54803b042c12e401b818a002434280b9034a006c00e84151fda08640d180951c3212fc05a4029800600862758a24803b03140d28aa30192094c12c825504fa3a1c0048171025e028c0b6821b08360f642758031163e02fc546401b825a002200cc24f01d60a4a004c11d0d4601c400482fb07221cdc36f80e10222) (q (ReplayFast.packedGroup 2 0x3600080030056002a003c0010016053c00140058002002c7e080028003001c0048005001a000c334804f008a00040be80fd0cbe01a437d400d801605140014009802a002a002c003001a03c4002800b028a00240078fc1029e181411c8089004e03ba007c007001a03c404d4009800a00340788038800b) (ReplayFast.packedGroup 1 0x2002c186800c800300140008003001204d2002c007011a002a001c0070026000a000c0050f16000400586050005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22316 : (runProg 6 (evenMask 217) (s22316,get4 s22316 0) p22316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4162 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z967 84),Z5253,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1838 44),(R (R Z6733 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2778⟩,⟨⟨(R u84 Z175 84),(R (R Z4552 u63 63) u127 127),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z5560 u103 103),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2038,Z7065,Z2038,Z2038⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u65 Z440 65),(R (R Z4809 u72 72) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1442,(R (R Z5746 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3503⟩,⟨⟨(R u44 Z581 44),(R Z5036 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1591 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z7742,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4224 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1039 84),(R (R Z5294 u106 106) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 Z1873 45),(R (R Z6790 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z249,(R (R Z4624 u103 103) u106 106),Z249,Z249⟩,⟨Z1322,(R Z5621 u120 120),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z7141,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z488,(R (R (R Z4867 u63 63) u72 72) u127 127),Z488,Z488⟩,⟨(R u29 Z1481 29),(R Z5800 u106 106),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2330 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5097,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1659,(R (R Z6316 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u113 Z2551 113),Z7834,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4374,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z5449,Z1113,Z1113⟩,⟨Z1954,(R Z6862 u64 64),Z1954,Z1954⟩,(R u113 Z2939 113)⟩,⟨⟨Z293,(R (R Z4689 u63 63) u127 127),Z293,Z293⟩,⟨Z1355,(R (R Z5662 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2232,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2232,Z2232⟩,Z3341⟩,⟨⟨Z531,(R (R (R Z4903 u63 63) u72 72) u127 127),Z531,Z531⟩,⟨Z1500,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1500,Z1500⟩,⟨Z2382,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2382,Z2382⟩,Z3620⟩,⟨⟨(R Z746 u16 16),Z5160,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1762 u106 106),Z6364,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2603 113),(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4482 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,(R Z5489 u106 106),Z1165,Z1165⟩,⟨Z1976,(R (R Z6941 u16 16) u80 80),Z1976,Z1976⟩,Z3041⟩,⟨⟨(R Z347 u72 72),(R Z4741 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1408,(R Z5718 u106 106),Z1408,Z1408⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z7403 u16 16) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3454⟩,⟨⟨Z557,Z4974,Z557,Z557⟩,⟨(R u93 Z1532 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7689,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3686⟩,⟨⟨Z883,Z5213,Z883,Z883⟩,⟨Z1821,Z6548,Z1821,Z1821⟩,(R u113 Z2708 113),(R Z4106 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4176 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,(R Z5269 u103 103),Z988,Z988⟩,⟨Z1850,(R Z6763 u64 64),Z1850,Z1850⟩,(R Z2783 u120 120)⟩,⟨⟨Z182,(R (R Z4588 u63 63) u127 127),Z182,Z182⟩,⟨(R u29 Z1255 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,(R (R Z7073 u16 16) u80 80),Z2045,Z2045⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z455,(R (R Z4819 u72 72) u106 106),Z455,Z455⟩,⟨(R u84 Z1450 84),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2317 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3527⟩,⟨⟨Z594,(R (R Z5050 u63 63) u127 127),Z594,Z594⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6176 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),(R Z7758 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4250 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1920 u103 103),Z6831,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2843⟩,⟨⟨Z259,(R (R Z4635 u103 103) u120 120),Z259,Z259⟩,⟨Z1330,(R Z5633 u106 106),Z1330,Z1330⟩,⟨(R u44 Z2151 44),(R Z7166 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z499,(R (R (R Z4875 u63 63) u72 72) u127 127),Z499,Z499⟩,⟨(R u93 Z1486 93),(R (R Z5806 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3575⟩,⟨⟨(R Z693 u16 16),(R (R Z5114 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6332 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2556 113),Z3877⟩⟩,⟨⟨⟨Z88,(R (R Z4418 u63 63) u127 127),Z88,Z88⟩,⟨(R Z1119 u24 24),Z5459,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1961,Z6875,Z1961,Z1961⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z297 u72 72),(R (R Z4706 u63 63) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1359,Z5675,Z1359,Z1359⟩,⟨(R Z2236 u108 108),(R (R Z7296 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3359⟩,⟨⟨Z542,(R (R Z4920 u63 63) u127 127),Z542,Z542⟩,⟨(R u29 Z1504 29),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3641⟩,⟨⟨(R Z771 u80 80),(R Z5167 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1788,Z6392,Z1788,Z1788⟩,(R u113 Z2613 113),(R (R (R Z4045 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4511 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1172 u24 24),(R Z5499 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1994,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1994,Z1994⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z4750 u63 63) u72 72) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1413,(R (R Z5725 u103 103) u106 106),Z1413,Z1413⟩,⟨(R u44 Z2257 44),(R (R Z7409 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3460⟩,⟨⟨Z561,Z4997,Z561,Z561⟩,⟨(R u93 Z1536 93),Z5992,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),Z7709,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3735⟩,⟨⟨(R Z907 u20 20),Z5220,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u44 Z1826 44),Z6592,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2731,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4187 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z5281 u120 120),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1857,(R (R Z6779 u16 16) u80 80),Z1857,Z1857⟩,Z2787⟩,⟨⟨(R u65 Z221 65),(R Z4595 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z5577 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(R (R Z7078 u16 16) u80 80),Z2067,Z2067⟩,(R Z3181 u64 64)⟩,⟨⟨Z466,(R Z4829 u72 72),Z466,Z466⟩,⟨(R Z1462 u124 124),(R (R Z5782 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3533⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5058,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6298 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7786 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6843,Z1940,Z1940⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z264,(R (R (R Z4648 u63 63) u103 103) u127 127),Z264,Z264⟩,⟨Z1343,(R (R Z5642 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2189,(R (R Z7173 u16 16) u80 80),Z2189,Z2189⟩,Z3319⟩,⟨⟨(R Z508 u106 106),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1492 93),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3596⟩,⟨⟨Z715,(R (R Z5137 u63 63) u127 127),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6341 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2576 49),(R Z3946 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1132 88),(R Z5473 u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1967,(R (R Z6902 u16 16) u80 80),Z1967,Z1967⟩,Z2990⟩,⟨⟨Z308,(R (R (R Z4719 u63 63) u120 120) u127 127),Z308,Z308⟩,⟨Z1369,(R Z5691 u106 106),Z1369,Z1369⟩,⟨(R Z2240 u108 108),(R (R Z7303 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3393⟩,⟨⟨Z546,Z4935,Z546,Z546⟩,⟨(R u29 Z1508 29),(R Z5853 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3671⟩,⟨⟨Z776,(R (R (R Z5177 u63 63) u106 106) u127 127),Z776,Z776⟩,⟨(R Z1812 u103 103),Z6444,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2626,Z4050⟩⟩,⟨⟨⟨Z152,(R Z4526 u106 106),Z152,Z152⟩,⟨(R u88 Z1180 88),(R (R Z5508 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2000,Z6995,Z2000,Z2000⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z360,(R Z4769 u72 72),Z360,Z360⟩,⟨(R u60 Z1420 60),(R Z5732 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z7415 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3465⟩,⟨⟨Z565,Z5007,Z565,Z565⟩,⟨(R u29 Z1556 29),Z6008,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z7723,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨Z926,Z5229,Z926,Z926⟩,⟨Z1830,Z6668,Z1830,Z1830⟩,Z2748,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R Z5286 u103 103),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1866 u108 108),(R (R Z6785 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2797⟩,⟨⟨(R u65 Z233 65),(R (R Z4619 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1309,(R (R Z5597 u63 63) u127 127),Z1309,Z1309⟩,⟨(R (R Z2082 u72 72) u120 120),Z7120,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3207⟩,⟨⟨Z476,(R (R (R Z4848 u63 63) u72 72) u127 127),Z476,Z476⟩,⟨(R u29 Z1473 29),(R Z5791 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3540⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5072 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u88 Z1643 88),(R (R Z6308 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2531 49),Z7805,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4362,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),(R Z5439 u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1947,Z6851,Z1947,Z1947⟩,(R u113 Z2927 113)⟩,⟨⟨Z282,(R (R (R Z4670 u63 63) u106 106) u127 127),Z282,Z282⟩,⟨Z1350,(R Z5648 u120 120),Z1350,Z1350⟩,⟨(R u44 Z2199 44),(R (R Z7196 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3331⟩,⟨⟨Z512,(R (R (R Z4893 u63 63) u72 72) u127 127),Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z5823 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3616⟩,⟨⟨(R Z721 u80 80),(R (R Z5156 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1751,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1751,Z1751⟩,(R u49 Z2589 49),(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1137 88),(R (R Z5481 u103 103) u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1972,(R (R Z6936 u16 16) u80 80),Z1972,Z1972⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z320,(R (R Z4732 u63 63) u127 127),Z320,Z320⟩,⟨Z1396,(R (R Z5701 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7369 u64 64),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3427⟩,⟨⟨Z551,Z4961,Z551,Z551⟩,⟨(R u93 Z1528 93),(R Z5864 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,Z7557,Z2469,Z2469⟩,Z3679⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5186 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),Z6528,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2651 u20 20),Z4086⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4539 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1184 88),(R (R Z5541 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2032,(R Z7030 u64 64),Z2032,Z2032⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4783 u63 63) u72 72) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1429 60),Z5738,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2301 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3495⟩,⟨⟨(R u44 Z574 44),Z5024,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1580 93),(R Z6026 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7735,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3762⟩,⟨⟨(R Z957 u20 20),(R (R Z5234 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1834,Z6696,Z1834,Z1834⟩,Z2759,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4164 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z970 84),(R (R Z5257 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1845,Z6737,Z1845,Z1845⟩,Z2780⟩,⟨⟨Z176,(R Z4574 u120 120),Z176,Z176⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z5561 u103 103),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2039,(R (R Z7068 u16 16) u80 80),Z2039,Z2039⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u65 Z441 65),(R Z4811 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1444 84),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3505⟩,⟨⟨(R u44 Z585 44),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1593 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z7745,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4226 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R Z5296 u106 106),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R (R Z6791 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z250,(R Z4626 u103 103),Z250,Z250⟩,⟨Z1323,Z5623,Z1323,Z1323⟩,⟨(R Z2133 u106 106),Z7148,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z491,(R (R Z4869 u72 72) u106 106),Z491,Z491⟩,⟨(R u29 Z1483 29),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5098 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z7840,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4378,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5453 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,Z2946⟩,⟨⟨(R Z294 u72 72),(R (R Z4690 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1356,Z5663,Z1356,Z1356⟩,⟨Z2233,Z7245,Z2233,Z2233⟩,Z3351⟩,⟨⟨Z536,Z4907,Z536,Z536⟩,⟨(R u29 Z1501 29),(R (R Z5839 u106 106) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R (R Z7479 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨(R Z747 u16 16),(R Z5161 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1763 u106 106),Z6366,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2604 113),(R (R Z4035 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4486 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5492 u106 106),Z1167,Z1167⟩,⟨Z1983,(R (R Z6942 u16 16) u80 80),Z1983,Z1983⟩,Z3045⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4743 u72 72) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1409,Z5719,Z1409,Z1409⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z7405 u16 16) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3455⟩,⟨⟨Z558,Z4977,Z558,Z558⟩,⟨(R u93 Z1533 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2485 u80 80),Z7697,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3688⟩,⟨⟨Z901,(R Z5214 u103 103),Z901,Z901⟩,⟨(R u44 Z1823 44),Z6552,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2713 113),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z5270 u106 106),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1851,(R (R Z6764 u16 16) u80 80),Z1851,Z1851⟩,(R Z2784 u120 120)⟩,⟨⟨(R u84 Z183 84),(R Z4591 u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1281 93),(R Z5570 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,(R (R Z7074 u16 16) u80 80),Z2046,Z2046⟩,Z3158⟩,⟨⟨Z459,(R Z4821 u72 72),Z459,Z459⟩,⟨Z1451,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1451,Z1451⟩,⟨(R u109 Z2318 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3528⟩,⟨⟨Z599,(R Z5052 u120 120),Z599,Z599⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6234 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2522,Z7770,Z2522,Z2522⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4251 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),(R Z5308 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,Z6839,Z1924,Z1924⟩,Z2846⟩,⟨⟨Z261,(R (R Z4636 u103 103) u120 120),Z261,Z261⟩,⟨Z1336,(R (R Z5634 u106 106) u120 120),Z1336,Z1336⟩,⟨(R u44 Z2152 44),Z7167,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z502,(R (R (R Z4876 u72 72) u103 103) u106 106),Z502,Z502⟩,⟨(R u93 Z1488 93),(R Z5807 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3589⟩,⟨⟨(R Z694 u16 16),Z5118,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2557 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4419 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1122 88),(R (R Z5463 u63 63) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1962,(R Z6883 u64 64),Z1962,Z1962⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z299 u72 72),(R (R Z4707 u63 63) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,(R (R Z5679 u63 63) u127 127),Z1360,Z1360⟩,⟨(R Z2237 u108 108),(R (R Z7298 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3372⟩,⟨⟨Z543,(R Z4929 u103 103),Z543,Z543⟩,⟨(R u29 Z1505 29),(R (R Z5848 u106 106) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R Z7483 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3642⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1789,Z6396,Z1789,Z1789⟩,(R u113 Z2615 113),(R (R (R Z4046 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4514,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),Z5501,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1996,Z6984,Z1996,Z1996⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z352 u103 103),(R Z4751 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1414,(R Z5726 u103 103),Z1414,Z1414⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3462⟩,⟨⟨Z562,(R (R Z5001 u63 63) u127 127),Z562,Z562⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z7710,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3738⟩,⟨⟨(R u84 Z920 84),(R (R Z5221 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u44 Z1827 44),Z6606,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2734,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4188 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5283,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1860,(R (R Z6782 u16 16) u80 80),Z1860,Z1860⟩,Z2791⟩,⟨⟨(R u65 Z226 65),(R Z4596 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7079 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z3182 u64 64)⟩,⟨⟨Z471,(R (R Z4831 u72 72) u106 106),Z471,Z471⟩,⟨(R u29 Z1468 29),(R Z5784 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3534⟩,⟨⟨(R Z615 u108 108),Z5064,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6300 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z7787,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z5434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R Z6847 u64 64),Z1943,Z1943⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z267,(R Z4656 u106 106),Z267,Z267⟩,⟨Z1345,(R Z5643 u120 120),Z1345,Z1345⟩,⟨(R u44 Z2191 44),(R Z7187 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3320⟩,⟨⟨(R Z509 u106 106),(R (R Z4884 u72 72) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1493 93),(R (R Z5816 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R (R Z7465 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3613⟩,⟨⟨(R Z718 u80 80),Z5142,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,(R (R Z6342 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2578 49),(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4434,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1133 88),(R Z5474 u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1968,(R (R Z6932 u16 16) u80 80),Z1968,Z1968⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z309,(R (R (R Z4720 u63 63) u120 120) u127 127),Z309,Z309⟩,⟨Z1374,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1374,Z1374⟩,⟨Z2241,(R (R Z7304 u16 16) u80 80),Z2241,Z2241⟩,Z3395⟩,⟨⟨Z547,(R (R Z4936 u63 63) u127 127),Z547,Z547⟩,⟨(R u29 Z1509 29),(R (R Z5856 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5179 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),Z6512,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2628,Z4062⟩⟩,⟨⟨⟨Z159,Z4530,Z159,Z159⟩,⟨(R u88 Z1181 88),(R (R Z5520 u63 63) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2001,Z7001,Z2001,Z2001⟩,(R u60 Z3061 60)⟩,⟨⟨Z366,(R Z4775 u72 72),Z366,Z366⟩,⟨(R u60 Z1423 60),(R Z5733 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2297 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3467⟩,⟨⟨Z567,(R (R Z5011 u63 63) u127 127),Z567,Z567⟩,⟨(R u29 Z1564 29),Z6012,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z7724,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3758⟩,⟨⟨Z934,Z5230,Z934,Z934⟩,⟨Z1831,(R Z6670 u64 64),Z1831,Z1831⟩,Z2749,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4210,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z5287 u103 103),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z1868 u108 108),(R (R Z6787 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2813 u63 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z4620 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,(R (R Z5607 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2083,Z7122,Z2083,Z2083⟩,Z3208⟩,⟨⟨Z478,(R (R Z4852 u72 72) u106 106),Z478,Z478⟩,⟨(R u29 Z1474 29),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3542⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5093,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u88 Z1647 88),(R (R Z6310 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2532 49),Z7806,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4366 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,Z5441,Z1091,Z1091⟩,⟨Z1948,(R Z6855 u64 64),Z1948,Z1948⟩,(R u113 Z2928 113)⟩,⟨⟨Z290,(R (R (R Z4671 u63 63) u106 106) u127 127),Z290,Z290⟩,⟨Z1352,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1352,Z1352⟩,⟨Z2229,(R (R Z7197 u16 16) u80 80),Z2229,Z2229⟩,Z3335⟩,⟨⟨Z518,(R (R (R Z4897 u63 63) u72 72) u127 127),Z518,Z518⟩,⟨(R u93 Z1497 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3617⟩,⟨⟨Z722,(R Z5157 u103 103),Z722,Z722⟩,⟨(R Z1759 u106 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2590 49),(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R (R Z5484 u103 103) u120 120),Z1141,Z1141⟩,⟨Z1973,(R (R Z6937 u16 16) u80 80),Z1973,Z1973⟩,(R Z2997 u106 106)⟩,⟨⟨Z323,(R Z4734 u72 72),Z323,Z323⟩,⟨Z1402,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1402,Z1402⟩,⟨(R u44 Z2246 44),Z7383,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3434⟩,⟨⟨Z554,(R Z4962 u120 120),Z554,Z554⟩,⟨(R u93 Z1529 93),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,Z7618,Z2475,Z2475⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5188 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z6534,Z1818,Z1818⟩,(R u84 Z2664 84),(R Z4094 u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4546,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1200,(R (R Z5550 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2033,Z7032,Z2033,Z2033⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4800 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u60 Z1432 60),(R (R Z5742 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3496⟩,⟨⟨(R u44 Z575 44),(R (R Z5028 u63 63) u127 127),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1581 93),Z6030,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z7736,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3763⟩,⟨⟨(R Z958 u20 20),(R Z5240 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1835 44),Z6704,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2768,(R Z4158 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4170,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z971 84),Z5263,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1847,(R (R Z6749 u16 16) u80 80),Z1847,Z1847⟩,(R Z2781 u120 120)⟩,⟨⟨(R u84 Z177 84),Z4582,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z5562 u103 103) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2040,(R (R Z7069 u16 16) u80 80),Z2040,Z2040⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,(R (R Z5752 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3506⟩,⟨⟨(R Z586 u16 16),(R (R Z5046 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1604 u127 127),Z6116,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2518 113),(R Z7747 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4238 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z255,(R Z4628 u103 103),Z255,Z255⟩,⟨Z1327,(R Z5627 u103 103),Z1327,Z1327⟩,⟨Z2145,(R Z7151 u64 64),Z2145,Z2145⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z496,(R (R Z4872 u72 72) u120 120),Z496,Z496⟩,⟨(R u93 Z1484 93),Z5802,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R (R Z7456 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3572⟩,⟨⟨Z671,(R (R Z5101 u63 63) u127 127),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6328 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7842 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4386,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1116 u24 24),(R Z5457 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1957,(R Z6873 u64 64),Z1957,Z1957⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z295 u72 72),(R (R Z4692 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1357,Z5666,Z1357,Z1357⟩,⟨Z2234,Z7278,Z2234,Z2234⟩,Z3352⟩,⟨⟨Z539,(R Z4913 u103 103),Z539,Z539⟩,⟨(R u29 Z1502 29),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3633⟩,⟨⟨(R Z748 u16 16),Z5163,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,Z6368,Z1765,Z1765⟩,(R u113 Z2605 113),(R (R Z4036 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z5493 u63 63) u106 106) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1984,(R (R Z6943 u16 16) u80 80),Z1984,Z1984⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4744 u72 72) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,Z5720,Z1410,Z1410⟩,⟨(R u44 Z2255 44),(R (R Z7406 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3456⟩,⟨⟨Z559,(R (R Z4978 u63 63) u127 127),Z559,Z559⟩,⟨(R u93 Z1534 93),Z5980,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7706,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3707⟩,⟨⟨(R Z904 u20 20),(R Z5215 u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1824,Z6578,Z1824,Z1824⟩,(R u113 Z2714 113),(R (R Z4117 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4184,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5276 u63 63) u127 127),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1854,Z6774,Z1854,Z1854⟩,Z2785⟩,⟨⟨(R u84 Z187 84),(R Z4592 u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1286 93),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,(R (R Z7076 u16 16) u80 80),Z2049,Z2049⟩,(R Z3179 u64 64)⟩,⟨⟨Z462,(R Z4824 u72 72),Z462,Z462⟩,⟨(R u84 Z1453 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2319 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3530⟩,⟨⟨Z605,(R (R (R Z5053 u63 63) u120 120) u127 127),Z605,Z605⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z7773,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4252 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1065,Z1065⟩,⟨Z1936,Z6840,Z1936,Z1936⟩,Z2852⟩,⟨⟨Z262,(R (R (R Z4646 u63 63) u103 103) u127 127),Z262,Z262⟩,⟨Z1337,(R Z5636 u106 106),Z1337,Z1337⟩,⟨Z2156,(R Z7169 u64 64),Z2156,Z2156⟩,Z3317⟩,⟨⟨Z506,(R (R (R Z4879 u72 72) u103 103) u120 120),Z506,Z506⟩,⟨(R u93 Z1489 93),Z5809,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3591⟩,⟨⟨(R Z695 u16 16),Z5125,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6338 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2558 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4420 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1124 88),(R Z5466 u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1963,(R (R Z6886 u16 16) u80 80),Z1963,Z1963⟩,Z2965⟩,⟨⟨Z300,(R (R Z4708 u63 63) u127 127),Z300,Z300⟩,⟨Z1365,(R Z5682 u103 103),Z1365,Z1365⟩,⟨(R Z2238 u108 108),(R (R Z7299 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3382⟩,⟨⟨Z544,(R Z4930 u106 106),Z544,Z544⟩,⟨(R u29 Z1506 29),(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3644⟩,⟨⟨(R Z773 u80 80),(R Z5173 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1799,Z6416,Z1799,Z1799⟩,(R u113 Z2616 113),(R (R (R Z4047 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z139,Z4518,Z139,Z139⟩,⟨(R u88 Z1177 88),(R (R Z5502 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1998,Z6992,Z1998,Z1998⟩,(R u60 Z3054 60)⟩,⟨⟨Z354,(R Z4755 u72 72),Z354,Z354⟩,⟨(R u60 Z1417 60),(R Z5727 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z7412 u16 16) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3463⟩,⟨⟨Z563,(R Z5004 u103 103),Z563,Z563⟩,⟨(R u29 Z1554 29),Z5998,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z7720,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3739⟩,⟨⟨(R u84 Z921 84),Z5225,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1828,Z6656,Z1828,Z1828⟩,Z2736,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4194,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5284 u63 63) u127 127),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1863,(R (R Z6783 u16 16) u80 80),Z1863,Z1863⟩,Z2793⟩,⟨⟨(R u65 Z227 65),(R Z4607 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1304,Z1304⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7080 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3195⟩,⟨⟨Z472,(R Z4836 u72 72),Z472,Z472⟩,⟨(R u29 Z1470 29),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3536⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5066 u106 106),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u88 Z1637 88),(R (R Z6306 u16 16) u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2529 49),(R Z7796 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4338 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z5435 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z6848,Z1945,Z1945⟩,Z2916⟩,⟨⟨Z270,(R (R Z4660 u106 106) u120 120),Z270,Z270⟩,⟨Z1348,Z5645,Z1348,Z1348⟩,⟨(R u44 Z2197 44),(R (R Z7191 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3325⟩,⟨⟨(R Z510 u106 106),(R (R Z4887 u72 72) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1494 93),(R (R (R Z5819 u103 103) u106 106) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3614⟩,⟨⟨(R Z719 u80 80),Z5143,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1735,(R (R Z6343 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2579 49),(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4436,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1135 88),Z5476,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1969,(R (R Z6933 u16 16) u80 80),Z1969,Z1969⟩,(R Z2994 u124 124)⟩,⟨⟨Z310,(R (R Z4730 u63 63) u127 127),Z310,Z310⟩,⟨Z1380,(R (R Z5697 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u44 Z2243 44),(R (R Z7305 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3397⟩,⟨⟨Z548,Z4952,Z548,Z548⟩,⟨(R u29 Z1510 29),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3675⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5182 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),Z6520,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u60 Z2633 60),Z4070⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4536,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1182 88),Z5527,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2002,Z7010,Z2002,Z2002⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4777 u72 72) u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1425,(R (R Z5734 u106 106) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2299 45),(R (R Z7418 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3488⟩,⟨⟨Z568,(R (R Z5020 u63 63) u127 127),Z568,Z568⟩,⟨(R u29 Z1565 29),Z6020,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z7730,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3759⟩,⟨⟨Z953,(R Z5231 u120 120),Z953,Z953⟩,⟨(R u44 Z1832 44),Z6676,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2750,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4218,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5288 u103 103) u120 120),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1869 u108 108),(R (R Z6788 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z244,(R (R Z4622 u103 103) u106 106),Z244,Z244⟩,⟨Z1318,(R (R Z5616 u63 63) u127 127),Z1318,Z1318⟩,⟨(R u45 Z2084 45),Z7125,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3209⟩,⟨⟨Z483,(R (R (R Z4858 u63 63) u72 72) u127 127),Z483,Z483⟩,⟨(R u29 Z1476 29),(R Z5796 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3543⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5095 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u88 Z1650 88),(R (R Z6312 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2549 113),(R Z7807 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4368 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z5442 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1950,Z6857,Z1950,Z1950⟩,(R u113 Z2933 113)⟩,⟨⟨Z291,(R (R (R Z4672 u63 63) u106 106) u127 127),Z291,Z291⟩,⟨Z1353,(R (R Z5652 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2230,(R (R Z7199 u16 16) u80 80),Z2230,Z2230⟩,Z3337⟩,⟨⟨Z519,(R (R Z4899 u72 72) u120 120),Z519,Z519⟩,⟨(R u93 Z1498 93),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3618⟩,⟨⟨Z724,(R Z5158 u106 106),Z724,Z724⟩,⟨(R Z1760 u106 106),Z6352,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2591 49),(R (R Z4023 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4466 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1146,Z1146⟩,⟨Z1974,(R (R Z6938 u16 16) u80 80),Z1974,Z1974⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z340,(R Z4736 u72 72),Z340,Z340⟩,⟨Z1406,(R (R Z5707 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z7400 u16 16) u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3451⟩,⟨⟨Z555,(R (R Z4965 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1530 93),(R (R Z5868 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u108 108),(R Z7622 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z6536,Z1819,Z1819⟩,(R u84 Z2670 84),(R Z4096 u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4550 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5558 u63 63) u127 127),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2034,(R (R Z7053 u16 16) u80 80),Z2034,Z2034⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u1 Z408 1),(R Z4804 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,(R Z5743 u120 120),Z1440,Z1440⟩,⟨(R u45 Z2304 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3498⟩,⟨⟨Z579,(R (R Z5029 u103 103) u106 106),Z579,Z579⟩,⟨(R u93 Z1582 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z7738,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3764⟩,⟨⟨(R Z959 u20 20),Z5242,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1836 44),(R (R Z6716 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2769,(R Z4159 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4174 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z5267 u63 63) u127 127),Z979,Z979⟩,⟨Z1848,Z6759,Z1848,Z1848⟩,(R Z2782 u120 120)⟩,⟨⟨(R u84 Z181 84),(R (R Z4587 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1254,(R Z5564 u103 103),Z1254,Z1254⟩,⟨Z2044,(R (R Z7071 u16 16) u80 80),Z2044,Z2044⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z447 65),(R Z4814 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1447 84),(R (R Z5760 u63 63) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2316 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3524⟩,⟨⟨Z593,(R Z5047 u120 120),Z593,Z593⟩,⟨Z1606,Z6155,Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z7754,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1050 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1917 109),Z6813,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2841⟩,⟨⟨Z258,(R (R Z4634 u103 103) u120 120),Z258,Z258⟩,⟨Z1329,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1329,Z1329⟩,⟨(R u44 Z2150 44),Z7160,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z497,(R Z4874 u72 72),Z497,Z497⟩,⟨(R u93 Z1485 93),(R Z5803 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3574⟩,⟨⟨(R Z692 u16 16),Z5110,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6330 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z7843,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1117 u24 24),Z5458,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1960,Z6874,Z1960,Z1960⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z296 u72 72),(R (R Z4705 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1358,(R (R Z5671 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2235,(R (R Z7294 u16 16) u80 80),Z2235,Z2235⟩,Z3357⟩,⟨⟨Z541,Z4916,Z541,Z541⟩,⟨(R u29 Z1503 29),(R Z5845 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3639⟩,⟨⟨Z750,(R Z5166 u103 103),Z750,Z750⟩,⟨Z1770,Z6388,Z1770,Z1770⟩,(R u113 Z2612 113),(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4510 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1171 u24 24),(R (R Z5498 u63 63) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1987,(R (R Z6944 u16 16) u80 80),Z1987,Z1987⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4747 u72 72) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1411,(R (R Z5724 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z7408 u16 16) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3458⟩,⟨⟨Z560,(R (R Z4990 u63 63) u127 127),Z560,Z560⟩,⟨(R u93 Z1535 93),Z5988,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7707,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3733⟩,⟨⟨(R Z906 u20 20),(R Z5218 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1825,Z6580,Z1825,Z1825⟩,(R u113 Z2726 113),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4186 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z5278 u106 106),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1856,(R Z6778 u64 64),Z1856,Z1856⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z189 u72 72),(R Z4594 u106 106),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,(R (R Z7077 u16 16) u80 80),Z2050,Z2050⟩,(R Z3180 u64 64)⟩,⟨⟨Z465,(R (R (R Z4825 u63 63) u72 72) u127 127),Z465,Z465⟩,⟨(R u84 Z1456 84),Z5781,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2320 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3531⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5056 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6296 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7775 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6842,Z1937,Z1937⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z263,(R (R (R Z4647 u63 63) u103 103) u127 127),Z263,Z263⟩,⟨Z1341,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1341,Z1341⟩,⟨Z2161,Z7170,Z2161,Z2161⟩,Z3318⟩,⟨⟨(R Z507 u106 106),(R (R Z4881 u72 72) u103 103),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1490 93),(R (R Z5810 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3595⟩,⟨⟨Z714,Z5133,Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6340 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2574,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4422,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1125 88),(R (R Z5472 u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1966,Z6890,Z1966,Z1966⟩,Z2979⟩,⟨⟨Z305,(R (R (R Z4718 u63 63) u120 120) u127 127),Z305,Z305⟩,⟨Z1368,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1368,Z1368⟩,⟨(R Z2239 u108 108),(R (R Z7301 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3392⟩,⟨⟨Z545,Z4931,Z545,Z545⟩,⟨(R u29 Z1507 29),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3649⟩,⟨⟨(R Z774 u80 80),(R Z5176 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1800,Z6440,Z1800,Z1800⟩,(R u113 Z2617 113),(R (R (R Z4048 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4522 u103 103),Z141,Z141⟩,⟨(R u88 Z1178 88),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1999,Z6993,Z1999,Z1999⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z357,(R (R (R Z4767 u63 63) u72 72) u127 127),Z357,Z357⟩,⟨Z1419,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1419,Z1419⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z7414 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3464⟩,⟨⟨Z564,(R Z5005 u106 106),Z564,Z564⟩,⟨(R u29 Z1555 29),Z6006,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z7721,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3741⟩,⟨⟨(R u84 Z923 84),(R Z5228 u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u44 Z1829 44),Z6664,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2744,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4202,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1031 84),(R (R Z5285 u103 103) u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1865 u108 108),(R (R Z6784 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2794⟩,⟨⟨(R u65 Z232 65),(R (R Z4618 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z5586 u63 63) u127 127),Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3197⟩,⟨⟨Z475,(R (R (R Z4837 u63 63) u72 72) u127 127),Z475,Z475⟩,⟨(R u29 Z1472 29),(R (R Z5788 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3538⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5068,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u88 Z1641 88),(R (R Z6307 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2530 49),Z7803,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4342 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z5436 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z6850,Z1946,Z1946⟩,(R u113 Z2921 113)⟩,⟨⟨Z281,(R Z4666 u106 106),Z281,Z281⟩,⟨Z1349,(R (R Z5646 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u44 Z2198 44),(R (R Z7192 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3328⟩,⟨⟨(R Z511 u106 106),(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1495 93),(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3615⟩,⟨⟨(R Z720 u80 80),(R (R Z5147 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1736,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1736,Z1736⟩,(R u49 Z2588 49),(R (R Z4019 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4442 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1136 88),(R (R Z5480 u63 63) u127 127),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1971,(R (R Z6935 u16 16) u80 80),Z1971,Z1971⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z315,(R (R Z4731 u63 63) u127 127),Z315,Z315⟩,⟨Z1383,(R Z5698 u120 120),Z1383,Z1383⟩,⟨(R u44 Z2244 44),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3412⟩,⟨⟨Z550,(R Z4958 u103 103),Z550,Z550⟩,⟨(R u93 Z1527 93),(R (R Z5862 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7556 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5183 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,Z6524,Z1815,Z1815⟩,(R u60 Z2645 60),Z4074⟩⟩,⟨⟨⟨Z163,(R Z4538 u120 120),Z163,Z163⟩,⟨(R u88 Z1183 88),(R (R Z5531 u63 63) u127 127),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2030,(R Z7026 u64 64),Z2030,Z2030⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4780 u72 72) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u60 Z1426 60),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2300 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3489⟩,⟨⟨(R u44 Z569 44),(R Z5022 u106 106),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1567 29),Z6024,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z7733,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3761⟩,⟨⟨Z954,Z5233,Z954,Z954⟩,⟨(R u44 Z1833 44),Z6695,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2754,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4222 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1870 u108 108),(R (R Z6789 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z247,(R (R Z4623 u103 103) u106 106),Z247,Z247⟩,⟨Z1321,Z5620,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z7126,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3306⟩,⟨⟨Z486,(R Z4863 u72 72),Z486,Z486⟩,⟨(R u29 Z1477 29),(R Z5797 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z3563⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5096,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1655 u80 80),(R (R Z6314 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R Z7817 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R Z5447 u106 106),Z1102,Z1102⟩,⟨Z1951,Z6858,Z1951,Z1951⟩,(R u113 Z2934 113)⟩,⟨⟨Z292,(R Z4678 u120 120),Z292,Z292⟩,⟨Z1354,Z5658,Z1354,Z1354⟩,⟨Z2231,(R (R Z7200 u16 16) u80 80),Z2231,Z2231⟩,Z3339⟩,⟨⟨Z522,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),Z522,Z522⟩,⟨(R u93 Z1499 93),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3619⟩,⟨⟨(R Z745 u16 16),Z5159,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1761,Z6360,Z1761,Z1761⟩,(R u113 Z2602 113),(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4474,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R Z5488 u106 106),Z1148,Z1148⟩,⟨Z1975,(R (R Z6940 u16 16) u80 80),Z1975,Z1975⟩,(R u60 Z3009 60)⟩,⟨⟨Z343,(R Z4737 u72 72),Z343,Z343⟩,⟨Z1407,(R (R Z5716 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z7402 u16 16) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3452⟩,⟨⟨Z556,Z4973,Z556,Z556⟩,⟨(R u93 Z1531 93),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7688,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5192 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1820 44),Z6546,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2675 u120 120) u124 124),Z4104⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4551 u63 63) u127 127),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1229 88),(R (R Z5559 u103 103) u106 106),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2036,Z7060,Z2036,Z2036⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z434 65),(R (R Z4806 u72 72) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),Z5745,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2312 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3500⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1590 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z7740 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3765⟩,⟨⟨(R Z960 u20 20),(R (R Z5246 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z6720,Z1837,Z1837⟩,Z2777,(R Z4160 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22316 ok22316)
