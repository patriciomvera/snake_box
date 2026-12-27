import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 135250333057104) (lf 57349)) (node (lf 100617059360903) (lf 107215269249088) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 1008898686111711262) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 9371954907919625748556) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3342691) (lf 140746078846984) (lf 5033271307)) (node (lf 131403384938639) (lf 15033172035) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 1144024267790205000) (lf 44535523139599) (lf 44535523139599)) (node (lf 1925227) (lf 135247849283592) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 13087408252) (lf 1044925280483409956) (lf 14161207443)) (node (lf 135802102669463) (lf 918833289694380084) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 8264952088618760306734) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 738675561106538518) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 112161460944931) (lf 1062977062656868420) (lf 1286173)) (node (lf 12953559197) (lf 6715398554930970476572) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 7822284278442500816950) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 140747891277872) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 3260741) (lf 1130538761970434152) (lf 1597575)) (node (lf 1400875) (lf 918844280247222307) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 7896071241543333707806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 9371909876321398472788) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 3482023) (lf 1044953867785797640) (lf 112709673787531)) (node (lf 12148170899) (lf 819740903752515612) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644899552838074382) (lf 1376380) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 1130512367516958732) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 107212853329948) (lf 1098969576328790054) (lf 12147925125)) (node (lf 171527639580724) (lf 12886081600) (lf 171527639580724) (lf 171527639580724)) (node (lf 135804116066455) (lf 900815588220796974) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365750) (lf 90170355908644) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 855771350710796430) (lf 918828887084392492) (lf 9076861042636729712710) (lf 855771350710796430)) (node (lf 12953575607) (lf 9371756723147742019612) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 139650191573046) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 138001997414468) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 1153055653616320539) (lf 4630683653)) (node (lf 26941055082509) (lf 1008918473160097859) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9371954882630858309662) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 85221546491912) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 738668409583337486) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 86871082909726) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 8264961094718503436332) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 738675560569667598) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 774706001822973982) (lf 1153049056546455600) (lf 10671546515)) (node (lf 516123) (lf 116557897236564) (lf 516123) (lf 516123)) (node (lf 123709622509781) (lf 7084369478396991160372) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089087) (lf 91269867536422) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 963865983540813870) (lf 1153052355081388112) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 9371810766343270563868) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321375) (lf 1144019866924728384) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 135250333057092) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 108856349163528) (lf 4765048839)) (node (lf 26941189349415) (lf 139651063988302) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 918833291304992820) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 10402430984) (lf 16577781959) (lf 16577781959))) (node (node (lf 783705509597364358) (lf 105562780491840) (lf 891795194289618966) (lf 783705509597364358)) (node (lf 31339772796967) (lf 864785696119324716) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 954857684640317484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 747682760227078164) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563860629) (lf 1008895937332641822) (lf 1044943972181000260) (lf 14563860629)) (node (lf 2056363) (lf 900812294920405020) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 12080234548) (lf 680011) (lf 680011)) (node (lf 70927023611969) (lf 1130538757541249062) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229502117) (lf 13087703092) (lf 9445831974898843418734) (lf 125906229502117)) (node (lf 46734412128261) (lf 116558702215196) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709958095064) (lf 13422411848) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359023) (lf 1107994370387132486) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 1044953871208480856) (lf 155655)) (node (lf 8486285992611741450374) (lf 1008911876090257472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8264925058224903012382) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 14227767374) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3228009) (lf 1062958370958917640) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1335420) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61029271347279) (lf 13691584588) (lf 61029271347279) (lf 61029271347279)) (node (lf 16040960235) (lf 698136016963354636) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 711654507528044572) (lf 1107975676206120996) (lf 46731190509573)) (node (lf 135802505322663) (lf 864791193677463606) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 100067235512366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975162423) (lf 85222218039318) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 85837127663780156267462668) (lf 123156577935456) (lf 1108015258624950340) (lf 85837127663780156267462668)) (node (lf 864795044384964764) (lf 783712102304301084) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8389402717) (lf 9371846809433940754486) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 1130512370469748792) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1099008061853302892) (lf 1335443)) (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 918821190637289502) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1144030862041382996) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743109) (lf 3252619) (lf 1108013059601661960) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 85771571281948) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 7527055302971760164908) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 1044920335097200652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670533) (lf 1008895937198424092) (lf 9076897053841562697766) (lf 117108525670533)) (node (lf 101717107974313) (lf 13422952520) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076770979996205891734) (lf 918829989817319470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 90170356006948) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8191210140077751713934) (lf 954857684640227372) (lf 1044953867785797712) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 7822239228152575868956) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 109964048269376) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 138003205521476) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 81369229328392) (lf 11074183301)) (node (lf 59926403915789) (lf 112158508154947) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 783720904437121068) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 85222083428360) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3506559) (lf 738671708118220820) (lf 43433863667727)) (node (lf 101716973625493) (lf 86871083286558) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 7822284272944942678060) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248936169) (lf 85221681168398) (lf 17248936169) (lf 17248936169))) (node (node (lf 12282224791) (lf 819741998096760862) (lf 1153055653616320560) (lf 12282224791)) (node (lf 1548467) (lf 1179772) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 864790089736650804) (lf 15101272279) (lf 15101272279)) (node (lf 115457138711704186634616894) (lf 91269867634726) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351717) (lf 11677491246) (lf 9003074076237361938520) (lf 1351717)) (node (lf 140750441922748) (lf 7896125283639350624284) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843297) (lf 954868682440998976) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 140754333728836) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 101159633616904) (lf 11208417415)) (node (lf 61026184060967) (lf 14228676692) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 900825489865244736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 10402529288) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731948684) (lf 112159850332195) (lf 9076861016248450646038) (lf 9731948684)) (node (lf 65424767508519) (lf 11543904300) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716114) (lf 8265096202707324796972) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 64329148440629) (lf 81368424079380) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14496743572) (lf 10940039198) (lf 1107994367903711300) (lf 14496743572)) (node (lf 4362575925) (lf 11275567132) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 9371900851529957670964) (lf 1810635) (lf 1810635)) (node (lf 17249067233) (lf 108862053597232) (lf 17249067233) (lf 17249067233))) (node (node (lf 8412526037914533249156) (lf 900827140072210486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 963856090486456348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589652184) (lf 13422788680) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211569) (lf 118757658394704) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1153040262265569368) (lf 1106053)) (node (lf 128104447402149) (lf 12885450816) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 98966650126366) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 117656066375758) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888523) (lf 3195245) (lf 1153030364848504840) (lf 24740957888523)) (node (lf 167129056133164) (lf 17046683715) (lf 167129056133164) (lf 167129056133164)) (node (lf 61028197556239) (lf 1008922876038611028) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792478797) (lf 747682759690207244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10537312403) (lf 878296495806578716) (lf 9076861023945032040484) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 954863186225037366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 7527136368864564609070) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421719) (lf 1044920335768289302) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 990878240020267148) (lf 810742495423397932) (lf 1044943972181082182) (lf 990878240020267148)) (node (lf 4362592287) (lf 9371729701549977747484) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 12214452278) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 1044936279022436408) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3375437) (lf 1108015258960576620) (lf 872488965)) (node (lf 8633859947400709554314) (lf 109964250021960) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 1008893184392675358) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 139652339056726) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 3375485) (lf 1153055653616320520) (lf 112711552868493)) (node (lf 29140480991253) (lf 1144000076923781148) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513262256791060552) (lf 7084360466799689891884) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13503584176538450182190) (lf 1071941932861472780) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47832446984211) (lf 10469531676) (lf 134148203774000) (lf 47832446984211)) (node (lf 12416639145) (lf 13691387980) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348821) (lf 116559910174766) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 1044925283906158628) (lf 2056435) (lf 2056435))) (node (node (lf 6510092317) (lf 1144008871808360492) (lf 1153040260453302352) (lf 6510092317)) (node (lf 17114325167) (lf 9371765730346996776988) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 7822338327135587500096) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 138004547862596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3473749) (lf 82468740972552) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 116553870327875) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 1008900885806055468) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118569510) (lf 91269867290632) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 87420906365067) (lf 89620802043934) (lf 81369229721620) (lf 87420906365067)) (node (lf 134702322458773) (lf 105564391735360) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 9371810775139363586092) (lf 51132995510293) (lf 51132995510293)) (node (lf 17181819116) (lf 1044920335231418382) (lf 17181819116) (lf 17181819116))) (node (node (lf 14429905047) (lf 900806791725080606) (lf 1062950674377506872) (lf 14429905047)) (node (lf 1564851) (lf 6641539521041959993372) (lf 1564851) (lf 1564851)) (node (lf 14564368585) (lf 9371810779537410097204) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106334) (lf 1044926383417786406) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10773348927598900822020) (lf 864790095440904244) (lf 9445840970003470270552) (lf 10773348927598900822020)) (node (lf 581699) (lf 9371864809538799108124) (lf 581699) (lf 581699)) (node (lf 70925010280529) (lf 123158187999296) (lf 70925010280529) (lf 70925010280529)) (node (lf 3162407) (lf 1044943975603830854) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989884648439812) (lf 3375457) (lf 108856349327368) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 14362632278) (lf 61026049777679) (lf 61026049777679)) (node (lf 129757137707210) (lf 12886278208) (lf 129757137707210) (lf 129757137707210)) (node (lf 197919140266056) (lf 127553751547912) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1187982) (lf 116557896908867) (lf 1098968476816900132) (lf 1187982)) (node (lf 65424633159703) (lf 864786795630952494) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 117659287601196) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798452) (lf 85222083919892) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1269787) (lf 86869740642334) (lf 129749620490308) (lf 1269787)) (node (lf 4094074925) (lf 7084324429206577840156) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 123157382692916) (lf 1827019) (lf 1827019)) (node (lf 141304291655872) (lf 118757658394672) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10846928735012479320070) (lf 12215148598) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 139648446742556) (lf 56630687948871) (lf 56630687948871)) (node (lf 827459) (lf 13690847308) (lf 827459) (lf 827459)) (node (lf 3375413) (lf 129752774836304) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1130534363923857512) (lf 1597573)) (node (lf 127554691580068) (lf 107215269625920) (lf 127554691580068) (lf 127554691580068)) (node (lf 57730333745223) (lf 8264961087021922041886) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 1015886) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3162479) (lf 130849266335752) (lf 9887797121270128132100)) (node (lf 1466419) (lf 711654512695427100) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 14362673238) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 828747552983023628) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525670547) (lf 900827138327379996) (lf 891803990382641190) (lf 117108525670547)) (node (lf 1515577) (lf 918839886764146752) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 8265006131814288850990) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 1130538756467507222) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 878307491996762156) (lf 1107994367903793222) (lf 1302559)) (node (lf 8523341879) (lf 7527082315773431414812) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 9371909859828724056118) (lf 15101305045) (lf 15101305045)) (node (lf 3522827) (lf 1130538758749208632) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1108016360619688046) (lf 1409392645)) (node (lf 59926672416811) (lf 112163272900684) (lf 59926672416811) (lf 59926672416811)) (node (lf 15570903238) (lf 116558836432926) (lf 15570903238) (lf 15570903238)) (node (lf 16443547813) (lf 17046683772) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 1152998479011381260) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 819742003264143390) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 810742499248603180) (lf 16309199059) (lf 16309199059)) (node (lf 17114718439) (lf 1107970729880502284) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256632915856606773254) (lf 1144000075715076124) (lf 134148203872304) (lf 10256632915856606773254)) (node (lf 12953526441) (lf 1179726) (lf 12953526441) (lf 12953526441)) (node (lf 12691792317210438565960) (lf 123156980039726) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 114852675792889672658419772) (lf 1098968479434702884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 303139) (lf 918829992434565166) (lf 1099008059235991632) (lf 303139)) (node (lf 4362543153) (lf 7822284264148849655836) (lf 4362543153) (lf 4362543153)) (node (lf 6375989279) (lf 954868679756595264) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 134150821412932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 91264028819464) (lf 2617368583)) (node (lf 1062944631225090188) (lf 1597518) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132727140421) (lf 963865989043896366) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257831) (lf 8254783496) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 107213927612460) (lf 9076861015148939018260) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 1376400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 7822338316140471222316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 1130534357884059662) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 107212987547678) (lf 9445831945212029468728) (lf 118208171532423)) (node (lf 1466539) (lf 711654511353249820) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 112162266251316) (lf 761939) (lf 761939)) (node (lf 9408965512754617893054) (lf 1071947981182058534) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 963869282075697204) (lf 9076897092324469669996) (lf 125905692598437)) (node (lf 1663171) (lf 85770229104668) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537232) (lf 139650862661696) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326247) (lf 1071965573368102982) (lf 3326247) (lf 3326247)))) (node (node (node (lf 145140366778372) (lf 3162467) (lf 129749620391944) (lf 145140366778372)) (node (lf 91277957943849737030778894) (lf 117660831416406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097464460) (lf 954873083440300104) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638241481) (lf 130852286480392) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422740499) (lf 1335440) (lf 90165322743844) (lf 3422740499)) (node (lf 101717107957927) (lf 954858788178526254) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 9371954890327439704108) (lf 48934106587159) (lf 48934106587159)) (node (lf 134706416484532) (lf 1130533258775068692) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1286299) (lf 94569274638371) (lf 140746078945348) (lf 1286299)) (node (lf 8389107757) (lf 7895981168451274506268) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 1144013269855338548) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 130852286480432) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 1144014369366499382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 810740302507048990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 9371900864724097204300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 134148203872283) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3309881) (lf 138005219033168) (lf 90117)) (node (lf 127005875364007) (lf 954868679756505152) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 11275583518) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 13691224140) (lf 1876131) (lf 1876131))) (node (node (lf 80396297311661228071944203) (lf 3539303) (lf 108857020432392) (lf 80396297311661228071944203)) (node (lf 855780147877691534) (lf 15033983072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232238784583) (lf 112161460961356) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449976939) (lf 135250333057032) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 139648916652158) (lf 1062939679261327396) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 98965710815284) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003799) (lf 98967723868206) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260727) (lf 747682760361295894) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1946329101) (lf 112163273637964) (lf 1108013059601662020) (lf 1946329101)) (node (lf 12685058221) (lf 7084333436405832597532) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 105565330604086) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 101165472186424) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1153049058358591592) (lf 1204363)) (node (lf 3154485291) (lf 918844280247222339) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 8265006123018195828766) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 123159530176596) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3195253) (lf 1062968266563715080) (lf 95118293049483)) (node (lf 16308936883) (lf 864776900026302492) (lf 16308936883) (lf 16308936883)) (node (lf 44535523156041) (lf 17047027838) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906480301) (lf 85221547048972) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408773) (lf 954848888547205148) (lf 1153012772662542374) (lf 14295408773)) (node (lf 171528109367350) (lf 105562780958784) (lf 171528109367350) (lf 171528109367350)) (node (lf 9076798002144061571270) (lf 109962840309806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280234678) (lf 891802896575283236) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 999886538786652302) (lf 918841537910636588) (lf 9076870049835984470086) (lf 999886538786652302)) (node (lf 12953575599) (lf 7084369465202851627036) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 7527172407557188288576) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 10402529348) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 1153056753127964699) (lf 4630814725)) (node (lf 59926672416805) (lf 13691543628) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 10604216350) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 137998104625160) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582788) (lf 3408255) (lf 1098956382189256718) (lf 7527046286980976582788)) (node (lf 134702591025331) (lf 954849992085504030) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972369477) (lf 100067101294636) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144045712696983726) (lf 747682759824424974) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282159251) (lf 783715955963707422) (lf 1099008059235991600) (lf 12282159251)) (node (lf 417835) (lf 1144030863249358932) (lf 417835) (lf 417835)) (node (lf 119311441764553) (lf 100067638165556) (lf 119311441764553) (lf 119311441764553)) (node (lf 70927023792239) (lf 137999849914406) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1368227) (lf 1008901984982138926) (lf 1108019656671526992) (lf 1368227)) (node (lf 106115624304824) (lf 7527172387765978988572) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114587351) (lf 7896161332227578953792) (lf 17114587351) (lf 17114587351)) (node (lf 3244321) (lf 138005219033156) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 5369102344) (lf 10134610055)) (node (lf 61026184060971) (lf 1008922871206674499) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 1008905283852566580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 16844881928) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908618) (lf 107215269789760) (lf 82468741349398) (lf 783713206245908618)) (node (lf 31339772796951) (lf 918828891647868972) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771155) (lf 963864884029276204) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 1130494775867523092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14564139159) (lf 1008893184392585246) (lf 1062958370958917700) (lf 14564139159)) (node (lf 2056347) (lf 918826693429919772) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 98964368638004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889394241) (lf 101165472088112) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6641602578041397330052) (lf 98964368547892) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904130) (lf 954848891231698972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942040) (lf 116561655005256) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457327) (lf 1130538759688732742) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 1062968269717995608) (lf 548871)) (node (lf 8486322021408760414342) (lf 1008913531800387648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 95668115193886) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 116556554731598) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3309929) (lf 1071965570347876360) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1015875) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806735) (lf 1144026466813460556) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1130484879725854732) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 878288799225069596) (lf 1153011673150914596) (lf 46732801187861)) (node (lf 135801968320663) (lf 900819990696493110) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 819750798014988334) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 137998776172566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 1376419) (lf 1099009158747635780) (lf 103914386137229)) (node (lf 1564735) (lf 7822203199355556839452) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 7822338321638029361206) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 101165472284728) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1130537662727225452) (lf 1597587)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 7896125284738862252062) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 123159664394326) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787525) (lf 3449251) (lf 1153049056546455560) (lf 112709673787525)) (node (lf 1482805) (lf 1008892088102420508) (lf 1482805) (lf 1482805)) (node (lf 1513254010252525640) (lf 7822203208151649861676) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 61030076637231) (lf 1130531059214909452) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7822230220957683957892) (lf 1008913529384468508) (lf 9445831935316424818726) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 109960827469896) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 954858784151945262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 90168208523300) (lf 1024123) (lf 1024123))) (node (node (lf 4362330141) (lf 1008900880973979692) (lf 1062968266563715152) (lf 4362330141)) (node (lf 12819292319) (lf 7896026204447548293148) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 900825486912454720) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 127553751547972) (lf 3277079) (lf 3277079)))) (node (node (node (lf 90169886736517) (lf 3375445) (lf 747680004065902600) (lf 90169886736517)) (node (lf 90671650296583557193433100) (lf 112163273277516) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 900814494748966956) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 85222217662472) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879698046982) (lf 3539327) (lf 81369229557780) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 1144001176435408926) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 7896071249239915102252) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248919785) (lf 891797947900542990) (lf 17248919785) (lf 17248919785))) (node (node (lf 14429708439) (lf 864780749256523806) (lf 1153056753127964720) (lf 14429708439)) (node (lf 1548459) (lf 17046831230) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 7896071253637961613364) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186097745982) (lf 137999850012710) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 29140078338053) (lf 13087653934) (lf 9076861052532334362712) (lf 29140078338053)) (node (lf 140750441922744) (lf 8265060165114212745244) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338137) (lf 9371900858127027437632) (lf 6510338137) (lf 6510338137)) (node (lf 3260709) (lf 108862053679174) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 891813885987192840) (lf 13355901063)) (node (lf 34637904994319) (lf 116556554731587) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 918839888374759488) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 197919140266084) (lf 16844980232) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9731948684) (lf 112159850332227) (lf 9076897045045469675542) (lf 9731948684)) (node (lf 65424767508503) (lf 94567664681004) (lf 65424767508503) (lf 65424767508503)) (node (lf 990910679573217428) (lf 116559775957036) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727329300565) (lf 85222083821588) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118759605059732) (lf 10603749406) (lf 1153030364848504900) (lf 118759605059732)) (node (lf 4362575917) (lf 92369446731804) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 117659824472116) (lf 2056413) (lf 2056413)) (node (lf 17249067201) (lf 138001997414448) (lf 17249067201) (lf 17249067201))) (node (node (lf 8412526040113556504708) (lf 918834384642531382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 9371909845535072895004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 139651399532616) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 138003205521488) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1062977065811017832) (lf 1138821)) (node (lf 128105521160359) (lf 13087801408) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852103) (lf 810734802667208734) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 1144031961552699470) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932939) (lf 3244397) (lf 118753162035208) (lf 42333143932939)) (node (lf 1369129474381430828) (lf 17047249022) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61029271330887) (lf 14228455508) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792478765) (lf 1130494775330652172) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12147925139) (lf 878300893853155356) (lf 9445831934216913190948) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 12214992950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 864786791201767470) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310421687) (lf 1130531059885998102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990895282651873428) (lf 819749694678155308) (lf 1062958370958999622) (lf 990895282651873428)) (node (lf 8523358271) (lf 6715425576528734748700) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 116560447045686) (lf 8389369933) (lf 8389369933)) (node (lf 3391755) (lf 1130531062167699512) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1130538762238869612) (lf 1409359877)) (node (lf 1417261) (lf 1144024269602144328) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 10603839518) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 1144031961553010774) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 3391869) (lf 1153056753127964680) (lf 95118293049477)) (node (lf 31339638464533) (lf 92369581113374) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 7527082324569524437036) (lf 1728595) (lf 1728595)) (node (lf 13503516619794991923246) (lf 1130534357749841932) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 30238650327047) (lf 13087506460) (lf 140746078847024) (lf 30238650327047)) (node (lf 106115288703145) (lf 112159850725452) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106603593) (lf 954858786836348974) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 1062939682415673380) (lf 2056427) (lf 2056427))) (node (node (lf 158333969612828) (lf 810743594935025710) (lf 1062977062656868432) (lf 158333969612828)) (node (lf 17114325151) (lf 7379562406379015110684) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 7896125303430559924288) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 130852286480452) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 90164517175304) (lf 2617319431)) (node (lf 130303739076749) (lf 117653516173379) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 864786797241565230) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 137999849668616) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 86871082819614) (lf 891794095449096212) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 109962438246472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327672045589) (lf 7527172396562072010796) (lf 64327672045589) (lf 64327672045589)) (node (lf 17181819112) (lf 1130531059349127182) (lf 17181819112) (lf 17181819112))) (node (node (lf 100615985488019) (lf 918821190502998046) (lf 891813886658396216) (lf 100615985488019)) (node (lf 1564843) (lf 7084261378811794538524) (lf 1564843) (lf 1564843)) (node (lf 15101272265) (lf 7527172400960118521908) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106302) (lf 1130531060959739942) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044026257412) (lf 864790088998453300) (lf 9076861061328427384936) (lf 88255274414894044026257412)) (node (lf 614467) (lf 954848888547295260) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 1008911877969543232) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 1130531063107223622) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188989884648439812) (lf 3408225) (lf 5369266184) (lf 1188989884648439812)) (node (lf 91276186993368266130636814) (lf 14362001475) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 120960038027404) (lf 105564391571520) (lf 120960038027404) (lf 120960038027404)) (node (lf 197919140249672) (lf 138004279394312) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1187980) (lf 116561319952468) (lf 1153011673150652452) (lf 1187980)) (node (lf 93696104730989123407855654) (lf 900815592649981998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854716052) (lf 9371909854331165917228) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 13724904574675183108148) (lf 137998642053140) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 107212987924510) (lf 130849266335812) (lf 237595)) (node (lf 4094074909) (lf 7527046286976412385308) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 9371954894725486215220) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 127553751547952) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912193109418018) (lf 12214362166) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47834057990151) (lf 1144000075715805212) (lf 47834057990151) (lf 47834057990151)) (node (lf 827427) (lf 7896161338824648720460) (lf 827427) (lf 827427)) (node (lf 3424565) (lf 138004547862608) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1099005862830047336) (lf 1138823)) (node (lf 1044936279962468516) (lf 1144019869408149568) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 100066161770526) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 17046683726) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121271134789636) (lf 3244399) (lf 134148203872264) (lf 9887797121271134789636)) (node (lf 3691421747) (lf 92369446895644) (lf 3691421747) (lf 3691421747)) (node (lf 100949364581849158054887438) (lf 15033761888) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906726093) (lf 85221546950668) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537312389) (lf 918820090991370268) (lf 91264834371622) (lf 10537312389)) (node (lf 35737953558581) (lf 105562780581952) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 105564793733166) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 747687708499165220) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 2080563215) (lf 900814488306475052) (lf 1153030364848586822) (lf 2080563215)) (node (lf 4228243487) (lf 810733700068573212) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 123157516910646) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1153022670079524920) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 1153052356893474926) (lf 2483134469)) (node (lf 24741897609229) (lf 954875276826345539) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557845983430) (lf 117658348077086) (lf 127557845983430) (lf 127557845983430)) (node (lf 1892455) (lf 10402881616) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 9445705820233207054348) (lf 7526974222789667537028)) (node (lf 93091568025198314593337380) (lf 864777999537930270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 9371756731943835041836) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 1153006726154289164) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044682629126) (lf 1144000075715338268) (lf 135247849717808) (lf 10256777031044682629126)) (node (lf 864792845495992488) (lf 9664692302) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1549287205854937160) (lf 9371954891426951331886) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 114852675792889672658288700) (lf 1107975678689460260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 319523) (lf 918829986596020270) (lf 1108015258624950352) (lf 319523)) (node (lf 70922862534705) (lf 7896071240443822080028) (lf 70922862534705) (lf 70922862534705)) (node (lf 8523603999) (lf 963875879145553984) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 134148673929284) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 891803990382395400) (lf 4764852231)) (node (lf 1062952877763674252) (lf 8322138179) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 1008901985317683246) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 16844718088) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 98965710725172) (lf 738672807629848598) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 11275468924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 112161729380396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 1098963530759962638) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 954849988058832926) (lf 9445840952411284226104) (lf 118209782210711)) (node (lf 1466523) (lf 774711505353801756) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 918833288352202804) (lf 761931) (lf 761931)) (node (lf 2105473) (lf 1098969578946330662) (lf 2105473) (lf 2105473))) (node (node (lf 99517145063557) (lf 1008905279020490804) (lf 9445831973799331790956) (lf 99517145063557)) (node (lf 1728707) (lf 1144000075715428380) (lf 1728707) (lf 1728707)) (node (lf 141302345490649) (lf 1144019866925105216) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 1130534361642156102) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3195235) (lf 130849266237448) (lf 1138699)) (node (lf 131403384971407) (lf 1144031961552699459) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137707148) (lf 1008916278968844360) (lf 129757137707148) (lf 129757137707148)) (node (lf 15638241449) (lf 138004682096648) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 1179715) (lf 1098968476817063972) (lf 10134659219)) (node (lf 105015777091751) (lf 11678122030) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 11543740460) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 1071941933398343700) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302683) (lf 107215269986368) (lf 1044953867785797700) (lf 1302683)) (node (lf 8389107741) (lf 94568469331996) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 7379562420672666271798) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 138004682096688) (lf 3293443) (lf 3293443))) (node (node (lf 100617059377319) (lf 900825483422752832) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 864783498035593246) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 117661435084876) (lf 1892581) (lf 1892581)) (node (lf 3178809) (lf 134148673929296) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 140747891277904) (lf 155653)) (node (lf 6715398561535624495238) (lf 963875879145463872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 774706002561171486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 139651667968076) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3178857) (lf 972886377069330440) (lf 9597722763)) (node (lf 1071961176664260774) (lf 123156242071648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806791) (lf 954875282463555660) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742795) (lf 138005219033096) (lf 7315742795) (lf 7315742795))) (node (node (lf 1220629) (lf 139647641436227) (lf 1071946878650286116) (lf 1220629)) (node (lf 135801968418967) (lf 12080775220) (lf 135801968418967) (lf 135801968418967)) (node (lf 52232641372183) (lf 7084369475098456277038) (lf 52232641372183) (lf 52232641372183)) (node (lf 65428660084791) (lf 85222217875478) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 4093878293) (lf 13087604814) (lf 1153049056546455620) (lf 4093878293)) (node (lf 12685058205) (lf 7379481341585722294300) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 9371810780636921724982) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 138001057873976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3342661) (lf 1071986464089030764) (lf 1335435)) (node (lf 3020251147) (lf 918844288233209928) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745221) (lf 105563719991326) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 14228095060) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 3277173) (lf 1098997064119549960) (lf 112710479093899)) (node (lf 12282388627) (lf 900805697045331996) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 139649252049020) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 137998105182220) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295670933) (lf 954870333855924252) (lf 9003074048749571244070) (lf 14295670933)) (node (lf 171528109367348) (lf 1144019868133081152) (lf 171528109367348) (lf 171528109367348)) (node (lf 8191327264458147414166) (lf 9371846805035894243374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 1130512369127571492) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459926) (lf 94563235029036) (lf 9076897071433748742214) (lf 999903581552459926)) (node (lf 12953575583) (lf 7527091322972686172188) (lf 12953575583) (lf 12953575583)) (node (lf 1008927826794610844) (lf 900825483825446976) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195157) (lf 16844980292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 81368424022024) (lf 10000375941)) (node (lf 33538393350157) (lf 13690830915) (lf 33538393350157) (lf 33538393350157)) (node (lf 7181295691) (lf 139648580960286) (lf 7181295691) (lf 7181295691)) (node (lf 7986864231) (lf 85221680726024) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3441023) (lf 1152999578523009038) (lf 1171471)) (node (lf 99517816152213) (lf 1008893187614048286) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610195) (lf 7527136367765052981292) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040960233) (lf 85221681004558) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429642899) (lf 810734798842003486) (lf 1108015258624950320) (lf 14429642899)) (node (lf 94905178124558540946620442) (lf 14362476630) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384981) (lf 819754096549871668) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747998) (lf 891803996086911014) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1400995) (lf 1008901980485607470) (lf 1153055653616320592) (lf 1400995)) (node (lf 1153027620231151800) (lf 109961632350236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967038111) (lf 8265096213702441074752) (lf 14967038111) (lf 14967038111)) (node (lf 3293473) (lf 140746078847003) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 134148203610120) (lf 11208351879)) (node (lf 34637904994343) (lf 14228414548) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 12080971828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 108862053597192) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908614) (lf 109960827043907) (lf 1098960780235669526) (lf 783713206245908614)) (node (lf 34638441930775) (lf 94567664304172) (lf 34638441930775) (lf 34638441930775)) (node (lf 134705007239381) (lf 1008900880974069804) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 85222083657748) (lf 2007157) (lf 2007157))) (node (node (lf 14564139157) (lf 1008913529518686238) (lf 1071965570347876420) (lf 14564139157)) (node (lf 9224227824150015983770) (lf 92369446354972) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 116560312827956) (lf 1827037) (lf 1827037)) (node (lf 1729453183866994752) (lf 10402431024) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 8412526040113757855906) (lf 1144013269854871604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 9371900838335818137628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668572) (lf 117661166649416) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522863) (lf 1153030366660919366) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 1071975468972752984) (lf 155659)) (node (lf 8486322024707295297670) (lf 12885426211) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 7084360459103108497438) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 1144030862041055310) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 1098987168514752520) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 1597564) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197556295) (lf 123156577386574) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 698140415009931276) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836931262867980292) (lf 92369916755996) (lf 9445705833427346587684) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 918834389206007862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 9371765740242601426990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 65427854778423) (lf 891797948437413910) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 121506572181645) (lf 1597608) (lf 1153055653616320580) (lf 121506572181645)) (node (lf 4362592311) (lf 7895990175650529263644) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 7896125297933001785398) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 138001057972280) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1108015258624950299) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 13422362691) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 112160789856286) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 9371954913417183887446) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293082253) (lf 3187075) (lf 1099008059235991560) (lf 95118293082253)) (node (lf 31339638579237) (lf 10470162460) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513262256791076940) (lf 7895990184446622285868) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 69826438291535) (lf 1062934733606715404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237015) (lf 10469269532) (lf 108856349327408) (lf 1237015)) (node (lf 106115288719529) (lf 112159850348620) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 11677581358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 137999715794980) (lf 1040507) (lf 1040507))) (node (node (lf 6509813789) (lf 11544059948) (lf 1098997064119550032) (lf 6509813789)) (node (lf 17114325175) (lf 100066027552796) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 9371846814931498893376) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 138004279394372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3391829) (lf 82467935666184) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1144026466477916236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1053954476615417994) (lf 918828893258481708) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 137998775795720) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961593105863866925062) (lf 3342721) (lf 1153002877057630228) (lf 9961593105863866925062)) (node (lf 134702591025301) (lf 94569275457580) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 105564659515436) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753462198504) (lf 85221681266702) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12282159239) (lf 864777994370547742) (lf 891813885987291192) (lf 12282159239)) (node (lf 1548443) (lf 139647641436284) (lf 1548443) (lf 1548443)) (node (lf 123709622493385) (lf 105565196386356) (lf 123709622493385) (lf 123709622493385)) (node (lf 115457101795695841518534718) (lf 972868789379727398) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 95665833664558) (lf 9076897081329353392216) (lf 55528894341157)) (node (lf 140750441906360) (lf 112160655638556) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510338129) (lf 117660629778496) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 138001997496390) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 101160438923272) (lf 13356032135)) (node (lf 61026184060943) (lf 116561319788628) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 954868685393788992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621353597059760200) (lf 118757658394632) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731948684) (lf 112163273441356) (lf 747687703466000420) (lf 9731948684)) (node (lf 30239992635415) (lf 1144008873016803372) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 9371900847131911159852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 137998641954836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14497022102) (lf 13087522846) (lf 118753162035268) (lf 14497022102)) (node (lf 4362575901) (lf 1144006674798854172) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 963869284625989684) (lf 1810587) (lf 1810587)) (node (lf 141304358772929) (lf 10402529328) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1368103) (lf 954863182198366262) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 123155772080156) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1144024264971616328) (lf 876645) (lf 876645)) (node (lf 3309873) (lf 127553751547984) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1130533264412213352) (lf 1204357)) (node (lf 128105521160357) (lf 105564056027200) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 7527091324072197799966) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 15033172046) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3309933) (lf 127550328799240) (lf 42334217805837)) (node (lf 167130062790702) (lf 139646433460291) (lf 167130062790702) (lf 167130062790702)) (node (lf 61028197523471) (lf 116559507849300) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 85221546786828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295408787) (lf 878307490923020316) (lf 91264834207782) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 100065222819894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653084887) (lf 7822284274044454305838) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805995245751) (lf 1062934734277804054) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282651873420) (lf 864785697394393132) (lf 1071965570347958342) (lf 990895282651873420)) (node (lf 4228309039) (lf 7084360458003596869660) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 117659958689846) (lf 6241755165) (lf 6241755165)) (node (lf 3457291) (lf 1062950677531951160) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483101701) (lf 3440973) (lf 1099009161364930670) (lf 2483101701)) (node (lf 26941055131685) (lf 112161125417036) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557845983430) (lf 86869740732446) (lf 127557845983430) (lf 127557845983430)) (node (lf 16443613413) (lf 15033401440) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 3416479) (lf 738667310071709708) (lf 112710479093893)) (node (lf 64325255864357) (lf 783713206245113886) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 8264952087519248678956) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 1098963530625744908) (lf 17114718443) (lf 17114718443))) (node (node (lf 47832447049751) (lf 85770229014556) (lf 108857020432432) (lf 47832447049751)) (node (lf 12953526453) (lf 1144026465202847820) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 117659421818926) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926889558125) (lf 1071946881670430756) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 158336117375006) (lf 864786796906020910) (lf 1108013059601662032) (lf 158336117375006)) (node (lf 1581121) (lf 7527136358968959959068) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 112163071557696) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 138004682096708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 891802890870751240) (lf 4764803079)) (node (lf 846771849111306380) (lf 123151745400899) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 900815594260594734) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 3221446664) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 107212988088350) (lf 9445705824631253565460) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 112161461502028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 109962706092076) (lf 64327135043605) (lf 64327135043605)) (node (lf 17181802728) (lf 1062934733740933134) (lf 17181802728) (lf 17181802728))) (node (node (lf 118208171532435) (lf 918841536971112478) (lf 9076861034940148318264) (lf 118208171532435)) (node (lf 1564827) (lf 711654508266242076) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638600) (lf 8265042163909842763828) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9445881521099733975230) (lf 1062940781927301158) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 918833285130903604) (lf 9003083094431732973676) (lf 99517413531813)) (node (lf 680003) (lf 963856087936253980) (lf 680003) (lf 680003)) (node (lf 8657838169) (lf 9371954901322555981888) (lf 8657838169) (lf 8657838169)) (node (lf 3260711) (lf 1062958374113345606) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989884648439812) (lf 3490145) (lf 118753161936904) (lf 1188989884648439812)) (node (lf 91277957943850287122169894) (lf 14362894422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 129756131049612) (lf 918844286421270600) (lf 129756131049612) (lf 129756131049612)) (node (lf 15638257865) (lf 129752774836232) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 117657408553027) (lf 828752496758816804) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 918829991159496750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 123156845821996) (lf 1761367) (lf 1761367)) (node (lf 134706416615636) (lf 1044920335634071572) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 253979) (lf 1144003926154002462) (lf 134148203872324) (lf 253979)) (node (lf 8389107765) (lf 774704903049543708) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 12080611380) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 138004279394352) (lf 3187075) (lf 3187075))) (node (node (lf 10847144907794593103878) (lf 13087719478) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 774711505488019486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843843) (lf 116561923440716) (lf 843843) (lf 843843)) (node (lf 3522869) (lf 130852286480464) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1130537662458789992) (lf 1204359)) (node (lf 127555698237606) (lf 1144019866924638272) (lf 127555698237606) (lf 127555698237606)) (node (lf 57729259986953) (lf 819742001921966110) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 139646433460302) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 3285391) (lf 135247849717768) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 774704907478728732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 123156577615968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 137998105083916) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147990677) (lf 918841536836894748) (lf 1098969576328691750) (lf 12147990677)) (node (lf 1405158271937331252) (lf 954868683783176256) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116164807) (lf 864786794288775214) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 90170355744804) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572064459407374) (lf 900827139401121836) (lf 8560262136579375169606) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 7896017197248293535772) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 9371954895824997842998) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 108856349327387) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 1108019656671526939) (lf 4630618117)) (node (lf 59926403964941) (lf 954875284275494988) (lf 59926403964941) (lf 59926403964941)) (node (lf 127557845983430) (lf 963857189998084126) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449944167) (lf 127553751703656) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 9003074034455920082956) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 900806796556959774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 7084369473998944649260) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 698139315632504846) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044238822162438) (lf 1144021518205829148) (lf 140746078945328) (lf 10256777044238822162438)) (node (lf 499739) (lf 139647641436238) (lf 499739) (lf 499739)) (node (lf 1549291054346977352) (lf 11677958190) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 114852675792889672121417788) (lf 1153011674963247140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 352291) (lf 107214061289518) (lf 1153051255569743952) (lf 352291)) (node (lf 8657575993) (lf 105563585773596) (lf 8657575993) (lf 8657575993)) (node (lf 15101321431) (lf 12885540928) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 138005084799044) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 91264834125832) (lf 2617434119)) (node (lf 1062952877763625100) (lf 13087244366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 1144009974139043886) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 101165472088072) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 107214598701110) (lf 7305658333195195957270) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 783720902826508332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 918828890305691692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662547) (lf 1107970730014720014) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 954870333990141982) (lf 108857020432452) (lf 7896026205551422750854)) (node (lf 2056371) (lf 783718704608559132) (lf 2056371) (lf 2056371)) (node (lf 761883) (lf 9371864822732938641460) (lf 761883) (lf 761883)) (node (lf 70927023841377) (lf 1130537658029604902) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125906229469349) (lf 12080930868) (lf 9445840980998586548332) (lf 125906229469349)) (node (lf 46734412161093) (lf 7896161312436369653788) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474265) (lf 112163608428616) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 1098987171132375110) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006739467) (lf 3228003) (lf 134148203773960) (lf 1006739467)) (node (lf 105015105872015) (lf 1144031966183538774) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 13423149128) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638012073) (lf 134150821412872) (lf 15638012073) (lf 15638012073))) (node (node (lf 12013707411) (lf 1597584) (lf 891802891542118436) (lf 12013707411)) (node (lf 101717107859607) (lf 95667176308782) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 139649520484396) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 1153006726691160084) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 109962437656611) (lf 1062968266563715140) (lf 1269907)) (node (lf 12953559221) (lf 774704906136551452) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 7527136373262611120182) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 134150821412912) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 918839888039215168) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 918826693564137502) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 9371909871923351961676) (lf 1925349) (lf 1925349)) (node (lf 3211577) (lf 138005084799056) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 140754333728848) (lf 90119)) (node (lf 8486322024707362447522) (lf 1008911880586788928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 94568603549726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 1144026463994871884) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3211625) (lf 1044943972181000200) (lf 11476770955)) (node (lf 1071952929991475342) (lf 123153624596547) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523106831) (lf 1008918477992099916) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133265261412394) (lf 140747891277832) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46731190509587) (lf 139651064135806) (lf 1098968476817162276) (lf 46731190509587)) (node (lf 105015642742935) (lf 98965711192116) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 819750794927980590) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162455) (lf 1130504671606538262) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 33537050976269) (lf 116561320149076) (lf 1099008059235991620) (lf 33537050976269)) (node (lf 12684992669) (lf 7527055294175667142684) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 109963377180726) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 891813891691561016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1130534364192292972) (lf 1597579)) (node (lf 7181017131) (lf 109964249645128) (lf 7181017131) (lf 7181017131)) (node (lf 48933166948361) (lf 109961766567966) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 139652204838996) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720901) (lf 3211639) (lf 1062977062656868360) (lf 86321394720901)) (node (lf 16308953267) (lf 918820095554846748) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 7084333445201925619756) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 972862741059141644) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 9076861025044543668262) (lf 99516339626117)) (node (lf 106115288719541) (lf 918844284810657864) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 112161863598126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050110474928310) (lf 90165322481691) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 999903581552459918) (lf 107213927071788) (lf 9445840960107865620550) (lf 999903581552459918)) (node (lf 17114341567) (lf 819740899323330588) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 7822320312737077985344) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 118757658394692) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 891794094777597960) (lf 11074117765)) (node (lf 59926672416781) (lf 13691805772) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214667) (lf 1144001175227432990) (lf 5302214667) (lf 5302214667)) (node (lf 7449927751) (lf 137998238859272) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794827) (lf 3473791) (lf 9076861011850404134926) (lf 43432789794827)) (node (lf 134702322573477) (lf 10604380190) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 864785691690139692) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248936173) (lf 828747553117241358) (lf 17248936173) (lf 17248936173))) (node (node (lf 10671546503) (lf 878300893987373086) (lf 1108019656671526960) (lf 10671546503)) (node (lf 1564861) (lf 15033565280) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 7527136372163099492404) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457138711704186634747966) (lf 1130512369261789222) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1466531) (lf 11678277678) (lf 1153056753127964752) (lf 1466531)) (node (lf 1153027620231151800) (lf 7822338307344378200092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587295) (lf 116561118134336) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 140747891277892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 140746078683144) (lf 13355835527)) (node (lf 26941189316623) (lf 14227767363) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 12215189558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 138001997414408) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 109964250185800) (lf 891795194960723990) (lf 783713206178758790)) (node (lf 31339772698647) (lf 954857688666898476) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 11543363628) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415253) (lf 828747553519894548) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12349259924) (lf 10603487262) (lf 1098987168514752580) (lf 12349259924)) (node (lf 1548349) (lf 1008898685977493532) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 954862085371232308) (lf 1810643) (lf 1810643)) (node (lf 1729453183866765376) (lf 16844881968) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 8412490009117514285188) (lf 900819985864613942) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 117658213859356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668568) (lf 123158724870216) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178801) (lf 1153059506604736582) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 1130537661385048152) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 12886237248) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 8264952079822667284510) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 14362001486) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3539307) (lf 1107994367903711240) (lf 1155085)) (node (lf 1369129474381430828) (lf 17046986878) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 43435743043599) (lf 1376334) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 738675560435449868) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 774704902311346204) (lf 9003074047650059616292) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 100065222443062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 7379562416274619760686) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13798732086116386390102) (lf 85222218137622) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 846763051944411276) (lf 783720897659125804) (lf 972886377069412422) (lf 846763051944411276)) (node (lf 4362592303) (lf 95667980976156) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 112162400469046) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 972878684984377400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1108015261108060268) (lf 1089541)) (node (lf 15772016811) (lf 13423370312) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 9371864810638310735902) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 14362312790) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479126669) (lf 3219847) (lf 1108015258624950280) (lf 112710479126669)) (node (lf 31339638579221) (lf 85771571658780) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513262256791076936) (lf 95669054717996) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69826438094895) (lf 1130533258238197772) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650327059) (lf 10940022812) (lf 5369266224) (lf 30238650327059)) (node (lf 12953526455) (lf 954875280852942924) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 95665833754670) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 972867689868099620) (lf 2089211) (lf 2089211))) (node (node (lf 6510092319) (lf 13087637548) (lf 1108004263508508752) (lf 6510092319)) (node (lf 12819226783) (lf 819740902410338332) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 918839882334961728) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 129752774836292) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 891795194289242120) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 1144026463994478659) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 954857690277511212) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 90170355646472) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105864873598982) (lf 107212853870620) (lf 891794094777991188) (lf 9961593105864873598982)) (node (lf 103915996881045) (lf 95668787085358) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 864785694777147436) (lf 64327403610133) (lf 64327403610133)) (node (lf 15973843176) (lf 137998239399950) (lf 15973843176) (lf 15973843176))) (node (node (lf 14429642887) (lf 878307491057238046) (lf 101160439021624) (lf 14429642887)) (node (lf 2056381) (lf 756691609286066204) (lf 2056381) (lf 2056381)) (node (lf 15101272277) (lf 864790092823658548) (lf 15101272277) (lf 15101272277)) (node (lf 141304358953199) (lf 1130522264866586662) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773348923200854310916) (lf 1144009973803499566) (lf 9445831962804215513176) (lf 10773348923200854310916)) (node (lf 565315) (lf 918820094212669468) (lf 565315) (lf 565315)) (node (lf 6510321745) (lf 9371909865326282195008) (lf 6510321745) (lf 6510321745)) (node (lf 3326245) (lf 1130522267014070342) (lf 3326245) (lf 3326245)))) (node (node (node (lf 145136138895364) (lf 3318163) (lf 1062950674377408520) (lf 145136138895364)) (node (lf 25841409253391) (lf 1144030862041055299) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 1008911880922333248) (lf 130306960629901) (lf 130306960629901)) (node (lf 1621353597059760200) (lf 138003205521416) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731948684) (lf 13087408206) (lf 90165322580004) (lf 9731948684)) (node (lf 34638307581975) (lf 819750799357165614) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109332) (lf 8265105209906579554348) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 64328208916533) (lf 891797948303196180) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14497022100) (lf 89620801880094) (lf 127550328799300) (lf 14497022100)) (node (lf 8389140541) (lf 6420241642551826022428) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 9371909858729212428340) (lf 1827027) (lf 1827027)) (node (lf 17248821441) (lf 16844980272) (lf 17248821441) (lf 17248821441))) (node (node (lf 30239724199943) (lf 1008906378532118582) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 10469998620) (lf 47834058006599) (lf 47834058006599)) (node (lf 942181) (lf 1008918473160114252) (lf 942181) (lf 942181)) (node (lf 3162419) (lf 138004279394384) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1071984265065775208) (lf 1335429)) (node (lf 101166412513444) (lf 105561438314560) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535120453641) (lf 819741998834958366) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 1144037459110920270) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797112474035109892) (lf 3342701) (lf 129749620490248) (lf 9887797112474035109892)) (node (lf 167130062790700) (lf 139651063988348) (lf 167130062790700) (lf 167130062790700)) (node (lf 100949364644900102929465414) (lf 1008923975550238806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590604) (lf 137998104920076) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 99516339626131) (lf 900805692213452828) (lf 1153012772662280230) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 900825488254632000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 7896071250339426730030) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323415) (lf 1071941933532561430) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8117414155484147122316) (lf 864785690951942188) (lf 1098987168514834502) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 7379508363183486566428) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 963870384137617462) (lf 8389369885) (lf 8389369885)) (node (lf 3490059) (lf 1071957876786708536) (lf 3490059) (lf 3490059)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 1130537662861443182) (lf 4630585349)) (node (lf 26941055131661) (lf 112155421147203) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497161414) (lf 1144001175227056158) (lf 14497161414) (lf 14497161414)) (node (lf 15906676901) (lf 139653010145376) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 3441021) (lf 1098955282677530636) (lf 112711552966797)) (node (lf 64325255864341) (lf 810734804009386014) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 98967589650476) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 1130537656284774412) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832446984199) (lf 107212853706780) (lf 1153030364848504880) (lf 47832446984199)) (node (lf 12416622761) (lf 116557896908878) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332425) (lf 9371909855430677545006) (lf 53332287332425) (lf 53332287332425)) (node (lf 114852675792889672658419804) (lf 1130534359360454692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 158336117375004) (lf 900827139535339566) (lf 1153049056546455632) (lf 158336117375004)) (node (lf 4362575921) (lf 864776895597117468) (lf 4362575921) (lf 4362575921)) (node (lf 8523604047) (lf 918839885421969472) (lf 8523604047) (lf 8523604047)) (node (lf 3522845) (lf 134148203773979) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 90165322481672) (lf 1543626759)) (node (lf 1062952877763674276) (lf 639043) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 918829992770109486) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257863) (lf 10402267144) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 94567664214060) (lf 9003074038853966594068) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 11275468878) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 918828887218683948) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 1071941932995690510) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 86866653634590) (lf 9076897063737167347768) (lf 100615985488007)) (node (lf 2056383) (lf 86871887822876) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 109963242962996) (lf 778333) (lf 778333)) (node (lf 9445881521099197104318) (lf 1130533259983028262) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95119098552453) (lf 98961281540148) (lf 9076870070726705397868) (lf 95119098552453)) (node (lf 1630403) (lf 10469621788) (lf 1630403) (lf 1630403)) (node (lf 8657838161) (lf 12885917760) (lf 8657838161) (lf 8657838161)) (node (lf 3309863) (lf 1130533262130511942) (lf 3309863) (lf 3309863)))) (node (node (node (lf 145140366778374) (lf 3514795) (lf 127550328700936) (lf 145140366778374)) (node (lf 91277957943850287122169870) (lf 117656066375747) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 109962437705800) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638257833) (lf 138004547862536) (lf 15638257833) (lf 15638257833))) (node (node (lf 1543675923) (lf 123156242235488) (lf 891802890871013412) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 95667175931950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587207) (lf 1008900882853265452) (lf 48934106587207) (lf 48934106587207)) (node (lf 134706416615604) (lf 1062934734143586324) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 221195) (lf 1144001175226966046) (lf 135247849717828) (lf 221195)) (node (lf 4094009373) (lf 7822194192156302082076) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 139650057355316) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 129752774836272) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912192639614982) (lf 100063880175670) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 783718704742776862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843811) (lf 954875279510765644) (lf 843811) (lf 843811)) (node (lf 3424567) (lf 138004682096720) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1108013062084804712) (lf 1335431)) (node (lf 127555698237604) (lf 1144021520621748288) (lf 127555698237604) (lf 127555698237604)) (node (lf 48933703852101) (lf 7822284265248361283614) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 117661971955796) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3342703) (lf 140746078945288) (lf 95117487743115)) (node (lf 12282405043) (lf 810733704497758236) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929432590) (lf 1144037461929738336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 891797947766325260) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295474325) (lf 85767142006812) (lf 891803991053746214) (lf 14295474325)) (node (lf 1405158271937331252) (lf 1008911879311720512) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116164759) (lf 7527172397661583638574) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280365782) (lf 828752501791981604) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 105014031999119) (lf 918828892922937388) (lf 9002983994349209714758) (lf 105014031999119)) (node (lf 8523341855) (lf 98966515908636) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 12214829110) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 108862053597252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 1130538762775740532) (lf 2483200005)) (node (lf 33538393350181) (lf 963882476215304259) (lf 33538393350181) (lf 33538393350181)) (node (lf 15571026121) (lf 123155906297886) (lf 15571026121) (lf 15571026121)) (node (lf 7986815079) (lf 130852286586990) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 9076861010750892507148) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 918821195066474526) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 7896026213243641315372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203773485231) (lf 698140415144149006) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777044239291965446) (lf 92369916772382) (lf 1153040260453302320) (lf 10256777044239291965446)) (node (lf 1007677) (lf 14228258900) (lf 1007677) (lf 1007677)) (node (lf 1549291054346960968) (lf 139649654702126) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 114852565098911132447113276) (lf 91269867372582) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 954858784151855150) (lf 1099009158747635792) (lf 417827)) (node (lf 8657575985) (lf 864776898684125212) (lf 8657575985) (lf 8657575985)) (node (lf 17114603743) (lf 105561438404672) (lf 17114603743) (lf 17114603743)) (node (lf 3490079) (lf 135247849619483) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 4563795976) (lf 4764917767)) (node (lf 1433647) (lf 139646433083459) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 900818892795478068) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 138001057775624) (lf 16040911015) (lf 16040911015))) (node (node (lf 711647915559436422) (lf 105564056191040) (lf 82468741185558) (lf 711647915559436422)) (node (lf 1499191) (lf 810742500590780460) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 9371864818334892130348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 738675560972320788) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376981) (lf 963857187447791646) (lf 972886377069330500) (lf 12416376981)) (node (lf 1400987) (lf 864783497901375516) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 1008905279020580916) (lf 778315) (lf 778315)) (node (lf 70927023841345) (lf 1107976778201088038) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517413499013) (lf 12080144436) (lf 9076897093423981297774) (lf 99517413499013)) (node (lf 55531042086981) (lf 8265096193911231774748) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942040) (lf 9371864833728054919240) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506477) (lf 1130537660177088582) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2885787659) (lf 3309923) (lf 135247849619464) (lf 2885787659)) (node (lf 131404458746023) (lf 15033720928) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806795) (lf 109962438082632) (lf 61028331806795) (lf 61028331806795)) (node (lf 1049465172316979368) (lf 138005084798984) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 9664692291) (lf 972867685371740196) (lf 12013723795)) (node (lf 135802102669479) (lf 864790094165835828) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1144008871808827436) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705476960436) (lf 1153002877058244628) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1269899) (lf 109964250382408) (lf 1098997064119550020) (lf 1269899)) (node (lf 12953559213) (lf 9371720694350722990108) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 864791189248278582) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 135250333057072) (lf 3449251) (lf 3449251))) (node (node (lf 100616656707719) (lf 918839882200670272) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575462789314) (lf 92369580572702) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 123158993305676) (lf 1990885) (lf 1990885)) (node (lf 3227961) (lf 135247849717787) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p34702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc3c7833910de36a43eb83bf03ea442c13493458d9244129a1c8ad0f0e01da998c82d266607d23b3d0fd268243b432781bb21fe01541e890f500ee1e443c7880f10de20bc46687d726760fe40fb81f5221213d416f825f21de09a488293310e9e1d0488583bb0baa1d9a9a0d0ff21fa070c32c934104264a1410590db05fe13f42948c98a68319640e190ff21fa015487a80770f221e3c407886f105e1fb499d9109267a436c185820d04be43bc99fc3b905294cf6096816ca6770f4432584fb07f14ce61d993378b8e069299ac4d521914cce43787d6a663196c394860d0d854cbe9508884a65b09a40fa532b8c1a1bd2295c3cf0c52132c1f445298a5215bc295526d80da49b2994c545096e149a993c4cd07d14c9602790c0a64704f40028074a6430bc4982531f881219bc30f90f8a6030f441fc813b260220aa98ec64b0a0e0fe298dd2f500aa4c664458075062b21bc3c7431386260d4418a531780ae066c09d53158c6219fa989c6f505461be2982c1bb26094c461d391f2a61f1f4c986c8a90f414c2e28c8404a61306ec0fa9307a58a01d2982c64300ba07da981c3d707fd4c0644e87aa85bb019c20142d985ba0d2416c52ff8b3216f42f0524b80da492a97ec14b0b8a149a6a7c11f0b4213b2453c51707fd1c3e2fc870f10f622bc4534cb1a5fa353c1bc8cb0a5fb0dbc1b4836b19714bee0e0804703c54be63768be08dff16642a685e08df31bfc2ff86f8a5ef22e43eec8a10fb94bd6320866ea5e7021405c52f18db61bda977c3ab075e0832976c3a906194bae30a802ca3fb09dc39691fc839f06e401d8249039d4ba604280bca5cf1b6c37d47238e46181c39352a7868a4a9c45852e583864996331820c8bd30e8c93245e78bd215942f352e3919620361a2881910194b8617a92df918a1fde45587f6a5bb0c04292419582f2065296dc5c10bc14b6604280baa5af021406f52d5838a08ac01652d387ee4ace9598076a5a3015495b52cf85d207da966c3a307854b2e32783f787a20fda452c3d100c20fe23e5c7cb113a2292964c1c30cbe185a963c1bb05e201bc0fb92c581ca1e1a961c0730f8f1f1c960c8af0f114afe44487eb91521faa95ec66d257707d495cc0e511091f9e45687e6a56f0f441fb92b580e64ace41388ad0f0d4ac621784151ccd4abe26b92ad916e213e455884ea557185c39886df0b014aa654d8ad103562aca953c8c110094a961c783c0a5470f3c1f352a1915a209a94fc56d0afe11ca94ec1b9039d1ce639587388e6f1cac39b529b879e187c21083e6a533187c212866ea52f110c2c38464a52b052c2e281a88187171c1d98756817f02fc00980c2a4030eac90052938e5e170c38d8754a5230de434a873ca51b21d443b8814834b05ec0d2446d8b7e4a32233c4670ab611b2947c5850a6e1762946c72f0eda1ef61d38756879b1dfc3de43cb879a0d1c1e54779801e1de43bb528980d64a22945c8bf10e14a261eb85210cc2101a943c3b10eb14a160e182fd0426082a941c63d0ce14a0631081cea4ff145c202527d8db60c0439247598e5e1d62400c89d10011e9645787a4913322b444c4ed99db23b5c2c0482390de208a93dc8af0f8d49e636d87248f9f195c93b40fd81fa0d923bec77d0f9d02360bf808c90bf227442f440187ae100293bc3d7080549d632e8665050949b61eb926ca4e70d2c1445271804605728ffd1ff1081002e31f800aa4df1cbc106865f0cc61d62936c665080549ae331820aa4d3070c10651eb8b3a47aa41dc387032504a641d88c110e1046609481190059499e08a8123005949961148288832716840c952638b3e13aa930c3d7080d497e19c9224a4bb0f5c3328406a48705e4921525b83861994106525987020f223cec8a90f39495e2d0811f09e5495619c8ca2a48305e49205253918220ea928c8210f4f22743d348939152224a927c6db0de91fd62cd84728f0b1e143fa524d915e2072925c665041549264388855918221523c0c78110811f6e45a87daa48f22cc439524590aa2304458485d90ee21723bfc77f10b11fe642e88770ff1490e2d192418702065291fc82310de1f3291ec37f243d02de2d180b6a477052c0b652398e5e1d4a005c00b0002187c1f392378cde48d640e88af110d48ce0bd817f01bd48c63f988ab116d48be1148284a45b17ec390522b8f0622ea914c65b0e41489e45f88b0a44b0dfc1e1522386720f0a8f9c33523e548860e281c706c9487e114825aa40b1cac9025209871a48223d7c8b50f5d487690783c0a43707541c18254834f03740d3521987b20f6c2c05217896a143290ac06b0805484e14f921184520e0c1b2520f9166204a906c385241704748f1520985360bd2903c33102d948162cb873aa40704940b7520182f605240d240e5915a1f42071c0e30036039243cc8cb0782205e3c288168fcb1e143f247758eea21e42fc51fda3fa1d2a8ffc8a1118d47f646387e391421f8a3f0c8c10fc147ee07d802ca3f305ec0d348b3916a22ca3dcc8c10f7147de46487bf90ee1efa45fc8c1117d47d619991f386fa0f0a8f8c38304ad47be2fc8885115a21e28f6c8bf1182204205bc179016e47ae1c38194a3d316ac2d78c328f071e0c3da51e795d20254598419382f2047c0c951e58c1a18140bd81a50296052439251e382f2064a224c44908e1) (ReplayFast.packedGroup 6 0xc8e03d8657038643bc99e910300f601e43c7886f0fda200c0e18657041b4b049a6825f041a0b7c191407b8be617ac87e805500f6196432990ed220a1a14039878f10de1f5c85a81f480f743f403d805522061a14039850521da3c9c8774505a1de442402a85f10d0a01cc3c8880f105e4c7486d928521ea070c3c7886f0fda440c282820d04be4d32282d10900aa17c434280730f22203c417931d21b61e3c4378803250a210487a407ba1fa01ec87f850521f13c9e2f985eb0f1e21bc3eb81f504d23c9a282c055006e18a40398505220d01ee02a91030be217ac34292d100e61e243c8878f0f0e22bc407886f115a1ddc41787d70fda1ea41fc84f500f643b49a086db264501ee0e1933d038601ec9a7820880f71a1403d9323a20e18a487c407b8c3217cc2f886db0e4a0b7c0fd830b21b601ec07b90c909ce493a881d1030c4a43e2282c6db0be217ac3c8878f101e21bc41787d707f24d0427a84fd0a0a43b2967c05110550c1e325830690f722bc43d85f88417070c1054f2d8f1201c2415c0370a561aae1f38070860f01541e884fd07f2209c41588ad113a1e1c3d593228607008c0604087a202021c35586570606442418390f50ea643b40dd80530c9a3cae03b878f10de1f5c79581f48ea7442479681c30426082c17d86c50d961d4a183c303221201e43c7886f0fae0c1c87686b18376014c190c64d259d0c1e46690ff00f21e3c43787ed060e0b7c9a7925a80f301dc0008078860f1e243c788af10de2074401832105560c1c1e790f8860f43e401b852b07d2441c26086f88607233487f830321da014c03b87890f1e22bc437881d0fae200c18390f5059b0b3487c4307860e014c0dd832103ee0aac2fa86b08607195c0e18303267b43d4109853b85fe082a181c8cd21fe14ec000805100f2436c3c48521061622bc40e83028a77233487f862f00ee1e243c888af101e2074430933d060613d429d84c121f200dc295924f220d4cf618c830b267a436a378c3cf006e0fa2355c08722021bc435590ec9e571b1485a91048d5743f4342864f037601541e8807325a21e243c8878f115e203c437887b105e1f5c1fc88a303ea3cac88487050d553cae32781bb03ea0f4479546f1a20219640e180871e5a1bc487a821304160bfc17d86c50d9644243a9c753220a442c3a18ca28de3440432c81c3010e43f402a868500e61e3c43787ed0de20b7c106934f84be43bc9a6c6cb052a0eec88546f1a1fa015434280730f1e21bc40186f0a697023c079534587720c8a960c6cb22160eec8774f2b8caa4d0436b86ab8bf21aac793c6c522091416392830b21b5021e8808505119a43fc04390ed00a63cac87a80770f1222bc40e8f2721f20f3c01b83e9099a0b34864910905e2057c86d50b584d243ba166c3cf05993c9e02981bb0f121e3c457886f103a1f5c0fb85f50c9a442487c82cd806e0fa429584cd1e4e441c16690c89e574b0446690ff00a601dc3c488af103a1e3c43787d710063cac86d90b505d244242908302a16b014c0dd81f713e642d419052c1919a43fc02980770f1222bc40e878f10de1f5c40181bb05be07dc19085f5216b193415591090d633c9c87c430785be0b9c181852121b5021e46690ff0cae070c04390f5250a084c86d820b00a20b7c17f807722121e443c384ff101e22b443087a9027e14f419781af18e1021e881808721de43e401b80790f1e21bc3f686b08607195c39286db21f24b9c8834087919a43fc0e183d705be3cac86d8303060e43e401b808700f20f9e960881c810f3cb479483cf006e0fa41f384cd00f2130423090c90f1e42d407d886f008a200c0168321010e0aac1b29335831604aa795c8cd1e554b9e01b852a9e570c6499e4f27806e0fa429584c1220e18c497348cd8cae1d9e1eb843308051416881910121fa14143b348a38376193c0fb47938cb24a123b2c79301051ac61dc8659038643bc106825f0529141602a868500e61e44407882f07a2141487686b122124c7486d87650cb24a1487a80550d0a01cc3c7886f1006210616f86f18de20c8a3b2c50521da196402a868500e61e44407882f07a21ac4884931d21b64a1487a81c3041a097c87780550d0a01cc393c78f10de1fb499f46b180aa1a14039878f10de200c3c8880f113e1fb428290ed105e1ac417f90f505be0c8c17f90f50de30ee4877407b8272003c0cc807b018e039c86046b18cb2070c105820d0426097c87790f50de2442c358864726891ac61e883f909ea1c8c3a0874f220a1a0c35846f187760a52282c0550d0a01cc3c7886f0fae1e44407882f07a206ec327850522124c740fb90db05d2058c87a4685806e43e2282c64f0376015499a90db00ee1e3c282886f05be1f5c0fb45058caa193c0dd83d11e563c9c3c487910f1e22bc407886f21de21ec451882f119a1f5c96583f9268207dc0fa84f50a0a1b5c36d82ed05de099c13082690e4e17e488391050e821a14364849d2216210439a88a10de21d94404836906894d0e0dd82e726854cd60b1864f0376015499a82df268707dc9a187d0a66b146c32a87250db6441c0f6821718fa15440b090f9266a324a9a3c26703e94d061e881bb0c9e07dc1fc82df09ea1c923b3d3410ecd4ace27e92b307f14d0687e934121da4d1c21b8c7ca693097c0735347a1de19f432781bb00aa)) (q (ReplayFast.packedGroup 6 0xf3c1f450578c3a19ba0fbc1bb03ed22360dd86432205200e0dd813b04e24cc2201c06903860c2c93240778c6a493a002d05700ee00142188079000a10c43c8880f111a100c2f586728f1f01e416f878f10de200c9a250c983864b02860c03300e9148627e83f8880f06ec99642cda4da0c4a03bd057000a01dc21490f880ef415c87f80770a4243d486490ff242a101c86d8079059a442433090c1220e4c92166c791101e223416650c18cc2430487681c30616492a203c03300a201d43c8880f111a101c1669108880f00cc028807507ae198486090ed00da101a42cc56310b222ac43350f5a1fe442c0b290f4859b0b3463e50c1800a190c3c7886f0fae441c86052c185fa492a959c6430611442e29090ff00ee415c0b090db259e442c88392158a9631f2885c0510c7619949a190eca20f019c93051018c3e43f631e866ca1830c2486045218a4243f244ec61d25e914ee331853a8a43415c002841d0c8214843c8880f111a100a290c005083a01e2201c671000901de0028667043e01dc0b190da80f748d497a4077a0ae01440028667043201dc204807b07ae01b433290f9006e01d43c8880f111a0b348848517080d0b36002863f263d01ee03b840920ae01440028667043e086487e83d10c820b3498e83f9221213d433182ff080501de82b80050cce087c10c807b05be01dc028800507a2190420e82cd263a0fe488484f50cc6100e93c91070c3a0594864803326350b36002841d060d01ee0288165219200cc07b807b21fa0f5c0368665080a13d4166407b800a10741988d8680ef49b487e4005a0ae440403d865707ae01dc2048521000a100c03b82f122124acc87f842721f120b603782470fab1e3c148886f0fd91f4632b87ab881249da342c06b1059001600290ee8a43485486d4005880606ec0298005221219340fb86850fa222b43c3840300a601ba002c0770812440403d86570806014c0dd83ff21b6442c03390c104ce07c43e887d5115a22743c387ab00090ffe1eb806b0a421012002c0770806014c880807b0cae0f5c204806f000a04f427a83fea567440403d865707ae4acc03b4403a20201ec32b83d700ee102420190eca5671024453510b80f601dc20487cf220144161eb840380da100a03dd05700ee01ec87e4891915e22423cfc8ad0f3d226e454889a9e53091c312846121692af63e888ad15731e1c037489f8fce0a42430c02301cd20a60dd92c0904f1acc3ec880f113d20763b488058b7e17923d4c7351bad1e86460880506890b3609e806f018f1eac44e878c80f7104487c4077a20201ec06387a100ce430482b806b21b601b4876804d004243bc03b90ff0eee01e417887890f1e4424457886f103a1f5c18485eb059901de87784330cae01dc3c7886f0fae0c2432688a722111e86035806d20ae013403390c121da43d486d82e721de1dde0dd826700f24b140f8474f874e1dac1e4453f899a010408740c7a202031c03d430983764d1a13fc6db0e3d031e87e80c721da193c82b830907a2013413f806302c6053c0a6815f218243fc864803300e21e44407882f10c24cec09d83f9221244144148723220e1d3c267910b0baa14fa13fd0fd018e43b482b8309009a436c13f905721fa193c1e892b321fd0c1e41388ad0f0e01e213fc68500ea0594864868521b6193c1e887890f221e3c457880f10de207441787d7263a0fe488484f50caa228c16f9279220e2af487c40c78612013400f806900ca43f486d90572182031c87f82130cb203c418382df040e097c3d08647220a09fc9854307a1b643040cd8f29060e442417f820715720ebc0d040c7842619643428165219203dc0388791018e203c27a8507105e442409d82ff220a1c8c35e82068a2b0adc26a810e8277191c24a83f6818f1e1c45687a90f22203c4178789115e1ddc1e883f902760fd42fb80c7001d0c2687e804d061201a403190ed20ae430432786852612099c8774309a1fa0c2487a867d21b6013482b851521da0194967d0db2182066c79490ef01e20ee45598ad1074a068255ec62909aa0fa2184d05721ea43f455e90db009a14548768659061243fc33f863121f24b3c8834309809a436c28a90ed0cb20f4434280710f121e44457880f103a20bc98e91090cfe18642ff90f907d2130418445158c9e4d0a184d0db1e520194860819b061214540d18c2686131c942aa871f061216fc0d28c26957b05b402690f521b6415c34280750f1e21bc3eb933d21da019486083d10f22203c417931d22123ca498080f10a2a066c0d18abca67b0b9c4515301a1b63ca403281ff218203c4391819b157a171c0d144f38386492a277c4ef0ace13ca03dc07b20ad20a627a84fb2212195493c47a180b60f4427e819b07f24c04414800d11521e840655333819a4c3441453238b420642985c12d1e5243040d0819b158d4b060fa82950fcf1f9c3e8528587420c341a483c2a4ff22b43d4510385ce07da190c1bb064142d634186989e5713d43914f2781ee04f2420c04523f520b632b83d708664c2a3a9c6090c1600b22f8c3d105e24c744518505a66620b2043c3d70caa10cc93f407ba20201ec043432382a205b2106c055267501ee2f985eb22061414191910300f6195c0e1875321ea43bc03c878f10de200c3f6820c864717ac88185f30646141687680531e55) (q (ReplayFast.packedGroup 6 0x1c9c8aa8ab901ca1e7c9fa91270f2643a49f9805695731c9c8aa93fd215e013c55c53fda15e00bc01a8033222243649fdc2150c664fe616481e88e4f42bc39393f7806e46229fac64910f94fa615a93e88e4f45148eb826d215e013c39393f0a7e7122c8dd53f180de42ba9f7c06b0f9d4fb622793eb8c5a4a8a9eec64900624f729f4c62b03a14f9e3169340a7cb0a7c18853e38cae0b729f0d1270c9207d29efd0af084646229eec27126114f6e96281f4a7b318cc33f53d7884e472a9e9d0af256e4f4c8d053d58cae10cc33f53d38f9e46ec219845d26f6472a9e8c66504114ade32380550062121495b53cf8556074a9e6d0af2797105c8dd52b5809e4ad409d53c9882a19b2881d10307ed48de91b92a2807700ec120929ca78f1b248ee53c5a74a44429e1c041056607429e0c61f23114efe4278862a77b18e40f453bb853e0ea418853b985224afe95f8670a76f02c423a53b5828a040a9d9c63303cd4e1693d9384a763222c33853af89d64eb62b785e0a757010c31693a105664ea6412877d03a14e9e1dc81b6a74b18b48c453a380c2193c20353a1899a0fa2909c6590c66082c10481e92426079a9cfc37f07864e761a9825aa7374b8c3a352b9823a0e142d191e288f7190c95c447588ea15a423d482f8c9e01841348485105d4dee020937aa7332d145a393978a622cfa9cac6a30d9d01ee30f807b259d4e4e140865f24d148261409208a7234cf4967452180be14829c7c32f07854cce3ee879880b7016c09d826d26654e3614f82d2a717198c1045389845e185a9c3d2350ce14e164438668819f09b457b405780ae033a9c1c45110114e061d283c8819f066c067537f88b64a6a9bec5d7095d4dee26683e4a6f30eb41b25377869606529bac65d24c14dce2cc84eaa5734ae402c53718ba612ba9b7c3b326db171c8fc536b8b3611c2967c03d259d4da631483e8a6cf07dc28283f8a6cb15c42f2536384ce49aa9b0c6550cfd4d7e1c091e2a6bb0e940d0535b8caa09fa9acc2a502054d5e58d81b115514d562d18190a6a717ac95153518aee11ca339c5710bc114f62e9853c8ce319cc2f58670a69f379409a8d86a69b121c59c53478b8e06a29a2c44b01193c967918f250b014d0622e92a2a67b48d498752b9a5724c3a98ed30f0c3e0104443924d07d14ace32083f680b30164959531b8c8607d2987c61f0cd94b3e22e929a905f20bc96552c78c3a19ca94bc09d00594a463b783caa50317048fc526f8b3a0642935c0cd261e07d2932c05b2662193c133882f905e1f640fa52098cbe0822460c665080922d632b8404915f01849a048ad80a24b1a455c053261122a620e931a9143190c932488f8c3619b2441c64324d5200e32388029103070c937487f809e4aca43ec053061117c603085f090ef0f4498e487580c24cf2437c1b9250121b6395929090d7129494b473f8e561cfa0e9c1b903a507460dc81d0831305cc0c443e3879e0f8a1f2c3cf07c90fae1e783ea90d30c6c904419d82ea06720fcc1bb03f107c60dd81f087f30f441fc41f5837607d20f9c1bb03e5069e1d781a68e8f1cb43a3474d8e5a1d323a4c72d0e911d1639687448e771cac39d43f587a20fd239ec72b0e791d2e396874a9033109496740839032020a3e0c8190f811ede40c87b6900f21dc403479590ee1e5241cc87710e9203e43b88388f23203c3c8477b90de1dea3e2c86f0f891e8e43787a28ee722843b94837914220da3f9c8ab0fe51fbe45a87ee8f2f22d43cb4765916a1d92419c8b5106520264608808909322a442447c391521f0a3cdc8af0f350a76456829c801f22b40074687911e1a1a328c8830ca117e644085f890cf21fc2fc486590fa17e22b1c86d0ac5218e4338562901721a42b1480990c6158a403c86b0ac51fbe4328562868b202c1a2479990120d123cbc80706890a763f7829c81071e6404147958f2e020a3b9c7950105003e3b9800e8ef71dec00753318c9e018424383f6a64705e4991532f8cba4c0a09dc05b02754cb62ce92daa5ff150497f48a380c2228a106c41b04190b761eb82dca5df070c97741cf8c4e073a965c06125954a560bd9294a64f0e8c91247bd8e5e1ef28f5c17923d5040e0be81028dc71cc43714231838a08c23a8c72f0ea11d5639787548eaf1cbc3ab420983860822103c1c3040d11361ec844c831f05e40c7419182f206420cbc179032d07ae0e081ea83d307040f441e5838207920f3c1c103cd08160e18204880b0f5c20242a9838e0aa225fc3db097d078e0e081e2834705ec0d141a982f606a20d0c17b034148161bd9204a21301a488443ff8cc20ffa3c9c0690f254a4e1d6929281871cbc061525b80da496a992c35906a60c3a98fc02d0c120822985c14100594856212921484bb17b4359425984b20d2c12e52bb8ac60d1495d886aa1df109487753018cc249da967c04121dd4b0632e9276a4270ea490952bd8fd60a523dac7b5068a4aee43b880a8fb3203c3ec42f985f20d92935c1bb250609a495d40978306025a932c1bb04d24af2925c6890c2d48560209299246a43ba885d2b90cdd44260e1830b24d5440e997866ca1ff187c97a50f983860bfc33182068a77070c29d48a78cc2229a87ac873109b22d442650ef879e187c993452187a21482876c66305fe49e286dc06d24b9001600290ee87d3) (ReplayFast.packedGroup 6 0x3409f912700a601249fd81e903ce09ac16282cf01f61e1c9fb8074833f13d416f936681f703ec02b800d027e449c32790af00a640cc81780e52542228c1fc82df09ea05740cf8365131a4b52264d3c1215e132486c80331151132685793df23b218743bb410d801a018c03391a1215e04348e9841d04d6015c09f912723761324857800d00ce468408691d3002207a430c8777a312134e01b88a8899342bc20e864f00a60b2416590d923b200cc30e8075062a222c9e4426b80ae003409f91270c9e43a4857805326864552086c057001a04fc89380672342193c03190e9215e014c3298633021a455433f840926850436008863303ce08cc006806321d207a415580570ca604fc89380672342193c8578053205a40c49fe9411059643648ec80f70cfe1b2420491bb228a477403a937d0f121e1c3c5848308fa1e9407287eb021e043445181f5052e134c264836d05da0bbc13092ba827f0194904400d827e003485790c7009e462401b80730f0e0394a00826b224e1ddc888804927f650823bbd0af231200dc00690c7009e01cc3c4924d027e50040b291cb0a56506c0af90e9063249ec082826b224e40b4818929d03a20dc48a282350eee0bb417787a10fe20af2446c6430cdd139e3219298827f455400690af218e013c8c4803700e61e1c93f80e504d6449c27390e910ea0b9c9a1888d234218ec8e9819b02da04fc21984f52605139e8aa800d215e431c0279189006e01cc3c587c30f124934a0080fb02c2472c29591d928364c5c273942d28564e9c8a2542ba8020604a15812aa85b174c8dd5317a836003485790c7009e462401b80730f1249eca0082ab262d50ae8579189006e0034863804f00e61e2492692a324f650040248045222242fc04a929ca84f0e041e1541b801a42bc863804f231200dc039878701ca09ac89385eb28354c5e0e882d12221003602b90af231210a48e9865308224684204930309ea109c8e5868521d209ac89390c7009e509c3c3879f24fe066c98b800d0196099c8a25429825e1de2a13d189215e00dc8639425809e01baa11c79100f150868e9887f2289507e01984272741507602381e6a8370c248a2541787764772a00d0d9282e474ca009144a8331464930540184d6449c8578033218e013c02c87d7062a50040395417a15e00cc863804f00de09ac89390c70f161fac8a2826700ae1b24a0c91dca82b18ac15c806f0f8e0742a08c04927f54fc610881e8a7af03c405f44e7a15e00dc26084e727ae0fa29f4c3bb06494cd60229334a20b015c32f9105215d4f7e024863905a207a2977c8570a1109ae85790c7228a4bbc135941500ae197c03686878f564ec4a0146518c4200ea257c3a123e509ae85781ed009e015c353902d2062474c33d86c90422084c8dd91dd222245540dc803507764fc43c487870f160c54926927b25421fac42493e9052e0a548ec8235047e09ac8c483cf084618b41f481d12546130415582ad08b2114437d880d0dae1a1c4338651090e0fd425785a9096a158a977d0c7228a015ca0891d30d9246ec8ee805725de455432f94170412097c9fe90af009e4f7c039878b0fd650661df8294a82f4bbc8aa90af009e01b48d0848726fb42bc20b93fd26fa01ca977d0af009e0eec977806d2342105c243807926fb1e2c424937ca5df42bc02b865f206640bc104825f052a1fb418a93f1005e00d49775411a15e015c32f804f282e504488880352816468493b8409281d50468579411008e42fc8c4842900f21e2492692cf2375504602b865f0412097c8579411234249dc2049412a82f42bc0369415a3421074a09d3b100f1504620e864100f21e2c18a87eb11160a4433682330c32079aa07c07327630c549d8540d8fd60a42a05c641083a00d4a04c62126311a363468230a20b102420e910523414e16310863d270a00eaa03c031009e01caa02c20f2191500e03c90aea3af00c431e931880af015c8e990af23ae500621791baa7ff113c95153f580e642ba8ebd1d700ae474c8578079062a222c94153f38cda4f8644593d3862a01e298cd3190cd9440e31e84852205210631693a080af015c8d093cd2312475c02b91a10c8e42bc01b92d1090a46ea13ec3e92546163425a8469106e202a02bc05723ae42bc819902f00ce46ec13e800100a2014c87491270d0a472c21680790f12493493d9189108244449098047009242fc9e990d8908346ec8578685239610b40e1806707ae4f9c9f090bf21b20214420427d80ae019c3e891d7228a42bc13e90d9006601bc3c380e5080e449c3c4927b249a015c8dd8067206640bc8c493d3217e4f84888804724254f8685780330cae18b40e893a127860ae48e5915523b210cc109931484fb46ec85793df27ee45148eb80572376019c1eb90af00e61e243c3878b249a03943f58849080e449c0e193e1217e0214022827d005a03ec87453e1a7c2012488893e723114f86819902f23124f9c977d11124270844909427d825a475c8a28407224e070c02b80670cae0f5c042804504fa49a4104802d054a084c18892ef01cd1c9e09e84f524c1101e324840684fb01148a291d700ae40cc817825f052208cc39393f304fa4f829f9c18b008a021403383d724422ae6088802c8e4f02148dd80670182113c25887cf0ba610cc8e54057a28a475c85790c704da)))) (q (q (ReplayFast.packedGroup 6 0x4f2c9e6c1ab17894f2e2ce878ea78f379c0d78da8a78b05d4395858906ea1e84458873b0dda4da40c98de2a78316e4064819ca2ab0dfc8aa53a7867205b29d2c11d05ad4e4e1bf90d8a5c74b8c9b48b2926fb02b407953699bce06b45e25367815a063a971c76f25c60f2a98bc44309394b8e19c8c7ca583019401642f384c20bca92dc8bb246320e42ec52098d4602c412d51fb8b824802126d2f704994376396870b0536437242fc3af10bd47763309302a3b316dc22191baa3a71abc3a551cba4620af28ddc74b23fe12728d0c2db06b2095a8c4c08f031145561d3876d0791451608284eaa24f053c0165111a44e1cea882c80f119143be40388c8a1d3213c26b50dda5c61d3286cc3a3079142fe1d1828889c7138c2c050af8b6e0fbc3858533096a1422825c59d26bd40c63858748a05b0a6c3d045418b7a150243ac3710b1a0254430c10b0311217e06c928090bb0ce41e5482b8eda0e9c92c45418a82178a3f2d2270e911f1e3f288428f5721744644799901e22ea3c7c0ad03291dce02481e28a430e7c0ce8749025a1c04188445983f60a0a1dbc63303c90bbe2ce9240859f16740ca42c587420cbc1e3423f847e0b14030805f20950b1611f905b00ba413a11fc05100a6015486e403b8c5a00ea0c6d3c3030b1f1c03c40fb808a04ac0bc818d0b01003602b800d01f60edc328810d234206143279127042614820c2c85f058a06143d58057001a194408691a108b20edc07d80c5215e40b481882cf21d245142e785210426449c03a81b907a21e243c3927b01ca4a8494e88a307ee0fe411f823505de0bb409887990ef2111c3b94521801a42bc22c82c50f56217c0c291450b9e42fc04281c9076e03ec02b9155042e0194140807501ce1e2c0cc87c323760ee40da86c90bae4772167d14500ae0034328810d234214843c380e50f1e0b3c86c806310be0b140c281c90f56116407d90af0b9e42fc04280e702be0524415485fa74a0612290c2c528050b3e4308057001a194408691a101f60edc42f91550426449c3279145058a06140dc87ab07a2116406290af205a40c48dd807325a220a43c487870f1611f4130826501ca1fac4518297048208fc16780f705da1de43b98798859f0b3c8e5885f22aa058c87442cf801a0edc07d885f22aa45140c28861215e015c8dd82c508b21eac039878b0fd60a5c12090bf0f861e1c9508213224e194408691a10c9e20a412f86c923ba14842e890e900c60b3a430c057076e451436483bf23b9217e162818503921eac02b800d08b203ec85782b300ea1e34400885f076e015c36494172289217e18c831d05be20ae1a28216830b015c0068651021a468485793cb076e03ec888821522aa42bc41590d900ae0034328810d23420844893864f228a1eac22c902d20624fd445587870f16097c130826501ca4a843e187eb114621d41fc82df05c243a427a853903320ee40d98183030a1e643ee8251052d20ae02b800d0ca204348d083b701f60844893864f228a08548aa87ab08b242bc8c4841127ea1e1c3c580e525421f0c3c788a310ea0fe416f90e909ea14e40cc816123960ee40da85d5278d1eae9fb90ae8f2b018c8fd478f88b2003402b825f0502449c343c64f03e919461db867d01f5173e961803a88b3015c1db8653001a42bc026805100a60154874912723420a0492d815124c10ede0068057215e474c22c9111076e0144029805521d2449c8d094050502441492d91550f1e451229ec08501e50ede1db91a123a6015c32e800d00ce1a1a1dbd0af27ee14f21a2c0652725020e22380830f2a210c2b18345093a173c1db81b48a7b474c857841d27ea0c5444590af083a19c229cc06310c2057222cd0af08b2468402a940b23a511660e480fb001a015c32e806724c2116485f8085043e08649c982810a720bec07385c5034914e69c9828102b6039a22cd1d300ae197400680670f5642bc01a81c901f64514328821f04321f349c9831505fa01cc02890e881f70b148578057001a04fc893805301f6444401a8073062a222c3c6885f08b2019c32e926109ea04348dd84c923a610cc29e91ca8993190c310866c88b346842648057001a04fc893864f058a42bc07d9111006a014c816903125a201cc3c48787249a49ec07292a1253a074445181f507f20dc414d8395044616c41a291bb231211f495183e908b212d440344c981f64f12167c00d010a039c0cc81b4858b003402b8409021a4f348d0410d80ce4b0207dc057215e043407d840925824f2c8d040fb858a43649ef91d9215e015c006813f224e014c07d91a1021a4b0416791d30c3a190c9f942cfa15e10cc8c4882b23950b1608680fb2342015c32e800d24c213d496090af027e449c029803323120b148e984332376472c03a84cd0f1a217c29c85d1278d0b168578057001a04fc8938053058a152c8e542c5806643041f390ee81f7015c006813f224e42bc07d90d900660b1426482cb23b20b3c85780332067014c35544c98992474c31981e9008e40ca863c6ab04d540ce85f9189237611d422e88a981e62b523bbc04701e50b3e1359188858b015c006813f224e42bc02980fb21b200cc8aa80750f12493426491d30ca605bc8c4826b23b24c542a986c9237645148ee83cb0bae0ee4637426b89aa4da207dc4c923a618cc02b810d215e) (ReplayFast.packedGroup 6 0x1964a598ea8995305fc0bd824723ae11846548cd701ce532a66bcca90aea0d5410486630eb2337c3578cd6a3af091c73094cf1e82082433286591f3e3eac02a841d0c36475aa67c26918915336024802f03b6533412394cf1cc2534c7a094d584d2192402982910fce07d2a69c2111f5618f4a6893e1111d53462178fa2a99f091c0bc84610c4a3ca46548b7319662254134882325460fac0858ee11c9208442148ef4a99b1a0c74d8e410c4a226c74882111d5218f4a59489b82fe05ec134864900a607d43e9889b0d66039c744848b1d4552d6a6694b51d59533612082471e65532ea65826d04ce3d62a65c57f0aea15b42bd8ec304d23b62a5fc17f02f6039aa5bc0e71d89267e1a6835f04b615fc2b694b71eee3a54a5f84771e3a09244cf845f1ed952fe74a8f7702fa05fc0e0802d1eca0f5c2308625007a3da4a5f92a3104a395c3c894baa97f104472b54b7a96e0d341af825b0afe05f42b6817f297e090c1238e8f038200b423c8e9b07ae180474f81e729723a8c2058a25299319f421c530982fe05ec073825f261152fea5b834d06be096c2bf856d08f252e44cfc17d02fe267c4d1802ca96f05f40bf94b7005a3ebc1a6835f04b607047998ead048215fc2b68479297a267aa5bc34d06be096ca5b8ead1eaa0f5c7ea80610c9e3ebc01e817f02f639d420880730f0e0394184934983ea4d2476a54b78afe05f42b6817f038600b41eb860108f252dc7568faf1faa00f4a5f8f3303ce084473a9013298f10a4a62c05529871904a60c61f263152fe7d78241134652f622e8ff0a977015403954b78ada15fc23c94b70ada15fc23c8243134652e6a5c8e9b08b63a8aa5bc60107ae52dc12389a32973118422f8fa2a96f3a6c74f8e8f0c4a079c1088e4109a63aa2a5ac2431d1d52ce74d8e4108524fcaa58c2cb03c952be0fd8331043905ae092833702d51a6e34d869f0c2d52b60aa8159005952ae2d6872d02e6162c3f7548985a25222a54c22d0511529e1ec8470a88f161ca2354a5875617140ad81a4a947181c2fd86faa94310fc21b865724c1527e1d58149034152762e2814b0345526e24c94998f02216aa4bc5c502960692a4ac39d0d5e47f2a49c3ab02ae0682a48c3fb0869523e2a2932495472a8c0d68abaa91b45bc84a84112321522e205842320d542ae2118421215546168bc9081085e46129e3c5fb0c0a2e5e35286ce8fcb2e5c61387e5278d093e1b5828d049d522631c81eaa90f0cc40ff821688a3158422884d8851712946d2428785160d4c1435485823e4c8aa32c38528c921b62c3925b10d9093e111824e8fcb2e5c3f28da8a907110ca155481896a2022a3fc1fb062551f63b493fb8d7a51d23f2cc27172e4fec3f2947c903b167440e547d8b3a20746f5547b805a184422654698e3651a2a3bc6f922914c9608f84eaa5c70ea40fd932505091f962ce87e5224e37923f2cc2716524b8c3f28de3023e153ca3b47e5a82e355c2dd8391096a1f94380870b1b0e51ec6ee80af059e37a41a483470ebe163ca1e8311116204b43dc819d018a03aaa3dd4171aae37a42c685bb0e5a05d43af943d116251ec40447e5a82e355c3f28de8a8f7110c6f047e58ebe163c3f2943ca8f318cc0f55477a5c605baa3ac3b10ead4b8e5cb8c2725c64feca0bc59d24194da64628748a5c74b8c1988c7ca5c72e5c9718c26a69f02bc0c852e3a5c616749fd52e3a24e4b8c2a781630df2378c6ab8de91b0e4d3c6f286ed103a37ac391870b21d54b8e18c881d0bce17843ad85a71b52355c6c3934f1bca37ac1c8829b282d449e2de85490bc134961d3876d28d52e5e9718c2718fa335469293c5224e0e041be8b96a24f0ce41e183511aae4da40c9811d274a063c16981c103b6077437a8613165202740b781670aaa05148934d259a4a4f163b7885c9bdb1bb415e4d25867234946c4c75b079534966f39475067251dc692838b07853496a39874f271e37b469293c51b1151de6f39475073e51cc9c78de91a46361c9e2c22305364f12a3ac38126d151ce1d19222a8e30e049c7546f82ca179aa36c5bd0a92149c2b385e0a3ef16ec1cf870b23ed51ae1be8335078d510ea2188b6a8d305441885467873e16ec3a54d558b7e178a5cbcb97035a3552a32c11d031d1f1e31b81e684ef09dc3e3849ca8c70e8c8f9546186ee21d437687b7117a513a8fbc1350e9a47dc0ce545f8eda2012a2ec08f28a5516e31b81e4a8b30ac40c45457a89e48ac0c454558b3620722a0c5990a8111a6234855f0bb1514e082818ea8a314bc0b75243815e490aa27c6950b261cfaa26c59310d9512e1a182350575472e37691caa893041426c5447888611a2a22c33702dd510e42784da8403080497654418d421a7430b543f87261d229c7c3a1271d50f61ba86ed0e754b8e9718c26a8770cb41e154398b361782a1ac0a9286950de0ea82d2a86b027c016543383aa085aa18c29f05ad50be404884f285b114426b542b900e22eaa10d21d0e75506e3cc8462a82f1c2c17ac2f525bf4b7c3a45405816203caa01c44308c52ae62ce8ab8a3d71da42f34ab9a3d6478c02280a31571500614d91cb86ea472c39d53fd8a92179a9fac6bd07620a149e6c06505114b8e9718b28a7970e1c9e552e3a5c64fd46d4838727994fee9e68da8a7eb4b8c9e393f51b514fde25d8102a7eb)) (q (ReplayFast.packedGroup 6 0x52c61dc83bf1f35522632392d0a8471e2c3f5824105213a3e01a80311d1d502e0249488a7bb039443e8ed0a70b2a0c4999349835a25b203bc07725d74bac73484211cc14bae21494d0a5331e24037524ba01a44047d3523381ca21fa876c4390fc93ca612f94be80ef504c03b4ddf8c1a1a9266bc037298128d67478e9f0cdf0154a05466981e648ca02dc07d092a016a03bce6100ee39b47208e690c3e4b3c92688870cd218ec31f86411d06399428b926089cf145c876407780ee504c730407780ee0022168c05507f101de30f817d02f201dc3379215110e222c926927b062a01e47208e49007a00ec1f4852b1c9e130473e804905a204aa03bc077110e19c203bc6430c8205f40bf924d24f62064338888b062a01e47208e651ca2392401d81c31c9e01241eb802c80173f8403b8fdc8013001c74a80091ee6002c72b8031086201e43c48315249a222c27383d71eca3da4320929889cf3d9430f852b09ce4a645268f7d1e7e18ec31e8f7f0c6a1b6c0e1924b1ef123b61eb843a801700247b9800b1eca10847b6400b80123dcc476802f1ee23a5472b800b146a01ca526c63f0cdd28d63c4924d1eca4b3c7b6400b82fa05ec02a805300a23da479f8f050a3205741858f651eda3dfc22e800a937305f40bf861325d523b60048f7302fa05fc476802d03863cfc3218f6d1d2a3d944cfc421272123b67b68e950afe15b44768f64896306b425840099d2a15fc0be856d02fe00244cf802d1eca3db4476c47308ba03cc476499f86be070c0038e950afe15d41aa856d1eda3d94239845d0d961b147bc82850eae26e452686af14691d4e0be817f0ea51f362e88dfe8f3b1b147bc453f8e86377a0e7c6050d4900260048f711eca3a5472b84271eda11740e78ee50d324dea0e7c427005e012478e869927cd00267b28e9506be0d5400486530cb2195c7bc8f3f050a3da472b806102fe05ec20893dd296d00267b2802f000e3a5400480491cae3c743628f791eda108c95b93e71ed2209434287911e0a025e02880728013001c3628ee51eca00bc003862f1d2a3de40258e571eda108c95b8f69086619fc00482111e7d021e6ba875f1aed00260298685116a021c78284f51efe03dca5982f1018e04f2003c0091eca002474a8f77133e1894230853f04923c740248ee51cae00bc0038409085210440e78f72800f4a8c40f88250f3a1e440388007012d14fe2b6857f08f2002474a8f7708c23ca20e7c7cf1ed100260e780091ce907960bd87e48013073c1a6835f04b6267c7d78ead005e1f3479980490012404c21481e50f4a14fc81247a5a97e0a0466b8f548a7f18f49c88ff083cb073c1a6835f04b6267c7d7802f1d5a1f3479980490012404c2148ed5280e1e2492692cf1fe100267d78009081210443e78fd480133ebc3e68f330c663bdc9c287890f0e1e2c92687a501ca1fac1359029001207947ea853f1eaa084432c82092962097c99f8f948a7f05fc0bd864f10fa4d220f2c6330cae079421980870cfe003410882151eaa0c847ca41e59dee3ebc80594bd26f50026319800900aa014c0288fd51eaa3c54108868503ca402c155853ea70b508ca59807320163c5402a86851fa91f3601d87cd062a4e1480994b51faa01542088072a70b00ec3e683150852501c03993851daa014c81294bf05023d52a5ac03b0f9a208c3e893e71fe152ce028806ea84701e42168ff0a63301f404c41cf869a0d7c12d81cf1c823126123857f0ada11dc734845f1891073e4cf9319039e3aa40178e9b08523a8c9bf8699a84620920e7c1cf26321a6474f865d133e00bc7518e9b2972189421192a3103e2124258927708663a9c2e886c91d751a6698c899f0d32105c7514699805e01540398789249a00bc34c540d80aa05fc0bd80e705023a443279308a63352e42bf856d08ee091c794c34d06be096c6244cd780a6190c9844c4981e62b8a460c17916e615b42bd810b19b21544275489b8d564a8a17ec17f02f60a0407341cf839e097c17e8e791c82091c14887e911223ca4730482da81a1f2217ec35f06aa073c1428289133e097c01782fd118220b474d841111352306460807285fb0bf403c88c18f121e2c92687eb0522091c34cce9b0c4a52e495142fd80aa102444d869905fa3f6244dc40905fa3a7a34cc24705221fa44488f291f3e0bf633282dc839f267c44d94b519ae073c72782fd29aa3c6a17ec89b039e393c1a6835f04b6267c66b94b5005e1a64624926905fa084c78f88c10f163c063f583b9052d230603c802f0afe15d42b6857b081201bc02a80511e4a3c040a888c085fb00bc7278c49043e3cc417e8f0100a201bc31e861b0afe15d42b6857b0f160c543f5888b296619b47608409083a0b747924c498c76199432c8f231e62015430d841d26311a660bf817b189209b40738ec0839f1a644cf889b19ae52d40e787c911261faca598f2902fe05ec0738ec88d33267c44d8cd7296a1a62793c0511e4d1a6674786270d0600bc94e87c9112652e434c54b384da0a4266bcf350c4e3ac40e787cd1046335a8ebc0e71db1335e758802f1f6611849518e7908463fd244dc99f069a0d7c12d857f02f215b4024847911363ecc7588efb08c2091c0c18b7299531964104489b8ada15fc23c899f069a0d7c12d8683299a32a474d8e410c4a226c74882090c76) (q (ReplayFast.packedGroup 6 0x394212ec2410f8e393a122c0091cae193c720807d009a4d8c2438e68846f10542108f9e841f25640d58a00830f06b4505413d8afe15d42b6857b1d3e090479240919da2099c7a8407f890e3b0203bc40b1f5501c61af8355296d016e243826713790026004835f06aa05fc0bd807f00b63f2c0488ff500e20a147a480e704d203b4766849515ed01c602d8e6900fe3f2c02a94b500123a8c038800500ee10447d140778b9e18b47d14071801201dc03f80710cb202441af835504220824334828881371e4c29d8f0f10ee4002048c07f001201dc03886c5000d016e04894b500b6002403b807f00e2001c04d84a3041e117474f813d030d083e7cf84850d8a3eca0c3c20f1d3d026e048807f01363a7c20b8009000e01dc03892d10c8e534a04dc00900ee01fc038805b08ba02447cf84170136001a048c05b1c821174730405b800e002403b807f00e202447208e610d8a016a04cc211027d016e732840b007a05fc0bd8e79090a191c02d80991c8a211c42280e7249a226412f825d2545024603f8091082e108c7cf409180fe02440c38e9e841f1214758418780aa52d474d80730f121e2c9268849254602642f58eb125a204f6243940d1d110246004807700fe01c4003803101223aec7cf809b8d8a026a048c00900ee01fc03880070afe15d42b6857b01223c9495b8138812302440188009000e01dc03f80710afe15b42398187041e08447a2805300e61e243c3879b01ca4c64203813c841f05fc0be81c102f2313463a8b63130610dc016804903be3bbc630810b0aa232120c3c055012200c4004807700fe01c40038073256e1e243c5879b0fd64c640c3813d84221b1409e41878afe15b4239800902fe05ec56a80ed01ce097c148413d8afe0d7c2ba83550ada15ec0bf817b050a475a04dd2b71f65026624284aa812301e43c380e50f1200241208031000e01dc03f80710136026495b809102731b1479a4091a56e0f449268233006215fc0bc85750ada15ec23986c51f664a8c2f585f30c524b4481a848728163b6477d93091eb208440484099a49a0904119857f02f215b479184731f3e1b141e792a31fb217cc31484071fba3d14a0582111dde02465b180910131026e004807700fe01c42bf856d00aa014c7a28f23042211cc45440819e6a3e5ca088efa80e315fc0be81790ada05fc7548e711fda3f44018841707a20154040807104823cc40e0847308723eac5e18a21144a024401680491dea3cb404cd24d0ef2041c1f240719d5239c47f68fd10102015420b80310afe05f40bc856d02fe026479881c108e610e47d58bc319a62894016804903be3bd46a9810b00e20f9c1f240998102015420b803102fe05ec95b80730b9e405c3c485eb0f364c64768930901ce0a047a8408188ba3eaa03fc00900ee1f347f68d1f202e39c471e8ea902fe05f41eb8767038600b4017866502e23eac211845d1d763cc40248ef500fe091411b80991e220144040807105be1e243c584f3249a212410783e509563e4426884c7091211fc17282e3257502660bf817d07ae070c016802f1d523fb475d8f3100923bd422e84230cca01e43c4924d26f65064804408180a203dc038878724fe1c9a03fc00900ee1d9c3e68ea91ce23fb47d5842308ba05fc0be83d7038600b40178ebb1e6202040248ef50afe15b42398e3d02e2334c21f88c11966076c9e884f324ba097c16f851900fe3c42040c17f02fa0f5c0e1802d0466075c9e8825f27a61fb4148407f80a203dc03887890f0e1e2c926879b24fe1fac95183e50132026c09e8139052617bc2f984d1098e042c040807f030e16d41c8829d2575347e00480770f9a39c47f68ea902fe05f41eb8767038600b401780070afe05e42b684731f56117475d8f3100923bd468f813f01da060c5534d1f869a0d541078f910d8e347c8114ebb88464f9a3e6c0070c5e1d9c2ba857b0f9a084c86493d50a76149ca5088b48f9b1f443e64ea79d4e3e9c2118fe89d4f109c2168fa28f9b05fc0be83d70ece070c0168009000e0d342ba83550ada1f3c2198f290d9619f41e285df27a2097c3e68ea31d323a9c75d83bb0ba231ba3e6c57f0ada11cc3e68efd1f4e3fa4808845d077631aa77ec0790f121e2ca11924d0fd60a541dd90051f8e3cf422e804926f63bf23e6c56d0aea177c7c58f831f363e3c22e87cc9e5315fc2b68473000e00247208e691cc2117472e834d06aa1b2c7438d1f878a0eec6da47679e521f4479480070d8a1d9c7288f2900120d7c1aa82851cf209a47348e410afe15b42398e6108ba315c33e8d1e8ecf002479480070ece3a4402994d1296a01cc3c380e5080e534e3628eb0a9a31d9c75184231d351d9e79487d10ecd533e7a484231e812af60298abd080d53367fa84231f651d9e0048f29000e1b1401883d702fa05fca6081c1005a01243b3805300e61e243c3924d01ca101c7fa8fb31df611749bd88cd20191d9ea60817f02fa0f5c0e0802d0092195c7a48f411dc2117403c8789249a4dec3b38f4ca98300c4a608f491e823c6c9f3c03b247e4f9aa60c03100a601cc3c4878724f603942038f3500763eca794c07700123aa47388fed1ea23eac029803108ba108c03987890f0e493407292a30bd621f40fa8f291da152f60c18b6ca9733a447ac8f4500b63b0aa5bc285297d52d601880371d35) (ReplayFast.packedGroup 6 0x4fe033806b00da01343718ea91e223b447a88091027d1b8e026806d00d6019c06686e329962bdc3cf8ec31dae3a240188abc8f3f01e4245878724663d62066cecd1e1e3a8c7a48079006201f413380cc8dc7007c00386890c6e008432e861700ce01ac036804d0dc63b0c75f8e890c8600c40398787062a039444593210cda3b74387c61d0db63b6a371c06d00f21e243c3924d01ca016474892cf1e811a0600480671d8a3dcc74a8f6d085e501c3c4924d259e3d92328c0ed15b117d6a5c8f3e841f011c107450786be0d5487c93cd0a7513fe1aa85750d8a1d5c7c08f790f263c140dc8659038618bc1ad857b1efe194427f86450e863da42968f7d0dc60f4428386d90c561c3c53e86810c2d13fe7bf87931e0a19642ba857b262a1b147bc87430f3e10cc7b8852709fe17d23cfcf791efe3c142ba857b1ed214b43e685071c2517d63a18e308bdf152c930425d88223eaa03bc0771fd9083e31b825303cd07c64ac81ab1241061e0c381ab035e24aa0c3c1871229066e4a7890b0362259203bc0771fa1001e0038ff0827f00c4a03807d019b003c3c340998c9a22b202dc26705ce509496281f080af05f40bf81c300da00b2003c05701e23ebc02b8ed500b63ccc0038ead013208cc73a8423009e024e316804325864a7202bc05b000e3ab42bf835f069a05e42b6817f04ae033402b806700b63ccc0038ead1cea00d40bd80451f5e3bdc211862d0fca01e43c48315249a222ca0f900b0866404c3d291012049015e02d8f33000e3ab41af834d04ae39d401a809302fa05fc0bd8fd5082e1f940cd805500e63d543c381c300ca4a8401680451f5e10e477b862d031a3e543c982131e2a04fc29d887700ad066e0038ead06be016c1a682571cea105c79980350afe05e42b6817f00c2193c9848011019b11c406040998afe05e42b68471017d024e0bc856d02fe0064a5380c080b7001c756817d02fe070402380931eaa1e7c04c802d1f5e0f5c7ea80610c9e016c73a80372611016e0038ead02fe011c0be80991eee070401683d71faa024c7aa835f06aa3b54141805a81330264026879f012605ec7bb819b1e2a033473a825d0fca085421c419b81323f543cf80931eaa018c9328ed4819b001c75680471f5e0264026879f012605ec0968e7504ba1f9421c8633033607a204cc04d0f3e024c7aa80071d5a011c2bf81790ada05fc0338e751daa3ebc2388037018208cc7bb82670faa01ca049ce750bea024c026806500da01a476a8e751faa3c5424380990199066e01b941105963bdc8639028819b3f54243817b03362ffa04cc211202619049694093800e3ab402381c102fa05fc01683d71faa024c76a8487144e02641088438813305fc0be81c1000e3ab4023802d07ae05ec7ea8ed5090e25640bc89210c021d4c0f4820b035612bc5004093800e3ab40bf804702f205f40e0802d07ae3f54300875302f61f9421c809927e20844812820b090a2484257820e800f023c0668ed50f3e1e8c2f78e75019a3b540478b632026001c018805300e61e1c95080e50f1207b40dd857f0ada023c23b817902f6019c0318fd51e2a09741e8864f11460fe410a813502622ff45a780930ef12d8e73a803100a601cc3c4924d259e3eba3d1cf5500ca00222f7cf330bde3eba3cfc5f51ce917be73a80311d763dda066ce75018a15fc2b6808f08ee0d7c1a68179019a002412d80ed00da17bc7ea46518f2619642ba857b00da14ec93b92610866149a066c0cd0beb108c7d740cd80fa013c7aa80cd1e2a00c4a038787001e099c7bb40cd9eaa00c402785f5280e1e243c3924d0ca203940fb82df019919462f593411f5d17d620b842f085a3f548098685201503363c588490f0e4a84066817d02f64cc47ea806b02ba14649b8900a819b033403e804f01964094062808f0aea15b40bd848701923f54035865d24c2146480580eb0bc2174c56240cd80fa013c06590250bea03342438fd500d64a2432e92770ca2102432693db280d17d602787a3261a1f5c3c581f5280e193c32684091faa0ffc81740cb84e21924245926a801f06ec3cf80e503ea07c406585f5025e003a56bc5530a924c0a559c42f0c86502251ac26715e917be24385ee9443019ca5f4a0b8022039a4dec06501cd260e0bc817b118331bc5b381ab180122a65a38b4b113f1d8459048479eda3fd42038f48908b165c1bd873c8f9b3db42428f688f3705ec3b3c0f301c51c9e7bc83bf207519a6244848b090e3f622f9c48b1d6117be5548ae5012a2cb2268d1e7155912262bf85750ada15ec7668ed9090a3b2a1f3c17b156615fc1af857506aa15b42bd828915ae2b3c0648ec51d9a3b64a65848500da3b2a171ca351d5109767aa8f151faa3e547f8864f082e4d0a122ce57069a0d7c122825b1c82312473a424585c600241228e4500ce39940328e510c9e390472b804d00221224120825d1c9e085472e83e71ca2395c73c826910520eec3658e86891300241228e4500ca394472b804d05ca39e41f3c6c505c50b96134889f080d0b8e00482451c8a019c73280651ca2193c7208e711cd210549c88e60852706ac556424580120914732806b1c96395c0368e5104ce0d54062835f05060a4a12ec23304b90916004824500d2392c062817b1cd203b4243819b15810a4e062817b01d2066c55a4245848a))))) (q (q (q (ReplayFast.packedGroup 6 0x403209cc047000e18b409c40919d4e014c0038eeb1e42430455e94150f0e3ecc7dc80e50d12185c36d8fc10c9a21f49848ec88077003c0088009008e00ec0488309005e17c4283879f00f21e243c6924d24f620042e88f8310823c7a2e8c0110012011402385ef0af615b427580070f463c8426686cb069a15d41aa856d078a177c79e83bb0ba237123d1c0070566188436593e91f8d1e7e7d38f2f1f1e1e6e316818c8c4318b49e145078af6004400385750a0d17c60078011001200ec04881e5000e011418486570aea15ec2f88ee70a0f084c3c986c50a0e149c92e45f1801e001c03c878b0fd61b14008835f06aa17c4144867d041117c60bf817b01ce097c99f45ef9f463bc40028f8b27563fa2184c0111199024601d800f002200240238045005e05ec7a08ee11e3618b403c8789249a4e847a684330fc900ee00887d1001f003c975800f1f56108c7f6400f81223dcc7d5803700763d441848fd1001e193c02980730be24f743c3400f812200ec7a88053001e3eac01b80070c4201cc79887890c6e083c12981eb249a087416482cb1dea09ac80d4309812200ec7a88053001e3dcc7d58037000e05e40bf85ef0022019c3108ed100e63cc43c4878704a6493407280c10612113c9a945ef87ae0244007817d02fe17bc79881c1008e00b22f7c00f007602447a88f7300a63eac01b80730f0e039420390170cba1e2493d924d02f20724316862104320fa40e880451dea4e8408590090bde2d8201dc091001e3eac01d83d700ae01140238ef51e6218b40c6879b1f220144788816300f240243c4924d283d1e6e048800f1f5600ec1eb8057008e3cc431680451dea00dc0398789249a49ec1f4826b03a21304258901a8e1f0bf407846219f56139e316803702f205fc0c2c07301261e24119924d27fe0302048c091030a00dc7d1418581223e8c048803b030a188402680671eda139c7a44621830a02447a480531eda190c98484e79d9a4c1c43f44c980a622820c2c03b07ae015c007804727c201b4048817900f21e24926927b0f36061417e800510de08cc9eb4185a2023fd2048c03b001e1e7c0c28011008a011c04884c905fa188430f93e122024c3c79a8efb0c7e063481c8f970d3244041358819206a139c92546219e4218847d9863d27e51326023804507ae001c3878f211dd63b24310804f00e61e2418a927b1116074433682b90c7e18f47dc8fc109923eca387c047008a0f5c00381790d324a6c22780f1017e08cc03c8789062a49ec445886f22024c3c76f863f04d63cd479d8f3909931a2436d8635259112c615586f8812301e40078185008e011400b879f00760c5444584b10122014c5594091862a222c3c4924d07ae001c7a080911dc21a2432e826b261e3d6c31f86351ebe1b6c30b44b19e423c6c30f888c830b1e7c01d83d702fa05fc02b8185089e12c426480730f121e1c92680e50e1e4a6c7908f41038221fc01680671d9113260be817f009a014c01681c11e3512c63cf8185089e00ec1eb80570392086426484b100e513262278789062a4934445929b09923d02258c17d02f205fc0bd804d00a600b47a0890d127e4a6c40f88490961061601d879f001e05e40bf80c104661e8c0c2886e8f47001c0bf81790182094c1eb80571e3a3c6c029864300e61e1c18a80e5111621fc98d930f0f451e7e01d83d7001e001c0178037006a00cc02b879e8f473b2412f8a208f3f3c847758637041e094c0f582c904391e6e227813d1f451c3e2278f6d25363d92371c23301811a067b487cd25a219be01b8f648be3014c008802f261100ee0bd90ec801f00ec007825c85c71f34968425d80120d7c1aa8065050a1e6a03fcf0510ee3dfa007c0070d12002401d806300ca003c026825d05c601fc337825f01ae1e7c004804d001e00ec032806300fe17c47548e910d02190498d86db01ca3ad444290568be3002401d8065001e01342bf81790ada00c403987870f1603943f5847308722c9c552809505223dcc98d8f3e85c7002401d8065001e007c010800702f21a6c30b86370d4210e4371821905c62d84625809518e9097632d825d1fa23a7c7a28f0d1f963f84018842f260e4c8212ec68100621c3c12e8f511e2217c480f470f883a503a340cea91d1a3a4475c841d0be119be3cd803a80ff3f4474f8fcb006210bca07403b801e00ec7e88ecb1d3e1a049d89406807700ec0078009009a01fc20e86410cde1e8c018807325a21e1c18a92a111161f54244804d00d23afc43b8edd0c82001c31b80210d121e94964870f27911f5624387a5a1fe3e8a3d1c641083a3a2403c878725420fdc2438ea28cdf107433780311d2a3a2474892651d4519be004841d009a503a09ec61f254501fe76880ed269a3fb201dc00f0012013474786e300e61e2493d803b1fa23da409e886f1e4500ee747800f0dc600ec32092d10cde01fc002403b80120134747800f0dc601cc3c4927b1ee63cc4754803b1f551b8e371879f883a0972371cfd10d0310bc7e546519d8204ec79a4267892a4b42007c00900da019c00782190ca104fe324840703ea09c476240919ea23d648808f40801f0024036835500ce0d7c141806b009a03b4340813f001e3b442178ecc801f02442178f0f1d463d24018807d04ce003a048cea91e223d44048803100fa003e00787872965) (ReplayFast.packedGroup 6 0x139c7cf404f801201fc01d800f02fa05e42ba856d02fe05ec1eb8057010200b40e0804f010601f47d187e50866016c7d3407d87ae015c0bf817d005a070403e8179006e01cc3c4878b249a1fac9848a210bd6097c951844f018208cc148407d80fa3d02041c1c102f215d42b6817b00a601447a48f030d0a3d3402dc5e10ba626244948961042e06ac19c8a06809f0f5c01d805700b6014c0278ec280b70f5c01d805700fe05fc0be8081005a0704004800f000e1b1402d407d82f205fc78d807d0136024a040c009001e001c1eb803b00ae01fc0bc817f009a01ac03386c52996016c1078253042a03042278081006e01cc3c48787249a039444c92a3108e17ac0fa8ec31eb217b424586b281033c247a08fb31f0619249a1405b8102016c7d18847006e4c1a040c17902fe3cd47d98035012601cc1198789018249349f6405b82f205fc02d82330182113c03e84070fa61f5c4248315095601cc24580371d9101f678d8f41006a1aac9f5405b85ca3c6c0498f40801301a403f803b000e003c1af835500120084040807d00ae019c02d828301da1b14a6594c115ee17cc744407d807601fc034800901020134003800f1d3e00c4039878701ca01f40328f45080e1b147ec407d86be0d5476580ed0d8a3f643348289019d016e01d807f00d20024040929f009a0084007835f06aa015c0358067050603b4a5a80730f1204ec03e8e911d1a3a2402d8e9880fb0d6c1aa830d02f6020c7a08f031d860f3c22e807d11d22afca148b0c810704c40418f09019a3afa09dc009000e085436283e682633e0c76380cd88ba28d2041c35506b60c64173805b061a3b2422e8b0c810301340108fcb00ae01ac03380cc80d301a4a5a8069006a00dc7908007001e01a4019803700aa0fb40bd820f027208547758f411f06193c9a18f090fca058421b40698a0e01a402a83ed00fe00ec0078007010204e404180730f0e4a843288131091219a409d8ff4826301540398789249a05e40bf92d10ba2191c11980c1089e4fac7d94083800e04e40e1808f00aa05f40bf817b00ca26e401680e700e61e1c950813f02624b441fa864709ea020a09fc05500e61e1c9508789249a05c47fa8e3b1f46001432393eb0c5a4b441fc8443092609f209cc211041d04c602a80730f0e4a840bf817d038600b44dc83ed02f612143f284370a96020e003817d069a05ec041903910ee3c5c3c9815d1f2e4b340fd83b912f5020e32c857506aa1c7c36587568103023c02a83d102e2061404080c500e2018c03992d10f121e1c3c580e525421f0c42383f9090a120c71f8f591e2e06ec34388a30a02099413082ed026204d40418778810306141f692d1091219a409c8f4880d3001c00786c500aa01cc3c688010f0e4a84072878900120f4403f803b000e003c317857f06be15d41aa856d0af60974144813f0cb201a413385eb0bee191c7588ed91e2e173c03e86510ef208449f880f7040e0aac04082df063a0eec365903a84cf15fc2ba856d0af64b441338ed9090e3fd2133c485092a3b320c2c6470c9e3d6209fc3ed0bea532c343407f9eda00ec09f8f69030a003c7b2803704ce195403f875284cf003c7b28037027e3da40c282e305fa3b140328f3f0c9e0c2413344ffa54648fc94e42fd806e3db4003813f1ed20614007848725a2191c3ce42e3801e0b8c7b28037000e00ec09f8f69030a01544dc80730f0e039495088af1e7e0bf4762813b0f390bf609f8f69030a0bf47bc86470d010b8e7b28037027e3da40c28f7f0c96141c133c2e31ef101fe7bf864b00aa01cc9688787090e4a84762806300fd061620b8f6c827f04fc1338f64827f06141eb803b00ae019c79f8053001e001c33780750f0e039409f879c830b0f5c01d80571e7e014c0be817902fe0024016866f03823d9478e862d04ce061204dc44f0dc500ee01d8f650136099e2118f6c81370044004804500763b940238f1d1eca00bc007800704ce3da427f809b1ec64eac2f88f7100a21a1478244ff8076099c7b4801100123d940238f1d0c5a0114772802f001e05ec79f805300e61e243f2924d0866507c7b8426780220024022803b1dca011c78e8f65005e001c00780550be23d8c04d86c51e7e3de403888031d89026e10986cb0a7613fa01dc0110012011c022802f001e0d7c1aa803b04ce1964283809101360a2410482130bde015431087270f3601d42f88787254219423cdcfb3256a3b22393c011001201140178efb256a3af2310cf97256a3b1a2f8d2c30c4117be7cf8eef1e461e6c7c345d18f121e1c93d92a107ee17ac323929d1e69026e003800f0076099c2838091002205fc0bd80e704be1b2c3f2802f0cfa174402a809b00e652c495e878a81370154008802f00f21e1c3c592a10fd60a54393809b0bbf1214a4445d18ada15d42f28fcb1fca175c64d4507801e0c26362800684cf0c2401d8007001e1b140088f411e8a10440178f5900e2191c1338ec2861300ec003800f01221b140f6802f002201c409c8ecb1d9a20bc76b413980a607b4039878701ca4a84203884726623f62048c0910822108c7e540919f3e105c7d1403b80220024007803b119a014c32b8047008a00bc00b80110032001c3178ea7012204e4039878701ca101c3628efa82733a9c029800721821e243c3924d01ca101c09c941f0d8a)) (q (ReplayFast.packedGroup 6 0x374243ec385024e21f25fec12d03da0c325e5cbc3283a0b4a5e1c2d30c720b5a5b1c833109a11942b084d690ef048443b4b618446092a593c65924d12ae6392857483530e948fc415b8b8a056c0d44ab38cc21c8253ec395073a367251ac3a523e522b6456831094430e6c1ce8c40878f0e9c1e34a0184620d921e3c76b078d26e62b284ea931315e42b584ea9307171c90c42e18ca60b824bdc5b7237508060a68200858f0d64163825692cb0e941e349618ae2028c046493f881e420a495c29f061924a60d2806323f124361c181270166063a474c8b1119b22fc0f248af8dea0b52170c6550eb109be170826e915b198c0328208914f230c0f248998caa1c823e5c4bf0b0109be1ca82e904de4e6a3b2c5c70ec9117e2c9845f0e791bce3e586f28dc7171c1d986e291030dbc39d487f8e361d62360c6c1250d21f60ed82d290ef076c16c486f8cc615d2423c12105a52106351825690331a9c3808574900716dc8e9480180c605a23efc16303491a160e386848fab1af4061433d86a20cf20d3c383075e519490580a3016615942b581a70f4a00b23e9c14726151f460a093f68f9b151425b8d4e8f4b05f415092108f47152c0b646b781ba1ada3cfc1df02420b623cec75b289907260e482d28f3748ac9024793a3f202142e8478f8b8e48023c6c5a50b011d961b291f90112174208bc117024e00b23a9c59f08e1156e33e855a8e4f52b40d2470f88961742371c88100ca4db2310c35906960d7c31046b781b600b2359c11300591a1e2c9859717951a16150802c8d03167c25884e88cdf022c04284728cd3083c16d4651850a17cc1444621a4424e241b245f787220e3460c45f5808e4eca2f9c065041517c60ca91e3008a4ba22f7c2a306c917b62ff85fb0e4915ee1c1857a8ba306948fc806301c1173e36f861684630224118457f8aa213ba2bdc257057e0d922bac5c707661d622b1c6c10c2d08de2d082368ab707ec10e44ff8d7a13fa283c551264913fe33e86ce89cf1f7412744b18aee11c2098c22d026112ae40787de89270e148f1448b8d6e1aec30b426184ba0982228c55b08a112261ec947a89070dc4a25447b882a440a03dc41500f5116632093c8827316a409c44338c3a2932017c62b005d0fe61d6946887eb12dca4743e781ae03c21f2c4a5288d0cfe01994b2867b0e149d2429d837e0a720bbc1770ec9081e2dd820683cb0e640f2432180c21a1a184c58f28790c0e21392e684d7010413542fd86f2513a171c3870f1d09f631993f084db0f5c453405f80be21da133c3a52501069e0bd81a684cb0e040c9407d8c6e01f2130c5c7018603b4900865b0e4909761d29496848b17042a785e2846f478c0ca80850231081e1cf874883eb07ec97641e58b6640c20c6c38715710616056946482ff1dac3de4171815e521209fc385032504ee2e0876f0bc904e6298921682630ea422c40ed8b8e0ecc3aa40cf888616342b140cd82920eac18640cb850a0a2404292c08137019497240918b460652041c3b10d7a48e2040c1d5043d01fe1d9934680fb011c12981ea80ef00dca634071867e0cf440540698b6212d4a4d850a80b701140c583032669015e029931a809f145c391402f85720742004d10b03e9001e03180e6800700240018e6d0aea15b40bd8e690bc2174c730841f0fca10fc0178007069a0d544c1803b8d960f22017c17b1cda398420f867d0fc9003e19c8216801718b402d400980120f5c001800702f209140058409086639a47388e610c3e00ec02b802f008a011c7248e4f009e39f431a8069001e221c880866d1cf218fc34492c90db63a0a007d24d24f64a6c007844f046602fa034c003001610240048e61086639c430f83d70076015c0178245008a39240238e4f009e39f40348e790c7a440498e8887098249ec25881d080d3000c004800b007601b4387403b9cc210cc7388e5708123944321847b261e3914442806701ca00ec32e8a2124c2097c28c81f500ba392a01dc06700e1002e0048003007639c49f18003000e002401d8e711cd21a147258e5707ae0d7c1aa835b1c8a1b1473c8289091609b43e788a700da3a0c18b800b1ca100ee97581e48013002401d817b0fca08dc7e5840f1f450026004803b02f601dc3f2405b808613fa027c26b05724ea201dc4390013000c00380091cca39a4362867d1cf21214647400f808618b494e4009800e1b143658003001e00ec03880091ed23db47bc8f3f1eca3b14030840b100500ee72b834d06aa39947348e871cf23984242840b18ee084c72e83c507763692007c0070d8a000c1af8355001e019472b8e651cd239e47308e45051219a4205826d1a41003e72b80099cca39a473c8e611ca2102c4174003801202440048409001e000c02687ce8007002420483d70076015c03f835f02fa0d540bf800300ce0434a6794cd005a0a1413489c68007001c00786c507ae00ec02b804f000600dc7a08fa31d92032c7d9404f87ae00ec02b807f0012533c55e94cc80170bc46834009809e01a4003800f0012002c09c8f2300763e7c0bd862d09ce014478687931f0e1f940c6843702c23bba005c069009e002401d8007001e05e40bf8f4500a6016c10782531f3e085406080371f0e113c03987890f0e493407283e525460c8426086290015016e02780691e8a014c004803b1e46) (q (ReplayFast.packedGroup 6 0x3e82562c40d084e399a44cc7310e5e2262149c29316412aae54c8ac5163e06ac555500585d209a46845001890a3fba7fac6390de93fc61748d829fdb19743614fe98bf61c7a7f2c65b0d853f8612f86c29fbb0f5c399873103823f7430b863b0cba4c3c9418fb49fbb18dc31c888f0c864b1c7ae488f911e415c8154fd98c3e18747de4fd584864a727e8c761287d3f2e30f840f25e93f1e1c0818e9f83194c32f82189f73102c22d862507ee000495147e78b3e4d4427840098c8600221adc5c1074a06921aac35b06aa0c32147c06104d2101c3f3828e9f6702bc23a4faf80a601ca452c64f11490ad61d282b49f570dfc9c74fa7875e171c9b781a502821ada7d1c58b15593e7e18d83c09f370ec491c4f978cae4c0a7b1c3090dda510a654c06519513b961cf819c9ceb0cbc73a45078b42141a2adc3310ab50db61b68f6292cb0e5c772427b866209ea43bc33710ed200e1c089648fa304543e846878b121a1a122c39d100500fe2cc8244805f00fc017435f86be000c347834d04b53e5601a80048a4316ec29040cb9aa6032a7c8c39921b93e3e1c281170d0a0b6a682c3991a09314e1c9839d18a534361c9838f071a34327c5d075084242827c3d1ad22fe108c8524f8386f21cea4a7c5c9129d3e0616b834706213d8e1bb8f629eff006c00880c09efb070c98f4f79978a14d45f342a182260a824a7c187129e06c44854f77836230927b9d12f20c6104489a4f71a89a2b827b6c01b002202e27b4c6650c2d3d667aa90751eb242827b2c11d02dd3d6e0e08f5a9ec70dec6674f45885245b23cfc2691e890b1e1c181df0f3e0b1c1694f5f87b6184c30487210a593d567aa917b082246727adc1c504ad3d6620790849eab1074214915e98c318dc35244bd98c24ba2150c4bd05412b562c38585165d24ae0a8892a95a72b545694f5180ca49a27a6c63526561a927a4c6310c660b52798cf3116513d16324882885ef0e6417b4f418e16373217bd2df05ed3cfe2c585870b0a2f1a79ecc390a6230ea163c383058d28f62c3858514793cee71885311c4d377e2ff8dde9e73168c2384f35866e3cce0928eb49e3f070478f4f3189522cc2797c6050bda1a92796c0ab00590a8615093b4839f17ec0e74f29835a3c8e0d78bbc979f30940d88b5689cb16242c58587179d138e27284e29e432c5c0d88aa495372b440d88a9a87ff15d41d983ff03492fee5fd81af03622d3a78dc5890b1616145f14bfb9e362fea359c0450d653c7e0e182169e3b03040794f1b835a2d7a78bc38323413c561a8834705b52b3e5678bfa854f0eb438982a69e230db41b5836f16f93c3e397829f26f13c362f6924e95ab12a456a4f0986b20d2c16d4bf797ee3732782c2a10226040a781c63326c12a8e031806512552a6655181b1035e2a62571caf5051a2b8a77ec4a910d92b365668ad09df717249cc4ef78c0e17ec37a48af8382071c4574091815e0242457c6150c0622ba72ccdc70a6e36a272ace591caa1e8277ac5890b0e16146fb4bf78a62371a5fac56702052b3e5fb828d17e92b365668ace9de316a42844acd851a2b32777c6130c121c92775c5a105c53b9e00e801102553b962da813503391bee30986010df53b86913873c9dbf0a6c75e4edd8c721bda1fac5a107e91bf631c86fc9db707ac31b84709db30c141b24ed781663b4608d818e860b0c14768468d80261a3206fc0130022037a76ac5c30ead173e90c85cf0b013b4607f8eca9d9b0cdc0ed82169d971b84154486186e616444304ec9818a527a762c5a302363b1213dc14304f521e643c81e48e9b0dbc18d83090e73483c9524727865e0f2a1a1c1351ce10ad62e28726849705cc1a1824b03110ab61cc874c84770dc411d82b5055a1ce215ec36905793b1e02482549d8b02d40c84ec386de1cf2760c66125551c3e2b8870e9d7f0e5c1cf8d9c9d7b088c1b887968e7f0dd439f4ebb8dda456275cc38127013ad62a8816e9d63008c00e80e09d5b0e9c7464ea98b3e13c2753c39520593a8e38d93289d1337447448d9a854f0a9c18742bb85360aea74fc023002a02ea74dc3a128751d362d9874c9d3348ac1844e9583ae087a748c3a524453a3e1d28e8d86fe0f22744c31b1ae13a1e33e86d49d071b6c390487f875a21fa159c6570c2d0abe1a4831082b70eac0ad424b85660abc999824a86870dc41a14e7d850a0cc41ac81f49cf31dac1e5427b854a07d2044c27b01110d0e3d687b30f421f741a182ad049539d60a492849ce30e6438592e103c91ce640688bd0e7122b63b587d4819b527c0a488ad019939b6114921f1cd3095c732c0471cc318cc0f44ded821637b272ec6590be5395e2cb810b239539462fd86f69c9f18c437b4e4b87460f12724c25b04ae011c9de46bf9b3638dc3858e2a8ac71afc2b14e45917e50fa720c289050a019496b40bd8036004405e4e3f804e006405c484783b6211a71ec385179704745e5946488cf119c3cc944c9c770df49664dc5845a02949a2460d8c6618c416c46058c1a181439245438a8612dc9314d53838a070c1424d218b861d625e1c2d31786079a68fd2f704a1334e0fe82868e9b1c2c3a64c77896e150c2cf84e882af055c0a9802c8bdf1cc42f74c61808a011c16c4c4985120a0c32f820a98330ecc3c9468d80220382044c0890d192ffe71a8e370ebe) (ReplayFast.packedGroup 6 0x1440fcc1f9082e10447d241f99cd6102c731405180a2399c7d084231f99078e000857d0ad611cc107847083bb00041b0834f03c607a431b825a80a30774028804f1f5a01442178fa483bb398c028c05108521084735407783761b6417885f90fb207e2028c04f06ba39ca027c1c10c660aca000c04f00a2102493680510002013c1088e6713d23f4a02bcf0111110146027821100ae0144a098fee80b348d4135405180ae000402782110382014431c81d928263f4a028c057009e08440e0807700b207740ec8619041a4fcc7d68f13006e116c028889a841b01b433294190cca01b421f927683bb0164347807700ae0004027821103ba3f4a0cfc03726fd01660cf807700ae016431b81dda7c2223a02cc19f00ee015c000804f0e6607040ec8fdf1f42415c01b899f110e3a84926929b089e01647eb41d98e661cc41eb8f68833f000402782110e661cc40e08fd3202a0f5c33281d880ef015c000804f04221ccc39881c10c7601dc0cf8fd3202a0f5c0ecc6370c2d067ea09805680ef01dc09ed4131f5901de2f5803708b601ce34c92a280af000402782110e6615f4398856b038239cc73383d70cca185c73186190c6e18e40ec81dd1cee39fc338888711224934735847108b60f8c02b86970dda356202bce030dda1a4c659400180ae398c735804f0422015c739861f033e190422c899f110e2214721924d254201cc73d80771f72000431b8e7680ef197c399872f090e1b0c1408e468003190439992b31f72000473b8077027901ce027821100ae39cc30f8459110a4a84443924d0c82267c721819f0e66121423d8fb9000239dc039813c80ef094c03b419f809e084402b8e7307da2b1202bc04f0422015c187804f0422015c02a8fad006e01bc02a87872542067c810864b07ee08348009018841b1ccc397865f0d860a0476984871fdd067e39987310e5e198c0cf872109ea07ec16886470d86406203bc44f0d49015e03b805683ef110c2d893be80eb3f2c02fd23503ed015e20e8641060e0b4427a804f083a015402b8f0b00be3f0c1068fa90ce2222c18a807500660584776405f8e621cbc331830b0e51015e27a87310e5e017c02b8fc2833f1cc439780578cc61c7a027c04f033e394c7a182e900ae01dc7a340578852015c7a787d71eba0c047b08433110e493413581651dc50c06398872f1131015e1eb84290e6615f41b185730ad6070402b8f611d8218e47ae93870605015e214861f006e1cc431f8a4d242a221c771924d059207dc29584c10dfa3d72027c19f0c86015c1748e5b0cd62214072830105be4a8444387d71cfe18740278e6f19ae399c515842b1cd528ae73f82df15663a1436c83d71cde49340dd87330e6215ac2bc81c11456185c73184e90c6e0f3c2658e7710f6389434883e294570b7c5598e851cb60d841ab865d050a39ec515826907f6348a559c7310e5e2aca66bc72f00c2106499d88a51e563a12027c19f00ae0ba472d866b110a03940278e852642058c7264ac5a56239aa515ce5b06c20d5c39782851cf609a469f870b1a690c060f988a304be09a47338b1f1cf5013e02782df06024c14726404f8e621cbc02792291cce4e8c73d466b80ae0ba40cf86430cd618743eb8e7e91331984282c5170e3d07de30f84290de1015e17487d700ae0394442819f1fb2223421784291f4901ce227863700b3094c352405780a6067c02b8409085e10747b78059080e3fdc7e6810d1d9d015e17487310a0a067c515888b062a07dc02982e9033e22644458315080e015c12f8ac526423c2c0af807300663bb258fc7330e5e3fb2562cfb50e661cbc7f28fc294573f6444648998c86014c66b8f668faf1cc4282c2cb1db907de01b8fae833f141417482151ce63d4c0298f75033e406420387d7062a01cc01b8fac833f0ba410a8e731fde14147a98899033e019c32e810d24c210fc28b8fad0a32408401b80991e25067e10a8fd31456067c0fb4a2b842a196c0fbd0211fa6193c73980530e5e3eb421c80371f5e1e1c6f580e5254207dc38588a491333d4c7ba873306c20d5c39782831da61b0c932865d1fa5141617482151ce63eb41aec4231fdd0c3e20b8fee85d3087433b81c10c660acc58f8e5f11321ccc398835706ba185c1748fa11e8e00dc2828ac51e320c3c5158fe29e331cc43978f988a0b1cc439785051e8e014c7f193070d610ba617484111e31141638f81510e410ba6398872f1e86193c1748fc30e3e1c8427a851b05be2b14451850505a10ba61748f42963f2c7c72f8899038239cc3198f931ca6396c1b0835706ba1954329830f1d0a0a148028e7a9f270acc7338e530e661cc439786171f263a140cf8ac51f33146c38f419f8c9e0184398872f0e3e067c3904f939ca60ba61ab835d0e020ba418789f485671ccc39883d705653c1e39886f49cbf3e1410e8e5f1e0e3e2420881c10c6619dc39987310c2e3c6633e8a2e9e0f1ccc39881c107ae2c7c7c9863305652c7e333821c93d310a47d04899843a19dc0e0835d06ae0c3410e863311321ccc3988617043a0f5c1ae8357061a19f44f48b1f1e0e3a147f184111f853c1e4fa82e905e23c1a58fce531e8e10447a14a2b85d227d24f4c5730af20f5c296835d06ae0c3439789e9145628cc3858f991ec20b9c78c4ac5958a39bc7e784111f512b165628e630836)))) (q (q (ReplayFast.packedGroup 6 0x12431b81d9009e01ec0288fad03063d9c7a180531105016602481e300020d841ab81c100b23ec40c186370d4e07647b382851e8609a462b40598092013c1eb807b03c6014439881c1006e016480a863700be51040ec8f750c7619747a9901904d222aa02cc07b006e0124027805700ea10fc028861f25364934443805921fa065a02cc61f00a201644468f5680b3012402881c103b218e4815843300b101d60f18051000231d2024c05703c6012402880011f4201d421c80e51fae083c750845d18e903960248fa100ea015c21c81e300a2000422d8c7480eb01ec0248fa1006e015c0f18051038218cc0ee8fd70c4a116c951881f112601d411990b503c23f6a03ac0491f42015c0ee8fd708b601ec01b80510c4a4a8c40d80e50c660f3c00087330e6207041db93b30032185c32a865900ea3f8c7a38fdf0d620b2c7c4407b809201ec0278e6683c31ccc3988653148e185a0eec049009e3e84319805703c6014400087330e621cbc0e0820f0d8a3a843658fdb08ba3f9c52386170caa19d429f8fe280f701247338057000201ec7398e771cc6083c0cb8e430c7a267a0cbc3d700ae000439987310382083c31b86170c7619744cf8eb283070f5c399873103823ec47da86370cba185a03dc05703c600041dd8e6280eb18ec32986550cb23f6c7f18f470d061b640dd87748013014c00440598602003202bc04900a2000439983610afa1cc41b1857306ae15ac39781c11f9a3e941eb804f1fde015c02c8ff30c6e51040ec8ec11ede18ec32e8f4b050a400c7fb82692202317462a888507f6039462c870b03e501660248fcd009e1a3c02b86cf0466013c7f780511ede2c7c12f93b880af078c02b8ea500be01647f9405f8e66318202ccfa508c2336c1238f6e80af01247e6804f1fde000402381e70c723ff42fd820f1fe63e9430f83cf03c6014402b8ca10e621cbc02c85052005016621986d90c7e221402c8c4d12f21a443ba40598d261a544c0877480af3ff47d2856b0af23fac27484cb190a313c34a8c948093078c02880010e661cbc02c8fa500ea3bb49ef805f1f5a19047ec80491d3a083c7d8866d110a222495087eb1ece015c12982c90bf61dcc119829104be01ec24286c31f6901ee96592b31e86013410440579ece0d3c1ab83151f09012602c8f67011e017c000805900ea3bb49ef804900a2077416480570466091c3e38fb080af3e147de8fad0c82015c82b407580b23e940f1805100021ccc1a7856b0382041403a8fb1041e18dc3528e9d032e08cc7b3835d1f5a01ec7da848503062d9203dc6c71f92078403d818316d5078639794bc80f71d7c95f829680eb041402c81e300a2000439987310e5e0704347805f1f5a190430d866d110a01ec4bf8c7f18ea1a5462586cf03c20acc9648fc300ea3d0a0f0c051000215ac2bc863903c213c41358fbc80f7017c1874075a54203941e881bb11462294382870b0eea32943488c8a80bf18cc028800103820d7202cc1e3000201641dd80750c660164312805f0082014400081c100f63c1c26083e9104a1e44a5d8e6a80f7041439987310ad615e42788ffd18fa13544c3830280eb016402f8041020a078c02880010ad615e403a863909e201ec320820d1ffa135498e420da6fe48d487f407b9fde407422d84d5190901d602c862500be0104028873100f61904336931d110e130426a924d26fe01d203dc05903c60fb402880011fde116c21c8c7480b3017c02880010e62070402c8ff30c6e0d747f78641263a130426a80758dea3ff202cc059041a017c082805913120fb4028800100ea199c21a8c79099a1354807407580be041402c898903c60fb4028800100f60f1426a843718f1016602f81e300a2000403a82d100b201ec1e2862909aa31e44c3830705d24052183c0010e661cc40e0820f0c6e3aac181c6750c2d01ee000845d190a1354815830b0d8a407202cc05f00ea0b44028807b1f9601641e242d18e623fd203ac1e300023224000805100ea1294647407598fa153464d405f83c60004183805f08ba322202fc30700020c0c16881e3077600049ef83c50642130402f8e7700ea405202fc0510002083c721805f1d550f16000902b041e3ada190c0010092049473042e980a20004190820f05d239da1ddc45b19110c1e000830327be0b4426080511ffa18a473582e980aa00dc35586f080bf017c44e42d18606078c02883071cd6015401b83bb1d4a0b44a618fee85a30004a0882d105d23fca168c00105a10eee00093df1ffa18a40f180510382083c7f983bb0c660d7663e87330e6219d41ae43bb87da0f447f784390c8231e44be8c7f18ea19b4373869123dd0c561e183b918e631ac34a829685a33e347b7834f06ae1b2c80383c505a10c1e183845b08ba0c54000863300a21ccc39881c10642083c73b80370bbe409c329835d931a185a190c0511c863abc01b86c50bbe3aca18ac45d08b60004028830f18f20f7c1f083151d56531472143158002083c80a84d31ced0c3e1f68438861740dc2428c8286073bcc181830783c6000464443038002116c22e8ef9041e3a2a178c48d10110ba62308c8885a30eec63842b3a542039439987310e5e25fc64086170cc6196c7a18fb525961abc190426b98fe31e43768c5e841b18e4106425380924fe2106c0010e624f7c4c486f480a3) (ReplayFast.packedGroup 6 0xc0c3863706021a9c48a8937127a242c788875f072616ec3a588c311661cf42c7854f1249190e230800b150607cc363885d1319121e37b848688c3002c54184610ede183c304864327263ab436146438032009c06080f311f915e61ee83ef09464572230ca1311fa1184321863700162a0c18085530fca0f5c2bc83bf1ee5190e47e84610c6e002c54183010aa61902230c46111f919063f281f1094624740d589548c7b29642518a2e8a57154c180446180162a0c3b486bd0b7e0084013852b0a31101e23084068017002c47e4639841a18e2005c00b041a183c30486c301e203644c6819f0fca18642bc461f865e4c9a2f1c5e3147212a451345e3894a129c512400b8016065a2e6c35123e515e61eb84cd0d9201868bc80612335103e2d58a60880f0f6c08f84068017186400543e394621d74519404980f61b0a005c5cd089e0f5c1ec800b09963ce43639179233646dc20786410c3e48dc01b909e8017173400586c9099a002c364820d0b9a24cc0d8863d08ea529c1f183d7009210e44bf4049809215e42f18e3f0c7f0dfc748400b8b9a0f5c8cd893322f2002c030c411213d002e2e6913d041a06c431e86d5237a529c2b6856b089e45e403080050486002a030c3d72336183c30480210032484c89180610c9e3f84414463d8c1e18241eb86c70d8a45e48cd913d236e103c320930f11121fac7f0829487c7173422783d7098218f436386c522f2466c8db840f0c3e190499e83e28c7b0f643a945cd841a1a9c307860907b2173423887531e7211d42b2861911fa18f4492893d126e1b0c104890b129e519ca3188c3076e244a31ec8fd009308342b281ad011e172430786090d8618ec024820981b2082231dc3a328c6186c4b9895d128e3a64430461b81b247e22e6c20d0b9a186c31d8435127a1d7449b463b8c3618ec3ae89008c770834483461b8c361734351868f041a1a9c31d8435120e240431e88c31166162439e837911b118f6353946711a918ee49e89371222242c2c483791dc2519a30dc5cd0d8a0f5c30d84351242129c21c89188c371734363820d119e3ae430d86398c722a5c3b18a1e8c731d843ae8a188c371a3c35185cd119e1b1c75c86391202162430d873c8c73173446786c71d72083445888bf120e1a9c2d6874b0726238a30dc36f06f226622e6c6c70d1e083435393490c32186c42285cd116222fc31c89070bc61d2c1e58399065e237231cd349041a18de30786090d86187606c80f08c3708343078609004206c450c8901074a0f2c42e832f07921b0c1a580d91891186610685f995261d7454645eb82ca13c22f1c1b111c5103e1eb91792336103c8db45df899a42ac8c2457d80020d841a782568af3233c0d688d48a9b03649b744cd87ae1334a46840f083b107483944cd87ae45740f1919089970f643628f3888b30fbc24b420d89961534106843502f2168c22c81af11a90836523820d06ba132a106c4cd099615340bc845914b21294221820c86bb06bc4b6420d876616842b285ab06ba4dbc0d280c514d24804a4b820d14ea1a9c298849d025304a42ec454d899614fe0d889328a5703b41fdd20107f5132e47e8a130ed6008430980270e4e132c13086bd0a33039c078450587de0f748ae44d38ed62172266c5890b0e292a265c76b074e05fc91c85c31ddd13263b58726890f0f6c754447b864e091a230c6010c261bdc09f86f488bb0f5c2e2814b294a3d7a077c0ad01dd11663978982886b0f642d18433815e11ca20cc6010c261bda203c5a109e10f161be83c487f7182430987250e420fde1d9949687d3168c9a743e1866a0f2a1efc36f28410f1e1ba921d06110f1614f832705ad0eee252886c85ab0b6c0b282d4876f22cc18443638b5a3f421aec76315190c8694585d8862b1edc067430f95261d7c546430186020c2e1eb843680eb01d43f2430782f216740c343038b7a1492180c183145d0bee1d2929485f30d4c12a42e9a25a0ee48a642d18c4e3f52164c3af292d078632381e0856715948f1429186fe1d3a135cf55083610c4213916084a7103420c9076848f0df41e3418383060f5c1239075210a102c849424787ae091c20b842322bd091e1eb916d0822463a106c6090c26052c55c4209875e47e20f9c59b294d07860308269104e101a0c1c18307ae07820f1c429127d07860ee9071082641ca0eec41f081a420a0c1c4270305076614f8383286d06fe195892a837b06f40df8796833f0f5ca64419b8b5629620cbca47094a29620c3c72f0b7e48620c1c3d7085a106c8ae413d8aee1d4a072c4d507d5025e17d82f880f70e0486c40758b82178a036c63525e1017e5b48057835a300a028c5990bc1013e5fd88c08093061c0cd40098e16328a000c1c1009200240ec861900da1994000804f00f6015c028805f1f5a00dc22d92a3104a1e449369261087e146404b8f1280bf000403d805700a2017c9c3819e80bf0124027807b00a204f2004c0010092013c03d805700a2017c30d80751ece3d0c02980091142097c58f8fb480eb015c000805100f60124027805f033e49344438fdc80bf3eb47a980370c4a116c02cd03325450006000804900f6013c80a80512825000602c8049009e0f5c03d805703c6014400087310382083c31b805f2882076432e807508ba3aac7598e971d26187c26440758382)) (q (ReplayFast.packedGroup 6 0x189421180728a7f021402280008a5747e428cc34703291416033840089d312d42d4850a899b166c2f244cb8286053401d44958e4a3c3c38f400180021e52245c0011f4d0ad600082b4890f00047c7446f80021a1222ec0010d65045e000811682af00040ab443580021f4a20cc0010ac5103e00086b68813000431041a78002069a11bc001046d032e00080ca831b00040c64407800251021fdc00109150f8e00094ac87b7000493343d980021a6a08cc00102310f5e000943486bb000496a430f8002185a016c00100590c2e10a8f02860f1cd426a8df6860312d4172c58f1ec508169c58311040907e645881f3917e09120f8d227040d066e27586f8832f00d455e418784860b92024c37b012a515a01dc00101423cb2015c001014e4a5a013c11d286d008619593ba80170eac0a4832b27c900063048613001605e4203800106021524183859d282e1bec38f802123f617040249219033640fa010c00b080e29a4000852b0fca0c042a4800b07ae23f453a8435148e18f42828a5880032a0c000835d030d0006000863914b20084015845d11fa07cc0c38a931fa20914024835713950086015845d11fa07cc0058407086a28f446488390076065c2ec400b91fa061c00080210eb618e4541830f0602152400581f880430f6c0c3800b0042009c1f18a8307b200ac3b485bf28aa19040f894750616039c86243d987c62a0c1808549152629d41f18a830602152430486130e3e002c1ed818707ae24cc0d58a5912da28bc8fd885f07de01241ec89ca87c714fc0c343db830e14ac29f8a8287b31abc8d1435781b2527a1a7c84f10690bc62d9872d096a16142ec8871117e21543a487450a120d0417841f98b7e07e2185c00b07ae466c24a91c0851f1714104420d8b7e1d420fcc7570ea20eb477741878002284a0c1c37b0311024e1d0809281df0e8c9174001800223f202ac37f28e50006000837f001618249c78055074608a4a39865080ab061c541820d0c12184c000837f271e1c8401083db24d201541d2825d1d220f0c8f98049083203bc2b28183033617ac2744183800208cc1da800b07ae46948ef9129051e451a077c7df03060c2c4bf405580020084013805501ce03ba0cfc0ad04a902e63ae944c81270c9c9f2403b94d214c453a402b801615d42e383fa80330e9c91c4001830e2a0c304860107ae00ac01080190c26009c01d8001081223f492184370a961544106819f0dea1c7c0f3809300aa18747be8e75009202e40cdca8d13c21bb453440b980160f5c89491c3228e477c41791a481270df42e682d480ab061c9c24001830e2a0c10685f90172024c5178183030e2a0c01d802107b2009c00094a70ea611d42b2808f0aaa097407880e7126606b431d4001817228bc0c38a8300aa129c0798a5d01261a3c0c38a830b12066c45d8783145e0154253800300760004047846f03f24862157c2af271d07e60c38a830b12024c51781830076180430989a712420de40c481ad020a25641d285c523e6121c2aa405580aa28ba0f9c5ad081d066e39e884506f2244205cc093145e061c541820d007600641ec8027017211cc23a859f0d1e066c4838901119e23bc47985ad108a129c923928e8127024c0cdc1870c322a0a049c03b145e0f6479c8435030e2a0c02a84a711dd01561eb84cd0d96018201dc187150600ec2f18055012645c41eb91930076425c2088a2e8127183c30086a480ab1a3c01d81871506002c368875b0126060c2978a8d148e26bc0cd886c807700ec33e898c8077002c3078601172d00060c38a830002061c541805503060d3c2b983570ad61cbc1ec84710d1e00ec4ce8a3114660f8c51383790b121cf445888bf048a26dc0f9861b0fc907ce02a818306ae0d3c2b583d908e2239c01dc03b11d9024e512899d0d2a28c202ac3d701263f3402a81f903e5024e02a81871506024c25381f387b215ac238834f06ae0f5c1e183c90d9643b42b983570fbd024e02a834f0ae60d5c0c38a8311de10d449083c3035a1f7c4ac4055830e2a0c000c60f0c021a9400583d703e6132c02a89a3012600041218f6b090a3dea000c0010ae615ac00583d707b20f6c79b84851e49024e000800504863dba02ac00107ae12940028fa51f9a3dbc12181f91cd6015404944cb94ba28e434a89a683e7002c1eb8fd7204e3fcc24285e3033e26120c3c76f0042009c47e818727263a3c28c418783e61804005859b0c1e061a20ac415085e41c20f9ca590bca16f42d381f3060214bc005846d0c12184c2a785530e3e24cc2ef804909962a4a2efc32f2521132e396817300160f5c2ef8a6d14f228c42c884ca8bbf1cb40b9800b07ae165c5348a2f14ea132e1f784b52332468c284847f10b107ce005860f0c0223f49e58435030f1a94368404993ea2a4c3858a748017183c304800b1506061c18381f30ede0122230d227289907ce546800b1506061c23083070c9607ca230c00b15060c042a98a2e83e707cc0058a830602153c0c394170aa61bec5238a6913c218f41ee86ed22e907ce0058a83030e07cc26586c70bbd061e0058a830d4e0f64230859b03e611cc34786a31c7e000c0c386370c86191c327864b108a22c445f8a9328ce25b2327ca19035625ca325c64b061e287a325c75f1425191e321846100162a0c0f986a307b2166c2398e3f0d1e) (q (ReplayFast.packedGroup 6 0x101a0c3c00d07f505e600683e2823300341ed4073801a0f62037c00d0231014e00683d6806f00340c6402f801a0c3a016c00d005900a62cd85e10ae210ca00fc7530aee498a00bc18f03220d1c007c5650349003600688f9002e003c325801f0c8d005e00b85c9001a262c00780290c0618544c586fb002e0b4c37b85c9001e18840e181c121e6445c8339149006a014c037864f0f12047c93d802e80531dcc3b84025873a47f200fca0f051a271a00bc00d13161bec53f859d002e0d1c8f18f1f02ca4cb200bc5c10386070496d87df042d0036006898b0df6182c30181c30c2a070400b82d30dee00942d08193023e1f341a38f1f0662086439286c9003e1d62012c98b0df6003400b8769001e1c144c586fb001a005c169864f0c06185437b87690d22003c0e181c104321b243658fb3004a43c48a19065227244c401a845b00e500960e181c10c8e0094892910f215a065c8ea402590520a3440f4017802e064c1a386030c2a0b4c37b87cd023e168430581c30382085c19887250eaa007e2b784f0802f0b4c32786030c2a1bdc00781c30382005c310818b0431005e3978179002e007c0148615004a16742df94550ac612242a487ca801b262c78f860313161bec0c3861505a61bdc00786b10c22070c0e281c1066200dc382819f0432062c32789ad0f9a05c4352800d104a28520c5c1c3038244ac88991492162191c01a8abd0cbe478436291da806f262c37d81870c06185416986f7001e1ac430881c3038208d4327912b2226191c119865f23b61a94227918d238a00dc858418793163c7c4c586fb001e182c30181c3003e18540e083370ee21bdc2ce82350c9e062c8f1816502be086433e86c90d961f948938f87080a077411f918b230e43ec88e8187226108d62ce854f023e4eb4276418b91f2003c19b864f070e0d1c30a86030dee0c643ad81c3038203cc3208219015e1b240c58d53138e277453289ad15120a341e3418b9296286c0ba872d070a274450a899506ce184430181c10d4a27f4414944d2286443c4588241046a1e8485e82b10316435a417c0af01e520b62ce91268ee7182c30a83b30b8e0fdc90087250ee61d52390c54f00a11bee00786fb141d190641683930c821c843258902905b237c50d839f073a252c32589b49053285434a89fc904f0e140484825950a06bc4b7481f928606bc4e1424d86f2513434a824c8d631ac4507481b8b12496c18447d985361e5a31bc5c10d321742169c38505a5188631b8621140d1a2636986890da90ace15981a48faf0b44121882c89b7164408584da88cf1a542334519834606842b2851885970b2c9de435f82fa0f5c1af47d382160c023e3cc7116d206ac60141c78b86071a274c53109d101262ca804881cb010407241dd884e07720f1c42103c5071e0a88ea280b3071c02c47b586fe392a30dc3b10c350d8631892f084e316ec772424986a60d8211dc2490475092e1bb824a84df09c413747958b663e42163c121058d1e461bd8dec87ff171c1ff4409866e211a1b0c36108111e1e2e185eb0ea91dd62c48ca08bc74cdc2f1936e8d671e4ca424647838207144d688f9033e191c35987748c8f26b447c81c1038a067c3238775801e283a3b9c60b038618540e08f1f0ee20cc410c85c70e4a1d46364875885a70cdc169419f870e067a3a2c55325b51cce14d8342806f18b401b47298aa6179a15ec31b05360af2348c1c3038a1a42390c393071e273a382c8d111ee06bc46f469187621a4237ec75d03c91bee32386b3925e06c453f46b18d622a3a323c6fb0c8e15242de860b0c2a1acc8fd814b0e42149c2b392da8d671acc49746fb925e191c1fb86b28c8f24bc0d589690c8e182c30a91fb0e4a1bc63b480ec8d6f17040d24647925e191c8fd86b3835625a2169c1c703820b4a323ca8f0d62191c53881e513e1191e358892f0356191c4b446b18ebe2a22323c8c311662a2432386ab8b32153c96d4647925e180c30a86f511f2481432381c1038a211434791f10b82005c01286ab068e069435892db0b363c72358c1610fbe0b62355d2050c8e07040e386ab05aa1a6a355c017004a21143478f5b1e391a6e2cd92da8d3316fca3e42d385a6049445746978a8e179a349c12d0a151a4635e82848c97070c0e283af0c951a162d6874a8c43188453f402f805e4332338c5750d9203b2336c8b104c722fc3d082630e9519ae35780c923ed199e11192a68ccb1ed443a400d8c2a182c3908a430d2a003454789f10e1629c232fd1490486444a327ca890c8f191c4ee400f801e262a325c0d90505191e3768a64801f070c0e0800e8c8704b4738464187220e4c4ba463d8c7a19048698423219d1906208841721a118f682390450816412217ac5230a4a1c0409682f48c7716bc2dd85b91c2d18e61a3830c8c6f283c310c763151115ce38b85728c371af43ac426b8cae441a129c26b1eb2077412990708177006c00880ba8c13006c008860885af0a7c19582d68c331cac2c787ee8c2f17042664613875e03640d0460f851a4a92304c5c1086a03540d146018c62493a2fcd42d1011178e0688000859f0e042ce82cf0bc6478a2f5c7170e220c3a23ec72d08fa12143f788c30e89178e1ad853f04cd17362df876d074e1d522b9c5c30ea1158e2ce8d5480b31954370830e806f00dc211805880e7) (ReplayFast.packedGroup 6 0x158c3b984cb07aa0f4448b89090a661a4c1ad48838c8217942b183cf07a6118c2328695011e0bbc4878e8f121121663c3864f0c8217942b183cf07a6207c418846308ca1a3c34a808f05de243c1bf939d1d19211e2b183cf07a6292449a82ef047e023c4b8846502ea207c41840758a5e14cc03a4277844609da414c64110511e1e3b9858f1515193e39685630ee600a432789270f0e211c2c78a76908f00a42b1823f12be05d42ce935f020a19043b983cf07aa0f4c431884f09b220a629785e68c9f1cb432085e50ac61dcc01483d107a605cc2c8864f086a20f45298499092e031435386af13820e8c93990d88c9f00a432745e58ee617942c785910b1a158c49a8a4905de02bc47f45e58bca19063b785628bcb132c51685630c82517c54886410bca17042d385e70a5e158c3b983cf07aa0f4c39688470cbe24c40b988630d62156442787010e1604b426c89f30216216232fc5630ee60f3c1ea83d126be0e0408282c509b2212c42a881f0a1205d438589488c83179c297865f0b3a166c32085e70a5e158c41488830b62128c5278a490b9a221639587010d61220e2cd8a370b3a158c3b9891f14be296c1d38291079226941be946113ad20a60148a3f0946294a32fc59d0b361904014865f0b66193a32fc829025a24c43b983d5079e0f4c3968863109e136408588470d621c042b180290cbe216604989de908f00a4539482980521bcc539464182e6246c2518640904b1a9c38087ca903f0f541e9872d0b662022403c5cd0e0211b43538a570f970f541e883d30b62125ca4c85088d630f541e886b08f1309945334787805216cc2dd8927047e257a3b9c56314ce153c30546f38e5a16cc2ac434f8b1a11941a784d8805315240144697879e0f4c2c9941b289913863b685e6805300a4270464182e6247a310c5bd2871158e0148a108ab30f541e8862087ff4dbc08683fe879b52642504051823213aa014c02915220144a2a8a44805323ec0288a4507aa00a429783cd07d202440828a8b070a1d7c4ef82e50c810f36014852f0e5a0f3c1ea83d107a624c40b985490c8229cc2c885b310c6213c3bf84d909ae142c284810502161b9409687010e16277c4f9829f06563e02014c8fb00a229142cd92db12d600a42ac43bd879a142a028c051077a47aa233c7690ac5103e3b4930323ba1a5a028c051081e2a4437994851076023c54584cb079e1d7c3b989511282119c25189568ee7164c39684cb079e0f541e981750b76201c40588bb106e5134232899b09462692028c5c1081e0ef40284705a93a052c99484b70927149433082dc881f124c2078a6f14d61d7c2c987050b3a248c0b988f110be26fc52886478e5a0f541e986468e0b0ef496d440f89260ef496d858d0ace124c20785c124020ef42658a9111f61c1432f4759879e0f54184871b8dda4aba207c49314ce23ec2658a91145a0e4c42f83d30df62724a4e8a8b018a295c3af84a3081d1c1615a92fd02964c0429244938926299c26586f30b3a449c3f286fb8a6629ca379c55912d5124e533858d15221cb41e783d507a625ac0ba85bb1012212c45884d9020a15642ce8a8b0ebe0c2424989de8d231cd426b43bd8d222a4440e89310ed2132c1e783d10df64ce4379816322d60ef48a646fb835625aa379c26d0de11ac621a92ee8d2f1ae410646918a921cb429783cf07aa0f4c53985b30a9e299c2c6865f23f625ac0ba81ab101224c4425941709ae277c3768a8a8cbf29cc2d987410e5a0f3c1ea83d107a61c8c4f9870b0a12215c7df87ee8c9f16dc529464ba77e1362320c54f14cd17ae39683d507a616cc87781e48997132c2e7c55323d5132e52b88fb0b9e170410486ff0bd6132c1e783d507a62a2c54889c914ce1d7c2db82450b1e230c42688b30c320c240b989df0c8224c41c2852f0b3a51248f143f9853e0cac1fc464192d64cb449845eb942217ac297860b8ede179a2f5c60b0b9e28441ad812d0bd619043b786968c8f09142db90ee8c831cb40b983d507a22a2c52b8a730b2e16dc310c43510ae142a305ca110c162a422f5c5eb14211856a2686950c2322e441b846a8c171db43944609909a1362301c76f1d1917ae265896b047e24c22f1c5c10b3a17922e7c4cb12d515de1ea83d10e16144a265c553099613862f3876f1421132e2a985e709961da427044cb8eb62a2c395855302ea0f541e984cb101222c444086e50aee299c18489df282e15622bbc0510ade353c2acc1ab126114fe38d852889c316e42dd8a5e89bb112c08c44cb9516165c2c9858f1262291420c8a66891743a4431448989ba1564270448797fe121c3b187611c71121e5ff8dd70eba376222ec5a100de13c221ac3d307aa1fba20cc551023e141c00f84b900e619d421f440f8d5e25ea203c06711690fee015937701190f8e088802a87b735c471186ed1c690f662d685af18890f5e0a4949f02ce034406a8118878f0e1c0ca435f8536472a0e8c2b90de60742006c00d06bd0c3e006878685a700342f142cf801a14fa15ac00d0c110ac600684ca848300342f5423f801a0b3a015c00d005500ee006803a800300340004237801a122a11ac00d056907760068486838b00342e741c3801a117208bc00d022d055e00681568383003421a41a7801a10620cfc00d081d065e00681a6831b003411b418b801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ac0ba85cc87770f541e9858f277e05661e783d50b1e1362093c09312622a2c0938a7282ab16ac1dd41279522099c09381af09d22842093c26712d623ec39583cf267205640aa936f0056034437d83c514ce295c2d58519020a049c2e6855793be1be43768fb68a3316247e3818f14220e143b1875913bd143e2d085891dd60644047861489d30e9c3b59258868351341468738812724c447d85e50052024c132883b032652141a48347014e0274127834109d229242c38a8689d300a42c4859314810d060478029079e0f541e98341150e29044b189ab0e5605d42da8695101220c42354341811e0f541e985a9068205d4545872b035e2024418865e88db050c0a6802a86831ac44b8424f8fa21bec0e081a0812717940498029049e160c2ab855d1dea48343498a86849f00a41e783d507a2143c082811b0222093c4b88a8714d61bec3b984d926de27dc4258a9510aa1c2c778424f8a1e044408d8105079e0f541e9872b06821364425885110a6215441b878509d2023c056824f12a611b44a0424f815a027404780290df607049ae86b10cbe093c52044e9823a044408d8105005213a44b189db0ee6132c32086ed13de057c3ad82bd10062822274c11102360f44274812d12d6132e37d8518868300a4531895b0df61dcc9b789ed099629bc38583408a1f00a41ea83d10a1e298c535895b147616a42ac8fc7031e005c5018387025a1d8c4d4850b248a51322acc0a7013a122c358450f8052143c5438a4112c61564053809d049e122c504455980520f3c1ea9465031e276c1c386ed135612ae26b92ad05f9093e01483cf07a6023c053809d015a07044d586130d2a271423584ab049d143e1e785590f0e25c45248a170f3a023c053809d0382184c99c89cd14b62a5428786f28f3b0f441e98191031e005c2b28347025a47e40628a5b094a01a23c3c5a907aa0f443589465031e0e1c3c388570a1604b400b894d128a1d8c3204787879e0f5442688b309ae1bb44ea89d313221d8ca2646b18e5616a404780a7013a02b430a81c10c264ce435889ff149e26844dd8a370ec60d0411186af051a1c2c0128ec913d51ac61e786b1132e263c4d289b10ec61bce435910504891ac61e783d30d2a11ac41b88b9289a02e43b18a1c8c2b0f3c1e9894d1282254c3b186148ab33f1c053809d12d6122e0e0800e8127179454585b502ea00a41e783d507a61cac245920d28ca06142c1808f10121ac42ac883111621c0409681350126197c0d789ab08da290232fc3cf07a6265c23689fe8127024c1f089eb0f3a264a245c72b0b6a05d43498ef50cbe156409a86f30916277a379d47113d91a4e0148a630916276a2f2c0290b4623ec0b89243015e48341f48ec502220d3c3498963150e179453189db02ea122a349c1050d262a2c4a687630de50d3e0ca83470df606842958147069e070237dc0d50df51dcea4f85630df7034401646f387aa256c17289448d2716a432f81af142d197e0ba81af1406122c4e9464f90020682325c3af033e0682320c58f0eb1179601485b114a9122e39583cf07aa0f4c2c786ed091517361e783d507a61614325457783824ce20a9c563075616840d091f902a615c401583fb0789158e06a9492868316a41ea83d11de21ac43bf834126d1143e3b187611529132e535875d14dd126e548875d151511b634a846a878b01bc991434f8ae20fea007c3a5001e4d7a177c585079e0f547e38971020a1d7426c90f50bb10b16252895684cf00a45404075825a4ce2014c563005201d413382c514f620ac49342c59052099c03a85e50ac61dcc162893b0b3a0bbc9af8381011e04141a78a4f012224121a7c3cf07aa0f4c1a742c590521794403856284cf1dcc01484cb04ce28a437d826700ea00a453d83c50ee616441e783d50c120b121e2c5630ee600a40858d2513b10b1616282670052158c03a8a7b08da1a9c2f2883d14a60f441e9849b0b7203149b7895e858b099c014856300ea29ec53b846d0d4e05cc2f2877307aa0f441e98619107a125c52942678ac601d413383c50a1e16d42bb813513f20e8409687730b2205cc320832f058a0d2454a8885062115de3b9859102e615643958a948a1f16d43b9859102e6158c1e783d507a2173438085090d62215c395884d09b2349408589e2878b1dcc26585331459099e2658a2d0ee601d42f285630a660f1403a85e50ac61dcc1e883d304ce0d6c062812d00d2297c2b18267018a1dcc1e885e507a60d6c09680690b220f3c1ea85cd0e02143c42b884d09b2042c69289d6878b25dc23685cd0d4e1c043e5895680eb158c3b983cf07aa1cb432785b300ea05cc2c8881f1096197c2bb85330de61ac426c84d7025a1c2c082810b0dca0d6c4a483c5128915de2d9872d086a215c2b184cb12a20d6c096857723f6279a32fc4cb03321f9403a864f0ee616440b9881f1096158c1e783d50a661bcc26c812d020a042c0b3833513bd01d649886930b361e1c32785b30c82158c3b984cb047e01d44a885330cbd01d62b186930b364d7c08286410f0e193c3b984cb079e0f540ba881f109601d426c46938f0e193c2d986410bca158c3b984cb108e1a4c511891b0a66167411f865e8d271e1c32785b30ac61dcc26583cf07aa21640ba8883106220d442a884f0d26167411f935f12a2041429984d88d27) (ReplayFast.packedGroup 6 0x40425f465f875e08a41c385eb0566192c0cf81c112c247e2159c14102220aca327c7df0795191e2a994388c8309147074615868e1e4a232c3dd08c917a62f48d6a8c23062c720921e8bdf19eca5745eb870e3b5a2bfc57f2169122e051848a8bd31bb470f45e58ed64fea289c5130aad174608d80b31f8d15fe449857e8b971d7c718407797d609145ea4019803201da2bfc01910c9155e00c88668a33006443d451380321dea287c0190ef1141e8f68244893708549ec40978d1e000c317837f0f6a08a42f480ef0d3a084c32c85f3005e1cc404b44358b1e1bb439f43d5833e37121e9c5ab17a90206199808087a317bc24a43cf8eba38c21e6c5ab1c250eee3ae8e2e85f71a54a26879907c90b4e35784a523b1099e1d0832d284d093e2cd813a846b1dac75c407580563b42038c661046900a6062949c803300a413381b1035a28444b588fb04ba29cc52b801915224ce49b7812d018a1dac03a4019803200a4133858b02e617ac32389f306ae272200cc2fb049e1d6c03886b50f7a00642e187270c0901c612782fb074e295c169875b04ce00a418781ad0baa175c0388a7712e203b441280c280e30bec1338a570b561cac539807112d50bee24d826685a71d6c01482670b1605cc1ea83d107a60b4c52b85ab15161cac3ae880b15221e0424b81ad0d4e030c4b542d394ae099c25284a7148a1a7c3ad8a2d051f19e436a424f9422099c0d8802880e300a40b982670b1610d442b875b01da1c041ea83d100e108d69309289032f019c03f41598f02128203ac5b107aa0f441e980ed01861c0435383cd0a2501c603a8512805300a40388a80824f3b1405280b50382193a038c0711261045e1fe8436816b029405a802c8127064c1a3949680e32a2c11a85890e56024c1ea83d30b9601c409388b1101205d40cb811702b214c4287828f069e0fdc48241978b120f4c1ea872b0126172c11a8127116220240ba8071098217941fa81710a1e14d428341278baa162409382650326047c1b3873b0dca1f340cb8a050afe14d44fd4197824e047c2c485d503260d9c39d86e50f9a130403881af0bca05c42bf824e824f01c42ea8519035e045c95c81590612049c4f2415992b60d3c47841278a620c244ec83f71289045e527895314760fdc2988a3e80e3172c2ea85d305f6162408b872b0a5e0f3c1ea83d3024e023c2328831106e2024038873b0dca495c54883cf02ea056408e920d1dd2159426789a912b6028c0c283b3032e17420acc15914cd049e2e585d50ba60bec2c48117290a51943088159290a26a41c38291031e280c08d81af024e256c1dd83b305a50bee2c481170e560f3c1ea83d3116222e4404883702ea1194047948528ca18442ab82fb12b5155e1e785568c2329bc4f289b1070e514c30842fb8766525c17d4611879e0f5437683090ab34ab426f451985f62a441fb85190b5e25aa28cca1107ee299c2c4872b079e0f541e9896b148a05d42d192b910124d7c4ef884b0a31093e47a853511c908d60498235049d0bee539853114cd093e53982fb0a621d742e987890ab206bc2f28117049e0eec9be89a8849f20ec0c9948511ae093c4a045e59476254c47585cd83265214127c349068e029c04e824e8ab3280c4ff883b022e265a17dca730a6a14c417d85078776239413281931d8a521428388e1068e02942b784bb035e00b449488d285f7490c057834f05f606bca428a02869f0fa405785a3069d0beea4282fa8a1f162439583d507a622c4404817512be143c05788f48a33041437684de8a1f168c9aa88f5069f3b14088834e877723d429888f085f7257c298895a846b1d742d685890e560f541e9823504ca064c41d94850f9a0d1c1b3808f0dca525c39d88b1101205d430a80af11a508d63ae85ad012614bc53382350296525ca4e8017068e0e2c1d782fb0a1e019c0708085032a159c1dd92fc8a1f1d742d6852907771c043a488c311660c2446d42fb829604740b442358b5a162439583cf07aa0f4c17d82352572519404788d302ea20242e9883108ca23aa17dc52f05de08d6147875d0b5a162439583d507a6202411a42ef823a0a84a32802b058b053c0b4428f82ea25aa11ac8b102b30c244ef4127835e23c44ad8017802e527408d81110df5045e34a86968127024c498812704ce2a2c53988fb02b2045a0f9c38726cd045e1f485890eba16b439683d507a6005c08b8175035e202445881f306ce0e1c1c0873d132e1a544ff41f38eba005c08b858907a60f542d6872d02ea202443885d911620fa40c780ad148a02e425289a4822f0fa42c4875d03e6063c04780ad022e18520f9c3e907020e1428789450c82256a00bc14b292e527400b8351068e03548f18bf5005505663ae85ad0e821cb40ac8105046a0fd40f9423580520f3c1dd87711f8907ce50181af023604444ad86fb2939056608285ad0e5a045c0cc83f50a31045e2c483cf07a6490c08b8fc7011e02b40538158822f490c2c483cf07a6045c0478045015a056604e823512a6250434a86110171045e08292430eba49042b285a103e6254c51d83a505f60a3c0ac892901a2045a0f9d2410b4216b40f9895b058a0bba0f9c5a10aca04143ae83d3294a0e9417d828f12520314068811702b227b452889bf07321abc252897a82b319040ac89d7136607cc425451994ce)) (q (ReplayFast.packedGroup 6 0x1cb411186af01921e5c1768278855b1abc156491da93e05242b1832b12391e561b882230f2924d606994a88c730d2431c42a5854a04549fb493386ae34e2498c28d18b524be01d8474925722ac46146818aa21a02075c0d90c26051c0a0803b01d511e6a2d8478924f521c1158112855b0ab48ff8458924b124ca4e492388861abc4894921888616323cac6af0f29247e08c8168923b034448dc11302cd227619883d689974804a4f85a71139073605686fb0996051c0e64919870e17ac056818f01d6044446c41918236064248bd465023a2456236816692271cb425a90ef055921e61c9887892230a6c18d8342921f184c06c890b8282051c02980ea8a1f0f6ca3b41218a1e4a62089c113024200b2483c1130059140648380f2894314042504909820a4622483cf7f010a039a3ecc77f0a211bc6111828d2929146e378851b23d5139e34a84e7289916ee111828d0b761f62449c8e92899139e27388b88b1b16c4a4044658b1a110c25184648fb31abc064802485db0bb413844598b62110c25184588f630314078431582e621d425a83148cbb1dbc747462b9c8a1eb2143c287260505661f6815887e745bc8d4842721290fc616e80f0850f141432e926d050d0f161ba87d883a3356c3b18d46831b224c6da4039807218ac0e8415787e20fcc28941539afe0fbc6bd406f8ac6054c068818d078a01bc1a480a70056055c9fb43cf916250bc45b43bb879e0eea228c7ad0f62114440443bb877638ca194c32928610f4632d83d088a3213c22847998f322bea482c5d910e222fc47b8b8e920722fc47549019e82360a47fc4a5064123f6252870b05e123ee0f288f7170123e62528b8891ef09145eb48f5894a48c2479cdbf289a331a478c7710da523be43888ed917e346c6ec82451b7923ae0f28c1a91cf09146c848e58d5e2f5a1e6c5a90799238e60586af1865076e0ed821e91c316ac2d68dc091a7234c3b18bf291bf1aec66948dd9ee22c8a46dc86d188521ee35d887a91b3034c06b802c91af0f74a0148d59aea513465b48d3977e1d745e0480f82aa30ca234c5871072203c23448d1818a09c2467c5371035230677e87e4916b12942ec8871117e091462248af844640b2455c39d0e5a3b7a2abc8230aad22a63b59292914b34f4a268cae91472d34a268aec914316ac2d68c36913f0dec1ba8b5090f719d4369435d810a26f20e6c35d039918de4488dbc85a70e7416940978d96025a03ac01500e914561d9863680bb010428a401980ba0062187c76b061d1936252887a88630da421840e58c52039217ac39905e911f62db847c84771cac11d426f8e5a09ba178c53105e1006632680188af715f42bd489d818a009244dc38f0722302a44cc4a51865224e3b18e0291231d8c70c428b851636bc2538da2851712a4145488f894a36d2446c5c9090d19961118664911716b470d460f86d6183a1a0c36f068119961bb817305361992190c32104892226596869515c905e60bc8b18910f3c442188cb0910b19f443346b587321ad2441cb0f0d5e2bba35ac39d15dd0c3e35a830e90ff328c3ae8ca090f716ac98b402f8cf600ba423c339108d0c3e1d3830e90cf0ce410e4865823205ba29fc1510a7d21661ac810306b9214e2e1887e90a317fc9164847866a3992330c6611d0520d6364821c905308647e09268904b066c276417d9cd2096a07ec17d01f91a2636986890d85073601681cd01190f1e11583c6903f2c843b18b4888630dd41b98bbe884b10c421290729017170c9fd44b18ace12c2403cbc50a6e2f8224cc5ab0886129424c480386122fba3e6cb39094e2ca23e5caa5094e2aa212ac25518851ef62c4858b177d1ed62c585851771124e0a585c509264bf228dc51b26711a2e59d84a51665022e345808b08991e766a68dd70dda371a3ccc24516711e26047886a8f0f2cbc2528b368f0b2c74591830915fd1de65828309167d1d4e59f8b490dda2c1218bc29f062d1ac63578d1a883b52340f1841d22b91a761c9839d1a091a5e936810d245d187e0a78752839b028c0e64611958e06b455640278ef206b40138aac83d3053c9d340278d620e1c01381e90eb64e4c34e889f0c222c9212acc390dda30420f4cb490d620e1c013861116961ac434b9463070e064c0138b3f158e07a44588309160907a630f838728e6518c1d185eb045222fca3386a70ca217ec0f48e4104a91dee0d78b208ef3009c563475989524a3a308c2290b860ec435e861b0e221c5c3084753828a00b2358c6b10d2e0a4439ccb4b0eba2d22379cc450eba310a358c6970ba21ac434b8265167e2bec34b82910de51cc659a84a516791bce5a58b0516922ce40fcc1f906111b7e1cd80c905a51ac608e833505425194051802d029e059a34ec0270cf11a5e0138693964219e60d78ac68cdb16ac252881a82f3129458d40b3848a2c6a013c5c50cf20e1c01383af045247e40d280db02f202cc763818e804f097401343c7814602342b483c6804f2b641fb8b4b0cf20fdc2e488a9292e0e2c1a88093294a009c19b877116261be42d6872d16422bec59f8b0516920da414d874d0dda0c24820866c804f22a4013877116261be45908b3f160a2d2418d8eba804f0e1c013467984ba137659084bf83622ab200fc4750ea6007c7b684dc839b02cc01641cb8396073428941018dbe) (q (ReplayFast.packedGroup 6 0xbbc0c2854b0fca12a49478873106622cc23288f292db00944b5896d12c6256c01281b118862d5c1c2811d031e30b44b78971815a009a4b7c385023a063c04784e7180d25b60128c2485db05d412288c3118e23243f187bf05d9258e4b18025104e3ca24b5cc250ec6310a4b1c02512c630924b4c5890b162d624b1c1b1104e2d5a4b0c8c30489209e41392b91531257e612895d835a2ef24adcd0308c300942308c0b035a2e3c57d87b5895e0cd408e87b5126f059c46ac53901e11f663ad83e08f6b0cd408e8fc70ebb059c04e80a70c3d17462a5816e88c3009460581af1a350bc6089816e840b346c3b18d3c83e70cbc0a4938f1cea22741a4820480f32314385877f05e1009601280791a0628d468d407983e601e40128d4d0ed62174632425987de1f62115c6071ca107ce03c822b0ba201e40128259280a07340f9863f18c907ce6a88d47172a23846a4858703e6129422182450d5e1d746a541d19186231c0e894aa84b301e412c8d771ac2091446188b306ef23546ac427588c2091212cc27500f235dc03c8cb700f217449218b9f1ac2091446187af0b160ddc632833901e203cc068808f0156070412c478b81aa03c23aec8c3118e52ac19081d18f0207420f9d49d03e635222e8c07916090f1e2e883c703824d7213ac079004a3532115cd770eba35d20d9c379196d01e60128079076606cc8f9822a846301c49ba857484572474371822a81134dbc2e383b3046202248f2857484574ce49b780d103823b3463841b380f206cc1d991f2836700945904079804a256c51a80791bb1028e6e685351b5101e62e48487123a24dc48087231b7a091446188b300f2028c25284a703660a2c79a8c6a8367174c0e185c90ee247442a8895f1b562114634868f066e09d407840a3923a24dc39189010b921dc48e34079848a23143bf85ad03862fdc3da895d094a01e46d98db1176a24041784079894e16b40e187b5048a2fdc46387e3118a1dfc357839d033208ac03c8dcd12020bc46d38cc9044631b419b867d014603c203cc245118a1dfc5d18bbb177206cc7a084b50f8611f43c580791d0124de49b949706a20d1c2048c7092bf2edc2538bb292bb16b41908dbc85e3162c0b984b50a6211f4178495b804a28d4590447d88fa1422005c701001624024acc4a70a6a17624abc53117c1255629885351b4d254e3858bac8ec30de45bd40a38146087227bc70b162509de22194ab03a313dc24b40a3818a07b413c40258146009468140a3814600943b0936f018a0e3c1da81b112a625543ad876301861a9c0e88b9f039a358c65c85ab094a110c13b495583624ce40a083b30b8e24a41fb89551ac22e7c6b581cd005635d465b948502aa14c46b249559ab2254e1a78b9e92a30e242154761804a1d844a88025014606c46b08953048a230c5cf8d591166073446a495392a616ac5d08d5d1ade35e40e684a5197621b41a0852f0a620c646b4811f02dd254e00b949d17422e640f9c0c505a507360f982e30bd604442b481cc92a3028c1a7802512a109de146827692a306c45cf47618ec235da012c0250146070c0d88b8e929f12942ec46a38b5a16ac5ed4025814600943518763038606c45f746a38b8e0ecc3519339125225360a088d380a603ca351c5c70766070c9b7892901a2044c27d81b117de2f5c5bd8bcd0682055418c945089f74ce40a083b30b8e24a417cc03b01e5077e1b5828d16c100961da85c9090e009405181b103862fc42d681c3076a172411581df09ca1dc45eb8bcd17ce091435784a508860b4c46388c9018a1e0441c949f092e176439184fb238d077e1c18937292e02a40ef82f880ef23ec03b422b81620e0c351822a804b028c1da81b1004a1d840e188d2804b06c40e1802517e109d606880d5022611d401d814102cd00960e181b1004a2dea137c07708c22f22012c223051a06c42d681c31e220e3c1da85c9129a1dc45f38bd7048a1abc46388cb099600943f18817175a1c8c13a92a50e16410c137494d83865274062949517ad070e9069465014e02740e140a381462bea4a3c7631ae9028e0518b04897f33ac29b8cd481470ed440f84bf128e4ae4a32920d0bd6028c2b281c11832068c0628b3916620b4c5a54947876a207c95c9465011e251a4a5c28d15cd252634692e8928f2d2457484e7166125163b18bee8f571c2c0f287ab0271250e0aa8af6897b4ae425e94648aff1a0c2bf442b82f61cbc1d980c301da4dbc215933885ef1c2c17b483583f62174a39834b106921962a28864906b0ce41d188350509250606980f08d5b165c3958371012a1ab4a2688b111761e843c194588ee7059c088811b0ee51c4e38c8713122b01cc23a485987364f023a7d485023e2452028c59f00a11b3615882a500751ab634a80951a3e5132354c6a90d5a146229dc76b0d7a3e6c1d883cb0e9e0d2c9fa853b05090d861b092f10c6a1b3223cd2fb08f10576212885882070d240814015802a00440ae493f87120d92215c0891db11096215842507e510ae20f842b085a41da42ccf8b2125004e0098a0a861b0d4c1ac83310619045e2a5811684b3062408281668457096412d81df06a608ac0e081a5034215bc06a811310b124f64de8312927705340a18052926f527415086fa838707042b38565034a068c1a880d50df6070c08142ed873e) (ReplayFast.packedGroup 6 0xcbc0a4938f0aca15c41a480cd240e03cc2aa80ab0cfa3b6c10f430197e201dc46188b3100507f60758b8e824313ec0758025024206c468d800b03fa0c046648db91b96372412288c311661e747c14301a94a06c4085830107a636fc1778dba87a7091446187af06b90c066ed8dcf05df14c418041fd836205cc01281fd1b72372c177896083fb009421881b102e6199c1e981fd03f2331a1e9c3d30049199e6ed8d8519a21cac18483950536199a090c0eb004a04845dc8bbf176e2e0c18488b109f622fc1228bc0824303ac01281210f1e2e3c3de8bd316ee2f943578223051a132a3dec78f17e21dec0fe81f916e91dee111828d11ca132a090c0eb004a13ec0908b8f0ef609145e98bd916ea2e9c3dac28d0e991dee465877b102e2ddc3068ba88ef7230c46588b3102e0c240fe8baf0c1b0c6c30744bd8a62206a1e9cdbd02e6091446188ab1b050f0645588a680f301e40f2435da6962182177ccc911563602139d28d0bb107be2d483d283bf204445f88f682ef2d741468b5a824300941b48d0d17b62dfc49c8bb11722088c14d831b051a0f0440888130fc21f6c07880f3018a035472a808f007609cc0ef80f503de00d4090844702ed002e0058583241a3e8c0058583241a161c2c58bcd05560bbc012800b0b0648342c5858906ba12f43de837d066a4e3c4be44bd8016160c9068f1a86bb06bc5ac42ef8016160c906858b28c62ef4005946301d6160c9068199835e2f3a005c2ab0332009430e800a85032fa40f28bf283fb2df40d88cce833306640fe813f00160a0429782ef1e790a063bd81fd25720a02178c4a9094e30a2140c199188630b40cc880e83fb06641ae8bce834f00547bf92710181002e155800b070a04fc08e920d28ca159417887b5004a0ebca4b920123f208dc18b85ed008e07f49278281034e0b6a178c00b241a159495c813f06ba0aac3da8025075e525c9008b450e460bc43ef8efb0b921dc48e891b109ee1cc2178c00b027e0aac3da8025257251949068565075e47e497481fd292e172405e811d070a2f2c25e82f11dee4c4c2aa92610c1a10e20fec33710fa21dc0ed867b2625002e1ae81fd00151e36226878c83fb0aac54c80250f1e0ebca4b82370d7a15d454d88771d9a07f493c400b85560d7454c8025110a0d7454d835d0b921dc454c82ab004a0ebca4b8b45104e002c391833722b6452c1dc8b20910b0a7ca4f832b0402052406d891a904f2ac40d88b248017002c0d8895286bb28d41ae446183ca2ea21aec19918064c441be83350f6a4e3ca31897d055611840cc895d0fca2214079835d01e11ed60cc8ac68ef7301c0ccc1af0ef61ed409f819911e62c844b7882712c636d40aa8dbc92ef3cbc368496f8a5e25ba4b1c1af0ef63332479c77b035e375a3dacf290ef74c443da88f30ef6258c09f81af1bae371c48b8199104e06bc6668d8312ea36d46e68dbd05de14bc0aa49638f6a06bc6ec48f39e521ed64bb81990b9223cc3da82ab0b9223cc1bc846125720cd409f837d12c651c458989750cd62cda4b1c1ad12c62cd24bcc0c512c925de1be81ad03320aac2e4833511e611841bc8aad271e25dc4be8979175125f6155837909ea049449b4979835a2f943358bd292ef0aac1bc81ad17e225d45d648f3866a23cc1e54975826a1eaa098c337053e07ec13d82011d9a00b4069813092e714d45e2497190e221cc45f88b312e2513460a8c2b03ca30ba4b8cc1d188e079461e496f85de2fda48bc32b122d25b64ab8be692d333c42988cea841713cc1058659087923ce71d877090df3d2433f47dd8a96441c21c47d98a6a2ca2178c0db01ba0bc218bc5c70c350176072925100b908f611e88448407080c18b408d845a034c22580a101191ce607880f301ae00ea1e6c5ad0799069e1ac82a3034e0a12140c28110de17ca035c06b04610de64ad802511e60df43798379052247cc5a283bb06a606149048c3b035a2fac5e486df17a90de69888b450f6a12bc1dd8c3b035a2de45f48beb17560de41768bd48de723cc4ad87d9066a4c44379873907c21d6c3ae81ad12d91ce6988873906fa0cd498881ad004e258c36f8aa9023a5194047837d066a4c440d6802712c61b7c396839b02ea2cec3ee8ae492c70e6c0ba8ab115da0474a328223011e25a2379c33512b600944b789630de522861698c448de74c443798971114231146218c39098a30ca4b8c3350eba2d5a4b7c025158d25b65f886df17ad1f7611187dd289925a65a688a30e561f761bc869503911f66479895b004a25a40d687d9179a0cd43ae8b308fb31f6495c9311035a0cd44b687dd0fca258c4038f1b17e209445eb496da5724c441be802715622a74557837915520bb49c78aa08ebb04743ae946492d323cc4ad8025158e30b419a92b926221f743f289630de625a44ae49638a8a480a4aecc451866094429b8c388fbb152c2e880f301e20b3e167816c84a316b42538320839322c445c87a10fba0a640e4825091e723cc012895d035e30ea4aec8f31b9913160b98587094a110c1228321118622cc30c84c5240923ce4b681af12da23cc0d68bbd103e0a8408e94650056053c0b3833718e123ce4b688f3027e2572479c96d0b5e258c01281ad177a0e1408e818f11e636d44b88b21199a0bbc297854b118123ce1c2811d031e023c5918db71b92)))) (q (q (ReplayFast.packedGroup 6 0x14c410484c309b223fc70c86ed0682139c1269041047513666c78df1098b1abc26544c39c0a386c24ec66d1c7111f601484618322009400b834f1a6a14c46938d2d0cda34f2228c28d06d20c6c02d8e29068237e21fdc58507f6091419088c3094a22cc1848cdc87f733fc3368cde85cb0a3418d874d0c1e38cc2838e1084130a34298858506d20c6c02d874d0c1e381c70e88f510290646104861301b215942b88147028200ac1fd819100590abe0058b0480ef01dc47d8b8c837b0cc4a3f40cd865e0aba059c31b175900a6066802901661e3c1728ae708a200940de8173165e2c4457c8223072a1ab45a0445180520b9405981bd036222b458e42e581664ce4096936f018a0fdc01480cd1e7e114401281bd02162d142d48531096a0b94599803d167511460599339025a4dbc06283f70052033479f81bd03622d1445683d38b522c6401e8b1a862b49242ec41df85a62cda059c029167e00a40de80cd1e7e077c059800b0ccd077e05981b10016209c5708aff163216b443a87af10e605e42ec41d180162e7a0decaad00530334014854d07ee06f40e880251bea05cc3c78e2503be25a46988d9303df088c1ca86ac83bf38240aa8cea83a306f401483f7019a2f1c5bb8bd317c625b40aa41bd8052153401283f7019a3cfc0de81d11bf638bca308ce312d219b20e8c54d004a042c99c936f025a03142d48531096a0b940e8803d1c310746012810b0a6212d41728e02837b00a41fb80cd1e7e07bc0de8bc916f22f542528be912da21b20dec1ef267204b49b780c5179a2f5c01ec531094a110c2ec887124a6215424e8819027100a60668029007a06c40de81d103be097470f41df9b62370ca4e82c9018a34541698db883a3372c12e8e20837b00f401480cd1e7e389c6fa81bd0ba6187470481bd0b52110c69882450d5e07420dec1730c3a00940de8ce11a560e7411186ad1c1506f62d484a5064232ac4368d32807b00a40668f3f178e2f940de803d17b906f6a4e82c9018a2e2c1698bd2807b00f45e94079851a016e18d8878807b12944ab85ad064217645c5887106ae22fc2304029819a3cfc02d81b1005209741e6803d00f206f40ef861d1c5e518465684c519c5077e12e8dfa837b09741e68cf31bfa384c43a84a50f5e21cc79d85d880f3002c12e8d6a807b09741e68531096a01e408582e50c3a077c180803d094a386201ecdf10e5a042c25a853105ca0dcc0b984a71a520e7412288c3118a1ebc42694ab037a1dfc43084db09b2111423e86e90dde00f41e943018e5a042c25a853102e61764438887310121ebc426886109b2115469383211be1077e03c810b096a14c4172825d079a077c43985d91c0e129470e41df8f5e381443a8cfc80f31874012402980f2376439685ad03be00a4090d49f294a03146d98d1705a636ea014c00b024205cc1808315198e332c0148ca6862b1a7439688750f5a22fc34286b11afe199468943019b5e35f46628d1104e724ac12241df801604840b982c91b66332c6dd809510ea129422187ad0f661ebc404883710e621ac26185d8824300941648d4a80f33764090800b00f2042c39684b50a6216a40b981df04e6223c6d78cc708a221d2139c5d9064221cc6d78cc70f5e21d20efcd11194e0c546894121801601e439685a90c260d5c09687ab1afa35fc18a8cbc80f316a401283571a9201e46a0405b819a002c0ef812102920cbc9c780f300b6059a090c00b019a3cfc09081df0c3a09741398beb17922e343838bd484e71a8c12e853117e223ec46488390bb20c042ab41df819a3cfc30e81df293e5294062827317d62f245c682d317a909cea4f80c52402169c2988bf10c1a09cc2ab8bd70bcb088c35782d309960a345da455791f22e1a139c5311209077e0668f3f0c3a09cc005812117e22e3c2ab81df174a1c1c5d3455796ea2dcc5bc802980520b4a0efc1df0bca155c383c7b105a518365ba8b7311fe2dba2abc60d176d09ce00581210a6216a413988fb1192232c41c88170bb2155c5ba84a516e5155e1b885e5094a2edc5c48557174d17961b88b87176a2e942abc28d06364a92139cbd116fe2ec45e08bdb17220c6c25282730c1d04865cc802517420b241ab8b9d173623f45c940cd9e36033459f80cd0242155c1fb8b450b524ce40a0812d0f1e4dbc2e381b102e6002c29884b50e0e17943b580250d1a03b4085812b0e020b9477f850d15d62c5457e885705360e5475e470795fe2c8c08582e48aaf04840668557167e02ce0d88173001614c45a294a504ba0b24584882715c22bfc57888ab118602ca2abc0cd167e0484066800b0aae199e12e8b45096a2c1408582e51691155e0d881730016209c3c28ae115fe0db4591872d1162042c17284b5168a52941648b090d3a22bc57843d3a5461c1c2ab428183622c820fec281175d048655680cd89f604840fe83d302e603ac012825d0016172406686671c4e387c6c981e5125633aa333c3cd0862190429886668c8338bc18488b1117e1902333c10b096a0b9470c80791b3d10c679d8e31021612d41728e3887a713ec0758d3104ba0f340758025001617240668d3f1a6a14c408584b507a60b9469743d3821612d403c82e51a1507f609083a503fa0f4c2e393391252050417c43d381d6009412e800b0b9203341808be0819b03ac12e83a52402) (ReplayFast.packedGroup 6 0x2e60058acd08f2433487982b90eea2b4456d8c5307bd01de2d483d5119220e42ec855d0b12082200fc01f00b62ba200fc05b003e01dc5a58b31012a2d2405c8695117220dc1f28b38803f016c0448b4b019a00a402d8aad1692007c5898149065e2ce425381ef1651007e02d802903ca230c45988450d1e007c3e640cd8052016c0448b4b074a167c27a8aad169208d40f28b1302924804152856f167209140668afa846b016c7d185a90052230c46488b3107221142ec868f003e1f62066c64b019a39d4091866304fe13c2104cb1507822bf20f7c55102d9048658784a71615007e2a8801e816b016c5a5408980ee016c1404077955a016e014805b0f1e0a649b780d126720ecc2e38929023201dc3b5817f079603b435c816324f213ba03bc05b0f1e00a42a6800b0b9a4dbc0689339038202241d985c712521cbc0bd838908560d9418285750d9203cc023882916d206c4638405b80520a642e6805b047201dc0f780b5041200940908d8d1b3232fc5d58d3502e60e74228420986ae365205ac1ef00ee08e402d80290532173405a8357036209ba0f7c0770472016c01485a903de082411a82fb07320f4ca4f856302920acc068811902d214bc2a8828b10da33321e9ccc3289a1a5404a88b1117222fc41b88e707ca341a1ccc02900b601dc11a8d8f113a0acc63542fb9b420acc6ec42358362082611c81ef00ee016c01485cd046a0f4c1eb85cd177a0acc47d41ef80ee08e402d835703de363c661944d0d2a025445c883707ca36420f7c35700ee00a42e68bac80ef08e402d80290532173403b82fb004a09bc0f782091a6907be0b98cf31bfa07bc69b426f96f209bc5c642fb80ee08e402d802905320364074808f19e237ec17d8e0e80ef08e42c4872b00b600a42e685a90c3a009414d837508e60e640f288c3118e22cc3c0827302e61e5c23e88a5289a01dc673447d9a4e088c66d447384721874012805b1a7e08d47028cfd072a118611181730d59114611186ac87af230c4598273979a51345bd423980b600a414c827304720f5c30e8d9702430acc0908dce847309cc02d80290b5208e41eb84510b1618746cf949f0ac6052415980d1023205a429785510516176443888bf1b7a091468d445187ae08e4139805b0052173430e8baf293e0acc5db80c516e217945c143d7847209cc0d883d3805217341e98b7b171e1dec5d643d386ae2eb211cc273005208e46d082b3865e0f5a11cc2391bb109ce13980291c5e0a66a4e80d501a204640a582778a8a05a2139c05b1c7209cc30e858b03ca231c3c088c30b5209dc66d8ce700ee32ba13bc02502e622ac69e4273805217345f74239836208d601485cd17e101de35788ff094a16a413b405b8052002c1a780eb004a08d402d80771a6a38c46ca820997ce383c678817304e501de014800b046a016c391820901d600941a7807704720e741598bad11ce330c0b9802901d600941ba85890e56230c4598ebd0e7a0a6434787d10f1624ba159c3750b121c2c0f288c311661cf439d868f0dca1a0415988ab19ce08ec66a42b382e63ffc5eb84a7178908e6014834f001603ac01282350412016c03b83cd1b420dd42c4872b05360e545f88cfd1c3605cc1118ebd101a21cc45e873d0e761a3c372868112b237aa03bc72306ea34fc03b8d0902e60dd42c4872b05360e6438581e5195e34b446188b30f2e1cf439d82390d1e1b9489d8681094e348a11dc53504a101de2d484f50b122e2403b88c3119222cc41c873d0e761a3c372868112b22e1211ac59f2402527c2b18149113a15c406886cd054a11e401681190095082601482091c5e016e2e2814b0a8a12dc29292fd00b6198463b420981d634f4012834f1c722fbc6cf8173073a1cb414d81e511863af467d40b583622eaa02dc4b7124900f61b4805a805300a410483f705662d142d480b51dea00f47128df5046a22ec41c8efb0f0e176211ad44d19d500f60148209016a1e3c1fb823b05662d1499c812d26de031411a803c856700a410483b30b8e24a499c814104eb00ac079403d8a6216a4012858507a609d4159803d16762b943da8b0e85672ccc5868ae30e9909d657e8add12862bd211dc029041202d41fb854d056502d699c81410766171c494834f0b46040c38780b508e5082611d8209167d08ee104823b04ea07e401243fb96762bf41698b3287ab1ad40f288830d0909d613a820905920ace5a2853105660b965a48b310cda2ce2159c00b15be2c0c5808155160d09d60148103004a08ec10481f996722bec0fc8b4882073b14081814107aa0702081c3af0c96069408882b30ade040a126cb3d07ca2cd211dcb4b041300a41a78191041208ec6988df519d6389413a8e088477389c104c0290322009400b84610476190411d8029041211842c28191004a005c1e6834f0a62093447f8dbd07023a44647424d9be2091446188b30612380a11dc029002e3cec1a78e051c36064424e8024841300a40c88025002e0f341a782091a623bd411d824d12d2338447f8cd8849b387c111828d08a238242628d92847738a46768e0d1bf23cec0aa4209805206440128017079a0d3c23e820912d20fec673420988fa00a40c88025002e0f341a7800b051a088c37c820905ca08ec70786af0996365211dcf3b098508261da85c90ee2088c146838f0b0a)) (q (ReplayFast.packedGroup 6 0x684a2688b10f7203c40628d6b12ca350a0d0cd671ada35e44ba8d448337002c09080db035a2e7c2d781750b0e2fbc4368be117ce066625a811681b700a40908587089e007c00580db09d251c44b88051186504f662288eb1875045ea2688b10e564e0c08b41218052007c090924309d251c46168dfb1bea38144ba8d8e824300a400f800b1e36036c0458103035a1cac2d7817517c22f9c184881b096a22c440487b9117e0484197872707424e3c3b5834917e21ec4290412197ce2eb44b2848117ad022e005808a820706b45f740db982230e461d8b57188602f608582ee811706b45cf40398672300a014c0390052333202dc6350ded00a601c8b21007200a400f800b017a022c34a805b0206152c1fa86f90f3a036c2e991b9238a1b2c21f40db87ea1e7437c854b2392473c06d86cb022203c4079843d00ce00aa081c7e502060fd472c4103a89a22e441b88bb10721a5408184a910da11a42d7808f290a307a02dc08b017a00e4014801f001604840938bf700b5049e08f93230aa23ad40b4846d067619f421f405b8016007c0148039017a1cac2c4808b289a22c445b884f00b6048443687b9184a37340ba8127023e4c8c2a8816908da360c4bc80f0824f1e746e384b50bf1048602d87e501463bf206dc54b024e05a205ec0391bad022e01c808b1b69016e2d485af184100e60d7805b035e00e4044c01f158d00e60d78029017a007c09e8121187202f409e801f01b600e40448c03289a22ec41c88b9106e1a542c3810301e61f94047854b07ca481c0b68169063204141af8c16827b00a405e8127828a053c13a4121823e09da08bc71b2899040e254858707ba1d642af846281c3045c1f140dd8dda380a05ec1af003e036c01480bd023e4c8c04780b5816a310a06dc01f011606bc61640bd835e007c0458c2d1e7a30ec05e801f113102f600f85a911b502e61c68f9e816b513434a88b9106e0f9461940a583ca1b948884093894e233a045c08b1642022c00f8678811720bc0144089803e310a03fc27b0e7101de0a182a480db150c21b83fd0231016e00f8c0680a316ac4a74039803e002c60840298052007c4af40298332007e028801f00b600a4260800b00da099412e878f26de02fc03f868d0ed603b413085ed0dae1b6c0f5807701121dac99c8e7902be174c86a91cf217600e48864089803e01b43b583b30b8e193a03bc05b003e01b43b5802900a2099405f807680ff007c456806d803e0ecc2e3805b005201b4359808880ef134485c406d803e0fdc00f85c70c3601dc06e802901b60464005806d0f1e17b497884ee80ef4dbc00f406d80a2007c02d802926de01b44a49485005201442a8805b1e62016c02880290aa2007c0368545168a4dbc03b800b071202e203bc52f09ca16a42ec887124a6031407685750d4e1b24086841d1bc219346ee406d80b6007c0148545168a16a42e383b30fbe15449b7852f00a21cbc0bd800b062e036c06e870100da52142d09201267208dc8f280470bda04b422692f1038a117417086630966086c2868ad30eea0c52036c0290aa2014402d8f3100a21394014805b0a8a2d142d4852f0bb221c442a805b003e00a418b87010a8a2d142d485510a5e4ce4096851126ae0fbc790406181160712028c01f00c2171c1d9892900521cbc0bd806d00a212e43b5826080db007c99c80290766171c397805b02f60584036870f0f26138c3f3406d803e22b4030c02900b6007c2e383b300ee01b4030936e80ef5214081879280db007c1d9872f00b605ec005838900ee01b405a807f1d621a3405e92f30e2501b60058029003e01dc1c4859f07661cbc04980a500fe036c06e811909de01b409e819a812700a402d80930aa21f2c9ab81b1094e2c5a05ac05b003e0ecc397817b001602d2049c093003e01dc005838900b602e605c9338817b18147658a0081730ecc397817b016b0c143b24093803e01dc005838900520ecc3978093267202960bd8149028e0c142f6836525e208b408c84ee8127002c02d801f168a01dc7d185a9005214bc9b785d901b60374438811910aa4ce4380859f025a052428685ed09664bc42784077803e15d4076805b26de0c5c34686c725e611d2028c59f0b02112c028401f80b6007c05280770052007c02d8b450126139400588870b8a052c9948701016a02e4345817906c6230c459873d111212940d88aa6817301dc014801f00b62d1404984e50016221c2e2814b26521c042a284b70a4a0fb405a85ad293a0314a4b82c907160fec3a488c3118e22cc3c0873d1112127c357849915e9029612e8b4480ef00a402d801f168a5274030c0610a8a12dc2e2814b0a4a167c033866f01c101862a284b70b8a052c29283af252a019c06d8050803f016c57480a500ee00a400f811f04ca016c157806102d204b40a480b916260a6c18d8e7080c3016c00f802900ee09942e48771290a02f427a852f0aa2100479885a9166201844368b2a819b069414d831b0c8502e658c88dd11d22c22052c077003e00a4a42808f00b62bb459a88a3169a22e434a8837049901de014801f03260d243e89485068e047c2d0826509ea016c762810308320294093870f0382009429781a10a0a2ba40b38b4b0e5a0c642e4877109ea02e419887230d3a0f5403b88c302421c2c14d90b32086469c75e841715e5) (q (ReplayFast.packedGroup 6 0x14600f805100aa243c3f2405580a21f9400f805500a20664a0280c51bd6348c6f082d31bb9015602a80510fc90156028801f280a0154036c1b100510156014858b11c20a2c6878dad1b4a0c8405182991cb1014600f8029036206b40368051121e3094a318c1080a3007c036890f07b200a40d6940505e230b40778fab264e0e8c61983191886311460d80550536034c61d813d0a6a232441c805080db007c03680b1280a00a40d680ff12b60bc461983d90b160c8407e8c2e81ff14d40448c1081fb0f642c588b4816301b41ec8029035a007c2c5817306e6501461682f101de0dfc7d58c330886302c6218c4518361cac47188ff073a091414d88c3118e1e5c41988b30f02088439e84970d1e10343c4825a80db00a40d8858b003e00e415594050162097414c949d11c20a2c062806c8163007ca0280290362162c058837f1f563a440cc80c501fa37c46938e05047637ea07ec3cd0b16323c25480fd1c620fbc29a8129093103f61698d091a6a07941f788c70f021262058c3cd0b160a2c05840ef835a3dda058c0a311de1762014c01f26fa00a2036c06d016214dc467895b1a920c846a840b19b9634546dc82d31b6101b66ed8dbf1a3a0b4c6db4055919e30e2014c01f01e602c45e6801f01e6027c0548055052215dc014405581e203145eb8bf105a62e3c0d081d1003e01b407880c50b9200345db8443094a07b2006c0f101ae003407980a911b208a41bf8fab21b20e8c02a80ef0d761b24363857d06ca03f407f87dd02d103be1d1822901de19442798675087107b65e08b53073e25ec35388f10cfa2d7a0d0c1a103a3007c07880c5121e2f5c5f882d3171d072e2a8891e80db01b400f8291005207169b7933901aa25320cdc39d0e5a098a036c01f280a2f340368b690336007c02a80288337066c036cbc5003e50145e68bf100da007c4878bd70b0e09445c7406d900e01b47bc40d38a8a034a0d0c1af16ad066e5c78bf117ae1b7c5ab40d381e212dc06980d70d2e04644dc82f48333242c9ae4133928a2ef2091c4f5120101b62e2806c80a3161c02840b986d202e208bc69f051d040e2978424812f1b1404b40b589ea1bca045c95b1a010226155837880db15143824039921e0092014cf2316ad007e01c801f005206b46034029807200a4045826516f500e601c81ad0052022c05a808b0112154401c802904ca007c07880f3018a0214081833900da036c060853b02461394277816916d61b940968f8311621ee41388b6c80db1544036843704d610fa044c039035a0224014808b016b09945564089807206b4014808b04ca2f1408b83710052022442e876b067200e4045826517e202d4297897302de05b45f3812302a2187c5d68941171e0bb45eb40b58052022c132808910ba1dac5f880b50b120ce401c85af003e23045e680f101e603145eb80a1094e09442ec8b8f10e220d41f387b9175a21944b28be6816b02d401441178052022c13281d0811300a4044808a816b022c1328bee811309945b44039811200a4045801f016a154407880f30072040a05ac029003e02d43b58120816b007c613801f011600a41328b57188a045c05a8029067216b400f800b1822022c07880f3014202ac099821703da019408c88650d9a059c61d8c1b025a0a6c17b413383d617ec33d8c3305ba129c20e40b5985a025405a412190ba300a045c08b19d6022c57481210116066425f896901c204ca0ccc02901160484005813328e213a492185af196e33ec66d8cfd1986206c254897519aa03846784133835a2dea090c01f180e022e0458b3f005204cc090800b0116007c58281a106e22b1c0ba830911621cac0cc8afb04460e6c3d0829b162622a40fc8b4a83330e040cd4121805204840458b450a6216a40058585003e2d2458282ef103604149af85a3158e05d40cc8b308243022c5a2801f00162c1409082ef02162ab20d0c08b1691066ea398ad882ab51c45894145835a2b1a099c08b003e1842090cac9035a2aba049c14502a20aa2045c029011614bc04980290242022c2978531026603c407080f302060ce464c4133811614dc00f87e4812703c40798093020504be079810301e10486014808b0a5e007c07880f302060ce402f4103859e05ba06dc50101e1024e19c8c92811700a400f808b0ed613a442e805e811704bc01480db0116490c0708121020616bc00f88c11bba37d40498df081c3152c07880f3010a029c30f80e102d104be08185af0052022c9218ef50702380c71c8ca128e634f447f8e18824300a40459243001635d40058d5902aa3582081c0290116490c00f8c43101e30b2045c02901b63c6c0908339038a040c0a883a11d360d241b383110e0206840454103838a06b40e2808b02063c6c07880c506e24be439d88b70fe622c43dc872b02ea2eb40cd892d17e20e5c14d87090e0609c43d08133025e0bac112822703960aea045c08b038b007c0058c11003e2d5c6218c39061222ec3c1835c8343040c0d6819ba5f22fc40f8873a8243007c02f4117803e300a06dc029001604842c380db0b5e066c27494710342071443680f1018a07bc2f48e1f01e6023c07880c5289a22e441b88b1117e1ee434a8175022e158423584c71c623654138820705d650020f7d44d11621ee40ba89650332364a0e2ce2f1c4a38e44ba8d9e8343) (ReplayFast.packedGroup 6 0x244a3885d3001a009c5a285a90b1212d403680ef01fa230c42688b302421b945828335067a47ca090c4d708b61cda077c4b5061203bc4588175120503fe018801f107603a40068091004e2d142d48589272e176443888bf01fb00c400f800d004e2d1400581550dfa2d2a074c091177a00c400f883b001a03f432f8b1d016e009c5a2800b164a2aec0ba8975161205e407440fd8062007c05b883b001a009c5a285a90b12002c5928b1d16322bc429888ff163503be39583090dda0f3a074c031001a007c0138b4510762c7425a8531016e2c641c385a90b121cac06785d915fe21c4439811d28ca202445982d7011e1b945b184530e6d034e1a381a4811300c432f801e80e301c4556406d806200345a5800b81a600c4005872f01d20ecc04480250f4a1534036936f033e243426e40e980620034036869281a700c4006808900da00c407480d3003e022432f802481a7022403680d281d32a7c0d88afe81a72bfc0d78ab6819f16a401884bc81871c3409b8512816b00c40068b2081130224018800d004e02d41c38193016e3bec1728b3e816b00c4036800d09b90246018800d16910226018801e80e300c4006406d806203ba034c6590625018627b8b4a80630184018875b10ba2b62030c031103d017e1ee806c80732ad40d78af080631d6c018885d0071015e396872b1c7100e601c8d8900610156a519314807321fc018803904ba13a402f403980aa00e41dd4055806213a401c8be700aa13ec02b4055807200c42748be7035a30ec018875b09d20e9c2e485c701da098403093390fbe1b6c06940318b92121c0188763007238bc1fb8054806300e4018875b00e23734405808880630aac3ad8031280a01a41c481330856033a034c75b006202d42e180af01220d1c76a87550d721c4448a4031816a0fdc4b58637035a04cc1fa83f712d606b4099875b2526360c14d880b040a03241cd8175031a0aac2eb85d50f3a1be46e3812100d20f740618ccd015a0e1c07480fd24a641f489890b70c9a00c455e86a7223a15cc7a840c385561be40c6875b101608141b88223018620f432686a71daa0d1c07f41218a9646b207fc18d0baa01a41ee80fd1f761e8207ec3dd1062212c232945d0911030e2eb8ffb1d7902d601c8dcc809712d422c83dd0c1220f201cc75b0096217405a80c309f600e402f40b58eb602d402540c380721d6c025885d16d206b402580c30eb60482061c75b00960e9c1e5803909ea17242e380ed0186018499c87df0cb649f4069c5a502be13ba05ec1231bb1028e0e081a280971724025848680e3251c6a6405380e61b42025c0390266012c27d80ce809700e409981b1007204cc3ad804b0faa033a025c0390266033c069818d007216a427a875b004a171c1d980ed01861e3c05e82ab125206948fc870100e21a9c31b812d0282031406886fb00a6193408c804b107e01a4051825881a700e409984f50eb617242d28061019f06b44b540618e5e05ec2e383b301da030c3c791f90c0a17b435c8060817b0094155895080731d6c2e48039090e02d61e5833910fd01b637684aa807320bc01c40699b521d8c6f4403989d2063401c875b00da1d8c0348de9017a389402a8025267203b43c7812d0e02367c09c87f910d101a644884a90a6a1d8c22183ef00aa4ce42e6936f025a3894062806880db13a403680bd031a00e431b80b512d6375c01c8205019205d422185870b521d6c3958dc7096a163406787ef11621f0441e89650c9a360c3538917075a1d5c3ce856505fa0b8c66640bd827e049a05ac18d094a08143ad8025018617340e681c30f1e4dbc3538ccd0f3a1be46c180c50c9a088c1b88ffb1ff20e5414d880d108501b627480b512d6063401c8205051618dc0648dd709ea028c2c38da907de126441e8833109a01b46e3883b290a3334047869507c902d63ad933901da030c2e6936f025a1c043538637018a0a2c2d480b510b61e04326849f07de368a05ac9550b52144409c83ef1b4d01b625a83dd0d22500a01cc75b0072064403d8055835e25aa028c4430b1a20c446b403980721d6c9fd85710aca01ec219863700721d6c9fd8565241a020c35e83610ade064403d818d094a014408f84f080a30d8448c807b09ea17245fb879d00a221ec07880f321361b4c3689139237e035c03e8f95157a19f46ef802b07c6448488493590e49014627a82870aaa467c1f787e480731d6c03d888c805322cc3d7837b108a0624347808f273d003600f802900a2003400f8055005300e40d6802880730144014858b003e01b4a0280bd0072256c06991e9186630b48f98335016a12941d38f33188a3cf419040bd803e01b414880fd003e01b4a0280f101e60314054809f016202f461988a1185902f6062801f00a25014014825d01aa072c07f81291c32382405e8e0e8253091416988c31c060edc6fa40ff8862389a07ec129003e014403694051f560dfc014858b1a7e302c6968d091a4e09741d281990536129469a83c301a2035418083191a6203f4738406d81fe007c03681c5184903fe07f806d1bb236f400f80f1280a03141698db4825316ac44540ff805206c468d404b8aa23ad421d804b042a0cea07ec12d039502c60e0800680a3014405880ef8522007a058c0b100a1034e01c8c108163007c01481c501dd015648780ef0051))))) (q (q (q (ReplayFast.packedGroup 6 0x103c5f0857917890666005804b173e32dc6bb8d71035630440c6c2b5129a4ce20bcc76911a62542025c00b0e82012c3b8848717da38ac71a8cf5035630fc48794051a7238546ff82450d5e230c46388b30f02211422c868f1bce3a1c64d404b80962e7c6b58cb71aea05cc2d994050b2e35640d58c1123f6170442f8d430e42340c6b089231ac9051e2d988590d5e0324250404b809633c45bd8cfb028e1d7c8fd85c110be330c390803c809750140258153280a012c0c6854f0b321c842f3856f0eb606645ab80b302f22da20ccc1ab280a03f46198c2d088606640bc8c028333165c0b985b306d21d043968723027a306c461831b05361c2c01f87af11661fbc73886e509f213b48d7810508be06220c8c59706d230cc605824511861ebc45992050dca13b448480f2831b5014025818d0ebe310c0d58bee831b16cc396818d17c22d5c5e68bef17ae163c25a830902ea520a0c6c18d01f901b62cb8173187230b408584b5061222c445d88090f0601b4430418d8b2e05cc2d9872d035630e46198c2d096a520c18440fd8356310a025c741121e170439080391c3e38bc69a85cb0c8100e62e0872123f6012c8fd836900722f845d680fd17dd012e3ad875f0e52063201cc1730b6647ec02592db0b06064401e8d091b1e364c6c88245021612d401c88c2807b05cc1b483930e5a0c6c14d870b007a079472b88c3118a34c43cb87f705e506462d98e031b3e34f470c89231c49012e2978553031a165c0c88d091b1e361c6c98d910d5e042c025419186360a6c72b8d311bc638241568df4831b380c6cf8d3d1c320ab46f4417981e624ec9034161835630420aec48f0a1105560d58c4481672eb4059873282a730ec0d58be6828f06ac603414583562dea05bc01b168a527405b94968273002c65a8cf7061233a209bc5c30762186c142822f0481040e0ae8103026e0fcc211917a826f10bc7a2413380161be41ed91588253002c6f3412780362d14416802682471bdc3508e4881ff002c28740cd8016366a03dc75f03c9006e00d9417004d006e00d8b0480bf12d42c7805e8037006c066875b00f6033407f8b4916421d7c5a540ff819a1d6c013859d10090336013801b019a0e041329473105603fc6508ca306ea319c07e8c9281ff51c4066c02700361a640918b2101fe2c4c5a58ac70b820ebc06640ff80361a6407f4123804e47ec5908ac70b6a05d4013801b16921a6402b859d024e047c2a7883b02462ba45988b39289a164c22188b1101212cc27541278036009c5a48127072216d40ba869900ae13d437c8b3f0ef212d4376858f116222fc404874b1672123423f8491232e430c03384010ab62b62093c6991695048e2a7811f287215bc93141218dc21aec38f40ff962624445a540fd8dda163c01f40ef8016326a067c00b19e902d635e83b103f60cc497182a7050a1c642f78248814707ec73e4091801630fa00dc027282e006c582403f91d21cea01bc00b1ae1006e01f801b004e024401b811f1a6100fe5a4801b004e02448fd80cf016a0c244588d3f119a342200dc0ef0146006c0488b49004e033c8fd803f006e047c4a580fe807f1d6c01f812081df028c0488b49004e033c07e40a389ea024401380cf23f608fc00d82ab0e4602f40518037023e1be43ce8dcb1b0233246dc903d0f29028e0488027047e2d2406780b5014502de1a385f081470c2447688b0806f16742e0926f0c2a478a00dc0911692009c067859d047e47ec2e082ab070e00dc41d85eb23c6006c0a380a300ca019c05b80ee82431d7c71340ff9b2600f471340fd96961d7c0fc40ef89ea1c8c37c879d017a44a487591a509fa47342a9816502a60b9c8ab40e98e4601c48a540cfa6724dbc233851502c2021493740b58eb6178a048cac7016a02445a48b4b15f61d7c067883b15d216ec59c40cf9692024405a80b796961d7c0fc8b3e816b207401340919642009c825876f28de4a42044c00b1a7101c600586be80db163c376845508ae156421a40398b1e1bb442688b30c32137c22984348063002c711402780162d1a012c00b1ba1007e0058e34801b38dc005c089036201c4018801f0016197c048400b811200c400681b1155a01b401c80250062003400f8027168a20ec05b800b15ee2be457a85310cd9002e01c8031003e02dc41d800b00da16240128089001a009c5a285a9016a2cdc597878701fa1abc122844311fe0314463949f0f022c4424b829b063613f473840b5807200c400f8387001601b4012800d004e2d1418482ef1162041445f91e30dfa09142b29201161d002e0368039004a0224018800d003e009c5a281b100162ac441d80b716861cc4067406d811200c400681b1155a01b4018800d0f3200c4006801f004e20ec77d80b715aa2d142d488c910721a2c2ec4039811200c4006801f004e2d142d481af076a002c2e48aab00722b2c41d80b715aa2b0c55f853111fe2b02048c0890062003433c4089811202d40488031003e18fc018800d15b10246018800d0289022603880e900620034048801f004e2d1441d85eb016e03bc04483c7004a031407f810505de03f207fc48b1f8d03f6005803116862be40ef8b2e81df00c400f80b701d200340138b45001603fca3880fd01de2cd455f8975161903f6018801f016e20ec006878681df03fc0748031003e) (ReplayFast.packedGroup 6 0x177c6a1401784a2005c42f8b04802f09446818017014a093c6ac40a5802e00045cf817304a20d6c0968d7504ba17a46b08d65096a35d42c7872b04a2110c2d888630efe02946ab80518ede1ca200bc2511aea35942c7872b02b22e7c2ce812705c6005c1a78745056a32dc2f48d591aae10046b0869507de0f742518f9d00a105663ce82511aea1cac6b281590eb6021c39a872928aa0fdc6ab8d611ab217a4251805682b306043ce82510b820bac6ac8753007a0fdc2a4949d029635846bb8291018a1abc12285b7088614940ac88c685d709443ce82e704aa06042cd875325b6152401e42e783561e72172c54902d10b8699c806326dd0366079867d01e21b4c36a80d901aa01f44144273865609ca143c76f050d05be19c816e859f16642a793ae850f0f2ca378286855b0ab465042878d320f2c1d185e70aa6153c07880c50a920ce4143925910be0abc17085f30cb20b3a170c287074651ac1e4834b07960a143538c7d0c7a324c1708bf902162d3a170cc67193247dc92a42d78eb61c9a169d2f917dd0b3e0f187e4859317fc7f442af865e4a4415742c78aa604ba15dc8c3116608d4159d44d019d0abe41a80ee855b324c3768c6483670dd40d9422b84564c52154c657278d0a9e6f4875f1bd5086610c821f05fe026a017c677005d0a968a79153082241b20ccc2a503320e740c342a587260e3c0aa4133890e1dc409942918ace4eb20f1c291083a078c20a42a39be6362c3858df885332f9c6e681ab18750a4620e82910846102c8434291a0ee105c8b04209847606641cd8208851f15a49b2428b807a1e72144c5690ce50a0642e80ee84ff0cdc077427b920202f46e741d9917e09146f0411b856a17042ce83e302361bec29541a98b821bfa0cac33901dd006e00d833901de0d340c7c76f21b1006e1d1834d0785000612e8001001f006c5a240018002063c9ae800f01aa0f8a0c7c001013a029c0e04001874a0e040c781950aca06a40d280d102360002075c37f108102ce07581d50166076404f9487120d09de122818a84e7006c08e8b4502a2059a10ec67d043909be039892e818f0cfc0638f2684d73bdc98a4263804a01b4130c1ab0121096e24d86ce84070ea438e820284b316dc378400b801624c2128c00b07b509360058ebe8497002c74442418016288211fc00b14f908ee00585f68473002c6044237801637ba11ac00b1bfd08be0058d9c845b002c6774227801638aa112c00b1c5906d600581b48437002c60742098016308a102c00b1ba507e60058cb483ef002c6b941b7801606da0f8c00b198107be0058ce483db002c64b41e98016318a0f2c00b18b5077e0058c5083a3002c60041cd801631ba0e5c00b193907160058bde8387002c64f41b1801632420d7c00b16cd06b60058c868347002c63d41a1801612b20cfc00b191906660058d188323002c618418d8016357a0c5c00b1c29061e0058dd482f3002c6204161801638020aac00b1a75054e0058cf8829f1c5c36041478a8e188208ac18704920a22075c1d50706486c493938c81730d1c9ce40b387060cdc74a82c7081219dc151818a814b16c425a853307de142a03cc339003a053c0f481670a8a04aa036c00b17d9017e01e802480af05cc2ca80508097164c39585b502ea110c12288c3118e23243f787810f7e051a01ec00b009608cc01c8bed0712002c715803d1c6a08cc0d58c3f0a9a1e3c21584fb1a723a243ad83411bfd00f60058e37090e35c40d58c3f007a37fc70a805701d634e202bc00b06d60a3411186af00f2132c6cd403d801638d404a889309ce24cc6cd40398072012c119838902f2054c119838902f200f40b085bf28aa1c840d58c43185a518461c403d973e2fbc2df876923d6515439087290a5e2f345f0805f178900e602580391c622f9c6b58173035630ec8fd885f1b2a34d4455828d102602e42e58e2e807301b442f91fb00960dac02b86ab014a05cc01c8d771c7234fc6d08e2704460c6c14d8ea702a900e6025806d23f6217c05286ab0166217c01e875b0c2e00e201ec85f0b8247ec1b58115287214bc0c68079007a34f20c6cd9f0fa6364a08ac85f007102ce2e091fb010e35d46a18d65112607946ac88c50c8e1dfc6b090af1aad02961b58bf1173e2fbc5d68b8f0ebe01e2036c04b016606340b0805706d606ac6218c450b2e16cc3af80a504aa01b401f8739183609ec60140a58b2e153c2cc87210ade0644616873900ee045460d80a509d906462cb8095289a22ec3c191450311063644d816100ae06340d58c43188a302c12a85970ebe0a3411183df2696092a0c6c54f0b321c842f3856f0eb606ac6218191188902ce02b804b17e22d5c5cf8bef0ebe02cc0c68b8f17ae066439c827b16d106660ba85b304662f3413984430b2622c43dc88bf1012081c28188d101e106363af85bb17ad05e63b4842a81fb019c9ba404b8016012c07e8e3119e22f9c71581ab031a30ea07ec00b009603f45f68cf51c6e002c0d581c5187d03f60cc804b033e03f40bc8cfb038a38e20bcc1a12672050415a81788343165c39585c123f605cc67e8da1280a0c6c14d8e1b0e42381471384430b1a05563f8879081fb03f40aa85bf0b2e1cac0b98721035630e412a91eb28aa12d42978c2d186607dc26d419f96f62fc4a0285bf0ed21c845e6872917ae)) (q (ReplayFast.packedGroup 6 0x96612c9098860b0c1482e42ff85fe44ba05ac0b522f108968a7915303da41b20f2c311044a41f40f2908c844b08940769166862345fc8cf81ed21490c26184916d20e608948ae4309861203b40f6918e8613420c0f2909285c70b8c8b84305a23607b488f425984b245ca180d09b01da46b217fd06303da44d2171d19303da425a167c33700790aa611c821f21ee457c15c8165219d0a9e15381e3043e41e2153d16304a6422207ec6d301fa0572150ce2f282e167417182a7023e17a437c80f3015e0f8c07882a100ce154c21b42a7859e505c2f486f924de02741f4859d05c603c415087450aa620040ce80e6854303c4039806701fa0aa4202426f8a9e047c148937284b307b41299194828b07b487340c9819209640a242038406078c10f908084074244129916a80e701cc8cb909b03da45d2100c1890356164461c41f5a366094c85341bf849e097484b419984a608e48be4187a0de094c8a8415b8c4e18b48b84111800a3e54021907280e701cc8b3821f20f901ce12981f48013002464c4053854e1d52025c49302b50086010854902a20cac0b64021804e0544195802124da0c4c28b816c804312bc1fc84870ee200840a8811100da160c2b285670a5a1494380871d0e2a15142d2940500e6014c1b686d50c021a9c03984af123a06641fc82a10d8617f433f826f08ea07fc04781bf068e0ca408281890f5a22fc02587470356061a010c15105420cac088829f0aca159c010820104061c5493b85250a8a09bc2d241cd8aca159c0e64279853e09e433f837d064e3d2213cc2450ee1073696e85228017002c0e642458f1e098a118c28d019d065e1cd80c90d5e091446388c90fc61efc13c8bfd10b101ae0358197046102d684f81ed2335021e05a808685f741fc0f1908e85ef45dc8cc81ed213907d684681e3213506f6997815c8243067c6de4087810e06f409081f485eb152491d40098012319a179d067047244f20d3c031027608d2098c33701e603c41f38131034e021448d42f18a0a03c2177c5b9045e12d409a819f077a25920c7c213031d0bae12b8b3085cf2cc4574869516910b260e890a284131a54067419983320fe410442b586f61d8201cc54900710a9e1e88756854b3c149ac833a85270b249b0428380564c8a139c1ab00d903b621380ec84bb10a40764257894603b2129c42301d9093e21080ec847310b4076422f8a6603b2112c41b01d9087e20b80ec841b104c07641ed882203b20f2c40d01d9078e20580ec834710bc0764039876a00e209bd275034502ce19880b282371af409b4111922e09ca03ac111023500f61da803c8023004403a41018a3e04020a7c5c3029d077e3b4820c83b3386c3af8e1883af3e5c08141d1883e03b20e2c58f0b2e0712005c00b03bd06460788026821b057408686d280470644076401d804600740734103820610fc07641af83562eb20d1d0db220e0a0a0cfc3ef01d901260ef81ad0092072a0cec0f10aa6035ca50419580c22d120c8c2a5291641a420b914c831f10f40ac41798bea057621c81e301d9056612980ec82770f74076412990a24d82076c0ed1bd604a40ac8da882531f94094876f074a000430b865d027651ac5e28de91bba33542cc8d5728c2378a076c1290b7e1f941d980ed1b521db432785e681db04a43b48b290fca03b41da83b30252217c35b936f0806034440e851b007a02c47668c7c82b3056409487e50b822ca442f8d231bd205e46ee859b0d3614bc6f082450b6e1abc462877f23f60d3c39091271b0e2f146f194051bca05cc2cb8cd5096a1c2c489815d0de105e60948b290fca17040ac8179178a05cc3908de31bc204a48fd8d871bd2164c42f8d230e5a09142db86af0886230c3f78913096637942a4892482f304a459487e51bd2217c691815927963354a2681d9116105663a082a6822b4f2c09340a585262b1a051c0f11555027e395844328560bf2043c3a90145020646f811480f309140cf40298052009a025c191047209140bc402980f247cc1d3800d00f2021c040805723e60d4c1bf9209003e1a1c1c58a3528c60cd4140875b03ca067c0e881ad00521abc02580c9088604140f6897b0ba2128c0d1408780ae01e48f9835306fe482400f83a7146a518c19a82810d9602e4078809f000e059c082800d0d0e1d6c0434029835e00a40cf4087811201b40c580298052258203ccfab00ae0a043ad837f032a4894966838b074e0e940439405003e1a1c03680910c7603bc0eb80a50d9602e4078809f018a039c003807902ce01c4082802911861eec103819d045e04d411240a586fe06549669225074a03bc43380f301e2027c4de4087832a48941a9837f04ae0a04365821f01dd015e9be8126802f2c1404380170eb6094402b80a50f39021e00b8251103a021c02b879c814b4ff401e401780ae005c12a82e7173e2c14417825127960ddc4588d590b3a05d46ba8d650b1e1cac89385e91242358202bcd61002e09446ba8d650e5602945cf815904ba17a412791550b7e13843b68cb70aa613346ab8d590d2a015a0accb0504a235d40c781590bd209762a4860a831f16fc270876d0aa613346ab84a31ab1056600b825504a205646bb40a5802e09541288d750b3a20ac1c091271aee17a4052818f1a05093e6bb825104aa2c140acc0a5050e340a052c2510cd6) (q (ReplayFast.packedGroup 6 0x445486580330131017e2f6860525e207ac10c84f1097200ba029c001000d01261da8027048a521408f846d00be059a005c3b50e821dc4013800b00220004024802102a21e8c0298331009d012607e80f080170ed43a084870ee20044013806b009206ac0368917001603fc1dc80270022245c3b88487001604cc02fc33101dd002e01380f3014e11b4078937d00ee047c3a788d902d20cc42a8800b00bd01ae1da87410022009c01081510cfa014c1da8001009d01a6049920480a7152c0694011890e0124008801f004a01a40668027035601b448c8191018a089c01389650f761efc45988c900f620bc0294069804e012401281ab01e201b40708771013d004602484870021017e89e90670346087c8a08f97226d004602f80ef0ee203a403580690cfa0042035d067227a152c129913280bf0094035802702aa0a3402f815280d7009c012806b016e061413940b7804a002c139808b866e009c000875d023a24da035c63b003e00941b7806b011602240ba828d03e207bc335829b019208b40cd88b107ea04e2035c025004e017e0d5937d00d9016629e80f080a7054ca268160809300040484011a9221a22000c027002203bc024800101e2017c3b8848701b2027a024c0f101aa034430e83370226059c0e08ecd164e076a000c0ef004e03cc04780f101aa017c008801f0c3a00041d291f524be0ce442e806d01121d6c11f8053020a059c0a082f9009201640b0405f81de009c008861d00d61b8c1d9936f01a2525c07985cd0aee011c76682170672017a05ac1ef0d2a08da051c1e3209d01d62d881570a16030c284405b80ea0c02010c02127fa008402d9293090e009c078809f815a4f8c0864093a456060a034c2f3227d016e3938021804215242a2805b065e009c001877080b7008402d815100d20c4c28b815c80d349b40ae405b804215142a4805b02a21b2442980930ee20e84197942700d217ec13c825100e609b416640698cfe4d8403440938d92214c01085450a92016c0a883310ee2024c942926d00e5024e1d091f304a100860a8802102da14fc19781cd224e1dc2025c239041a0744838402182a20084a52946d0206195c04940218a3a012c38e927702a20084049c2dd02da0fc41978127014500860a8882d224e4bfc0b480211dcd01d611c81d120f9016e02d85bd0e421be403a805b80b6024c37c83f9095e1dc2049c151038e15143b8832f02d9016e02d8331012603ba02dc05b01264a4c393848702a2027c189926d015b080c05a409fa49e180431a86d480b7024c02d926d02a215142948715013e393c0ac409f82d603ba02dc1510c720c4c38a871d0a8a4a4c02d829f02d64bb4437868880b7393c02d86d481271504049832b0df1024e2a4832280eb0084893406f8406466a02cc15308c207da00ac1190a8a05a4a228093127d004601394a500b20054037801080b3187400a83ab0ac607ca029c59703061eb445f82770019012615d8276802b0eac0a494970092005403a800f06621dca024c91d004d0056036801f002a0cbc1e582510eb6481445d8783004e007c0e2806d0292059c082934b0305005602f80268023247402f4003813e000c1c280588007027c0298015018e012405b805928ca0474008809d00062f0c1ac846f27ea24da001c01500a6000c02480b701e204bc2aa816709fe14e202cc0b7013e014c123826280a709fc04f4015813e11ec08b4003813e4c44001809f018e012405b809100a6155400a80ad28ca4ae408e820f1e9a0b62029c003013e02dc7b28262802b0124001867d043a436c0ae40038d1e000c04f80c7009205ec08a834905820a7c15f82c302024ae490680f1002a073c2b2910700b2014c0ae417ba622027a08ac09f018e02dc0488337022a02b6056806c822b0e1408a4117922e091208ad2b91e9a519408e8668813f0124113818b016e024406380cf022a007c128882f006205d42d8858f096a027c11a411581de134c080c0b704c5034e07980f102d20f8c015c067086d0056906856528ca02741c2815f02c6012405b801501e2018c237802b01a617b430d801c81a70cdc063804903ce0b6c0818ef7294219fa029cf091e2a1d440294059818e012430285ed1e1a016419d882f04a2031c02486a501a615548ee81e481a703c4079867d09fe029c0f5821880b3519408e8385066e0274053816903ce077416a80f100b2019c0ae40c7816e00a49be8262815b06ac0124049803e009c02480ad00da09fc3ae40ad815a009405b8260815b4c44024c0ad09d201b42e1817f0d720c3c063876b04a200a442e81b103d2042c02440c78ed61be41288117018e009a056c6f904a202b412288530d72049c07080c787e201ca056c037006202dc131812701e6163c05b8263024e094405780ad018e1cfc1048234818f02dc1318127015a009412888b70fe6034c06380ce81a70af406640c7816e098c09380a7013a187c05780e1004a08ec102824b0df2094439584f5034e22dc3f988b11f6e41f489890e5090640b406340b780d6009a045c08b051a07e2035c5c7076605ec397878f292e4ce49b782e10282034403581010c0a0be413a878c80d70ecca4b806b0ce2057203ac075069e049a03ac0ef022a17042ce80b700ea49bc8f180a7013a0704069420586d20dd410242a7854e0b8a180c30122e9) (ReplayFast.packedGroup 6 0x1a0c242804300aa0376156807280871b2483d81e120b2084c834802507721be43ce8072806b050407886c90102010c8b29071006a43dc3bb827d28f2446411994d4806b00d412182d10fae53543e4825f22321fac654829704260ba2021c1410d920204312825308b6422c01286f900e61e741dc906b028e096c0939055216a010c44a889710461df41f581d30dda03749db8cfa828f19dc15641418282078c12990608283417c10f912c81db00c40b44081854e02040a081bf03e902060a086570102051c84b80ed2355051e0cc82c8828305048c0865720f245c40408198828341e40d19170827f0bdc09cc2fb04a6087c8b441378c660572093d0612112090c82a411d804a007a08ac1d91b79016e081801f004a02d402580f1025e049c09b80c9022a124c02d811d000709540d58002826f049c300863100921bd436e93ef0a4d04ce5aa937d180904c6078815d00ce00dc2004125801e047c0ca4119824a046205dc0bb0801046608c86cb001e00a4012811f00171c8c0ca800a824b046417886cb02b9014e178815c806700945a2800f00660bac0cf918f045e2cfa019c03300a60292025c30900960c24092907503c64212097c40701e1049e02f81d6824b0c2410f825322bd047e03580a481b300dc08a80d907fa032433e811f022605a40a587c6823f00dc08a80c900b2047c08b81690296029208fc11500b219f406480d72551045606c8657006e045433f8337023d045601b867b019202d408a411fa7de05b206cc049006e02d4291801f01b2047c0148850823f012401b80b50a46195408f9445086e19fa08fc0c9006e012405a85250296057c09780a481b300dc0a880b501b1047637c879d00b70c0402d90a504a645fa08dc0370205046601b801f0d96040a08bc165016a0cdc0af80490a4a0ff4089805915b1042e0858ace822b24943e3410b835605da000c5df00010406137800081ff0a8400040ef85ca000201cc039000103a62e7800081c34f14000405180a2000206cc3030001035e17a800081ab067400040d1828e0002067d36b000103360ef800081970a1c00040c9905a0002063c2c70001030ea368000816f0a3c00040b58522000204fc289000102760d480008133197400040958c060002049c81d0001024628a8000811b1d14000408b8c2e0002044c4cd0001020e1ad800081032b5c0004079a82e000203bd127000101c6a2a800080db47ac000406ba3f60002032d2910001017e97f800080a74b6c000404f8fea0002024c5bd000100fe2ed8000807b153c00040378a920002019c599000100c62a9800080531da400040278b7e0002012c76f0001007e2f38000802b178400040118bba0002006c59b0001002e005800d213a093c854400d84ba094c8da400ba30641fc0d1917680070b4c00b40018006009407780010eb62172000c003004a00043b58280800300cc005801f002a165c1bd817300221cac0138001012200340668235005209340678031007e00dc14d80491186081ca3380710d4e013c0c487ad0f6e1e8445e8221044648140448251011a1ce485f80d7023200f2027d34b004d01262cb81730e561ebc45983c5047a060a01fc00b002200540008029019e03340068091003e0dec01f40318016004400a80010052033c0198235019a0034048801f06f600c401fd46301120bb40c54031820a0004048837b004e00dc0858031007e089c01e818b0e720bb4044403f8536165c1bd803f056e0d0a01ec4bb0a8a498a019c00b003e00542cb837b02e600443958001012200340668029049a033c04a8695289a224c45d82270f06060c0828033006e5184018854502de03ba019c029019e0df4a3183350112088c0e4401580da000c00081b70f8a1fb4048800b0022099400a86f904a200a400680272486007c395800302ea0e7c06680cf036600dc11a889305360acc11388b101c21e840d38223052a44c200ac0290016518c19a91f306a2022c71e400b802a12bc00a82d70066000400a82af01120904005803d00da0124027801f046a1184067404f806600340008091002a009c1578089074209dc464832f0f7e0f0c0788001004e031400e8271025a18e403282f8809300541578089001607e4111803303ee000410d83a103d20cb474d8349032e063201ec033002a009c15780890016490c133803d116222fc03c81c2807b072c15981ac8067132400ac0030049002e0018fab0049000e013800326fa0122001c00b001a014c01983b50d7a000c00a880b12ee020a001c0270006091403b8193023e0a0c1a593f4802b009c0198053076a000400a805f009e00f401380010261017e01986bd0762009c0018053003e0ed409f94850326047c2d0824b014e0d241a593f5026e0a1406593f70976017c275815d02c61b2c1128187016a095c11a405f9d6a15440c7820a802b009c001801507ea01b200ac03307621af46908711029e009c0018545096e24d439783b500020604027805f00d6046c040824900ca0464412856d002901ae33d810280bf1514092944480a7014c013800302e20122029c03300160ed4013801100fe070a019c00b001a00cc024c06d00020982019c0890462009c0018049290a047c0b8813f01de03c40c98349014e02742d0805302d24fdc2a285510506019402f82350316095c89d906321be)))) (q (q (ReplayFast.packedGroup 6 0x37346eb8db5064a12d42c7813b0ffe135c3f5884f052e22dc17e4041800e03c40428021007a002c01b8035000601c49ad813f008209ac37c833700460ee413d806b056251fc49e404181c209aa003c021007a002c01b8003000e01c402280e10086010402a8072808b003c052812500d61c8c09f4041807a010c3a940078042002c001800f017e001c01b8045014a0214035936f0081001e0708099004a001a022c003001e0294035809100831c8c0ca8040806f002c0018f968017000c0ae82f102ba000c0058025008d002e00780a500d60ffc00540218096000c02d800f0042016c7b684008043000c02d800f00424cbc7cb93948043016c05d400380be000c01b811b00961f3c9f780c90006008401b801f01860b140b680291dce0cdc09440038062040c00180d70192014433e80c72551000e018800300d60132001c04900a2032402f805301de045c001804501e5000e001879c8093032402880a4808b00c400f805301de045c08280b50092030c38080770b0615ac3ad80d1013e03a402f80c900a2023c07d80451d3e08cc02b8c3900c6017462240639bae2d4c606879b10c1017661c839300ba227c44088b1117622fc3c18749040216dc099405d96b230d460988610b6e18aa02bc7010b06015c5f88207118622cc5de888117dd015e0d580691bad011605f804500b20302029c03102a2013608180510cfa036419d4047837a1b4a020c031027d00ee07f8b44807300e4871814520a100e601c821f04a6438200dd0d1209207b48694007800e0dfc1e4835307c205f4317801f007a00c49ea80550ea601ca003c0f10076021400d80e30026007400389bd26fa0104023804d02ce04ac01e816c809b0ce40204047866650ca020c01b0076021407380670082010e19a806480830dfc0208607008604740918675007a0372020c04100870d4c04a404186fe05f4317811d006219fa00dc03b06fe032c1d1801b0452390402080430d8a39b2021c229074638ec362857a8083032c01d822901be015c96c9327042a03aa01dc767012e48f201cc0a3209900d60a082fe804f02040ae800505fe044412c81b902b6090c322857f216a1b5c36c889700e61df431893cf0ded00260048065006200dc020812f007a00d401c80f301e205040218085077200ec09c86550bda1c8c39286db26c2009c038802927f6024c039809b0f3a085c43b81d5018100ee01d83451fe2416410f9118806b01040188037025e00f4004806500d603cc0788141008602141dc803502ce0414638808701ce07fc189863906aa0c3433b812f0282010c1dc80f3011e03c403282df1bae180439580730f3a0aac03c80b31546125418e8f7f177a0ad41c586d70ff61ffc22781730b2e1f0c3f58849031206d414b829503421eb411187b90f42216407c829c806b00c401b812f0282002402183b900ca31c4079814d01e202140a1802d008e01ac10b81fb13790026026803d006200dc029812f0282002419b833100ba0efc10181190069017602e80ff012602f4391813880bb1be4145807280771c04066827a801300c401e803700a604bc0a0804d00ba0cac0048203077e018c31786c526c2033401d4063810209ac3d48072801300a4391800902710176026803d006200dc0978055028201cc02e8081006a080c1df87a880bb046410183bf0f39013601e803101e203cc0b28039006e0ce419a8025021a04bc423805500e6005c154905305724112020c031026100ee13d8138807300f401b803103c6094c02082f100ba3ecc23a93b7096202ac01d816301e2050401c8f05066a0cdc39c86fb02f2042c031403b8082017406780b708ea02ac05093b71f6600c401b803d05e2094c0f1808102ba050401c906b0d920ee4845803b00ca018a01dc68320d60ee4312815d026e4ecc108905b03761924134879f052a01343f481130a3200ec36b86f500e5018e0938ccc80bb00c401b82f102ba01740188037007a0bc412981e301e6018c0b2904700de04dc023821506160b2c732867f027201cc195865309aa0334151406f80c6059401881e3008200dc01e82f100ba094c0938cdb26fa00e419b826b1e2d018e02e803103c600dc178814100ca094c83583b91b690176018804108b60202020c031006e0bc4079806f089e00c412981e301fa01cc04490470082039426a88210f4e00ec0b1904f01ee043c15582b900fa415201dd04701e203cc227816720d6018c02e80f50075022601880fd00e601bc12981e3007a00dc0b2906b00ca0574365825303c605041dc862902ba03c4062808b0112009c6de8c251b8e37645068dcd0d8a0bbc6eb86ed0dce422c18f81478d521ff207ec03104a6078c0a0815d00de00dc36580890406009c1df935b027203f40b283cb1bb21b143a1908a81fb00f43658089004e00dc01880fd028e21741f08054828f09ec1958331045503f6044802701e6059c1e582b104f501be018806f0276095c01e8e0880df00c408c803701e203f4097820302820efc037885d1b6901be01881e304a6046410186c5211618bc9b08139019a1d0c6454039806e00c402980310102116c01c825303c600dc01a812f00de02dc0678db500ca051c0b29046828f1be418380728087010c0f1825320d5010e834821f229900d601880f127c600c43648081028200d40f1821f20f6) (ReplayFast.packedGroup 4 0x4043e38005800a0002003c00115b2001633e803102050006000800303ae000c000805b000a027c027801f00662ce2000c00501e6000c000800716262d1401b8009164201940b18083007204d45634009877e00d2003c003000a003c01e8b3f0002001c01b80ac800f2c4c55681730b222d1425a852f0eb600940148011007e2d245908b4b00c201ec2d980a51186231445986190efe3b0c220850d0d1e11dc09682e701720692000c003001e000408f40058042001c004803d001600dc001803500820014227800d00e25014057801705160aac00c86cb0d92020422482590c46006c19b802f00461b5c1dc8325141a37640a38dbc80370a4c0bc8027027d006601e8071001a03c406280350012000c05b808b015a11c414c83bf022a1a7c3628dc71bb2309412c82ef0e861abc6c1813f1a3601fc9b040058082008401e8005002f009407083e1055900160208021007a002c01b8007006a03c4004800300860efc1dc80ad004600a408c86c90102059412c862300361a0c00c937d00f2029ca3c80170572001200cc163007200d4004803d05160b3c19582931cba04fc18282690031010e0038021001200f401b80031b8e36d46e6813b02424572020c021001600dc039804100e600d401e852f00061be413582ab00860cdc01183b91b8e)) (q (ReplayFast.packedGroup 3 0x165c90281830c321bac37384cf0212041c222844700e90036001800100a200c4036801f0eb6031c004800b00f20cac07880c5002623243df805912ca0034138812d01da00ac0894013827a004c13d82071bb1004e00981ab17e201ec5d640118f7222fc09e8965035e360a006cd8503562ec2002c0010062001c00280f1018e00240058079016a03cc02c80510006003406a800f01b602a421b8067005a044c00882a48027310c0d581fc8023001c004800b0002031c195800301aa2354007c0310f165282005c00500020144063833b00d603c400180d50062016400980e70162007440080d302550026000809d00a2) (q (ReplayFast.packedGroup 1 0x7c078806d018e03cc3ad80c5011e002400580790656001404680150b4e00443d688b10026230c462877f001a30e425a8c3316ae259c60d8c4302e6) (ReplayFast.packedGroup 0 0x140008003168a003c000800300a200ec14c4005800200c40288003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34702 : (runProg 6 (evenMask 217) (s34702,get4 s34702 0) p34702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h68 h76 h80 h88 h98 h103 h104 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R Z6622 u104 104),(R u1 Z3 1)⟩,⟨Z979,(R Z4524 u103 103),Z979,Z979⟩,⟨(R Z1813 u103 103),(R Z5203 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),Z5810,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R (R Z6847 u68 68) u98 98),(R u1 Z201 1)⟩,⟨Z1193,(R (R Z4699 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1981,(R Z5381 u20 20),Z1981,Z1981⟩,⟨Z2681,(R Z6021 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4044 u8 8) u126 126),(R Z7540 u104 104),(R u65 Z447 65)⟩,⟨Z1396,(R Z4829 u8 8),Z1396,Z1396⟩,⟨Z2204,Z5516,Z2204,Z2204⟩,⟨Z2999,Z6238,Z2999,Z2999⟩⟩,⟨⟨Z671,(R Z4277 u20 20),(R Z7754 u98 98),Z671⟩,⟨(R u93 Z1529 93),Z5103,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),Z5656,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,(R Z6490 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,Z6668,(R u65 Z27 65)⟩,⟨Z1042,Z4553,Z1042,Z1042⟩,⟨Z1830,Z5262,Z1830,Z1830⟩,⟨(R u49 Z2526 49),Z5842,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z3830,(R Z6863 u68 68),Z277⟩,⟨(R u93 Z1286 93),(R Z4756 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2003,(R (R (R (R Z5415 u20 20) u60 60) u124 124) u126 126),Z2003,Z2003⟩,⟨(R u120 Z2773 120),Z6068,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4160 u103 103),(R Z7609 u104 104),(R u76 Z499 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z4856 u8 8) u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2235,(R Z5543 u103 103),Z2235,Z2235⟩,⟨(R Z3047 u124 124),(R Z6362 u98 98),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4335,Z7789,(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z5126,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3385,(R Z6536 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z6705,(R u1 Z44 1)⟩,⟨Z1107,Z4603,Z1107,Z1107⟩,⟨Z1871,Z5306,Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R Z5954 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,Z3881,(R Z7087 u104 104),Z298⟩,⟨Z1336,(R (R Z4776 u8 8) u103 103),Z1336,Z1336⟩,⟨Z2136,Z5449,Z2136,Z2136⟩,⟨Z2831,Z6114,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z539 76),Z4195,(R Z7677 u88 88),(R u76 Z539 76)⟩,⟨(R u29 Z1475 29),(R (R Z4887 u8 8) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2269,Z5587,Z2269,Z2269⟩,⟨Z3211,(R Z6410 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4399,(R Z7814 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1628,Z5147,Z1628,Z1628⟩,⟨(R u109 Z2412 109),(R Z5731 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,(R Z6562 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,(R (R Z6820 u68 68) u88 88),(R u1 Z104 1)⟩,⟨Z1149,(R Z4648 u103 103),Z1149,Z1149⟩,⟨Z1943,(R Z5343 u20 20),Z1943,Z1943⟩,⟨(R u113 Z2615 113),(R (R Z5990 u68 68) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4007 u8 8),(R Z7353 u98 98),(R Z349 u103 103)⟩,⟨Z1362,(R Z4802 u8 8),Z1362,Z1362⟩,⟨Z2162,(R Z5481 u103 103),Z2162,Z2162⟩,⟨(R u113 Z2934 113),Z6182,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z595 76),Z4234,(R Z7735 u98 98),(R u76 Z595 76)⟩,⟨(R u93 Z1497 93),(R Z5078 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3274,Z6444,Z3274,Z3274⟩⟩,⟨⟨Z927,(R (R Z4460 u60 60) u124 124),Z7850,Z927⟩,⟨Z1730,(R (R Z5175 u60 60) u124 124),Z1730,Z1730⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z5765 u60 60) u103 103) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3536,Z6594,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,Z6630,(R u1 Z9 1)⟩,⟨Z985,Z4535,Z985,Z985⟩,⟨Z1818,Z5230,Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R Z6851 u68 68),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z4722 u60 60) u124 124) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1985,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1985,Z1985⟩,⟨(R u113 Z2708 113),Z6030,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z4123,(R Z7544 u104 104),Z477⟩,⟨Z1404,(R Z4838 u8 8),Z1404,Z1404⟩,⟨Z2210,(R (R Z5529 u60 60) u124 124),Z2210,Z2210⟩,⟨Z3017,(R Z6254 u98 98),Z3017,Z3017⟩⟩,⟨⟨Z696,(R Z4294 u20 20),(R Z7761 u98 98),Z696⟩,⟨(R Z1552 u126 126),(R Z5107 u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2332 45),Z5671,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3352,Z6500,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z6678,(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z5277 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R Z5852 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z285,Z3854,(R Z6872 u68 68),Z285⟩,⟨Z1304,(R (R Z4760 u8 8) u103 103),Z1304,Z1304⟩,⟨Z2041,Z5422,Z2041,Z2041⟩,⟨Z2801,Z6078,Z2801,Z2801⟩⟩,⟨⟨Z503,Z4170,Z7630,Z503⟩,⟨Z1441,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1441,Z1441⟩,⟨Z2239,(R Z5557 u126 126),Z2239,Z2239⟩,⟨Z3051,(R Z6370 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z776,Z4343,(R Z7797 u104 104),Z776⟩,⟨(R u93 Z1590 93),Z5131,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R Z6544 u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R (R Z6756 u68 68) u104 104),(R u65 Z69 65)⟩,⟨Z1114,(R Z4615 u126 126),Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R Z5313 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),(R Z5962 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3885,(R Z7207 u104 104),Z320⟩,⟨Z1347,(R (R Z4782 u8 8) u126 126),Z1347,Z1347⟩,⟨Z2146,Z5457,Z2146,Z2146⟩,⟨(R u120 Z2871 120),(R Z6130 u98 98),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u76 Z544 76),Z4207,(R Z7686 u88 88),(R u76 Z544 76)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z4901 u8 8) u60 60) u124 124) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2275 76),(R Z5600 u103 103),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3234,(R Z6418 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z883,(R (R Z4411 u60 60) u124 124),Z7824,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5159,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2435,(R Z5736 u126 126),Z2435,Z2435⟩,⟨Z3491,(R Z6568 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R (R Z6829 u68 68) u98 98),(R u65 Z128 65)⟩,⟨Z1155,(R (R Z4664 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1948,(R Z5363 u20 20),Z1948,Z1948⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z5998 u68 68) u104 104),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4013 u8 8),Z7390,(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1369,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1369,Z1369⟩,⟨(R Z2183 u98 98),Z5489,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2956,(R Z6193 u98 98),Z2956,Z2956⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R Z4242 u60 60) u124 124),(R Z7739 u98 98),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5085 u20 20) u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z5637,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3298 120),(R Z6458 u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z933,Z4476,Z933,Z933⟩,⟨Z1736,(R Z5181 u126 126),Z1736,Z1736⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z5786 u60 60) u124 124) u126 126),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3546,(R Z6602 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z6650,(R u65 Z19 65)⟩,⟨Z1019,(R (R Z4543 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1822,(R (R Z5244 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2517 113),(R (R Z5826 u103 103) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z255,Z3811,(R Z6855 u68 68),Z255⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4727 u60 60) u124 124),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1993,(R Z5398 u20 20),Z1993,Z1993⟩,⟨Z2742,Z6050,Z2742,Z2742⟩⟩,⟨⟨(R u76 Z486 76),Z4132,Z7559,(R u76 Z486 76)⟩,⟨Z1409,(R Z4842 u8 8),Z1409,Z1409⟩,⟨Z2214,Z5533,Z2214,Z2214⟩,⟨Z3037,Z6270,Z3037,Z3037⟩⟩,⟨⟨(R Z719 u80 80),Z4319,(R Z7770 u104 104),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z5114,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,Z6510,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z6683,(R u1 Z36 1)⟩,⟨Z1091,(R Z4584 u126 126),Z1091,Z1091⟩,⟨Z1838,(R Z5287 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,Z3873,(R Z6882 u68 68),Z289⟩,⟨Z1315,(R Z4767 u8 8),Z1315,Z1315⟩,⟨(R (R Z2056 u8 8) u56 56),Z5432,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2809 u56 56),Z6086,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z528,(R (R Z4179 u60 60) u124 124),(R (R Z7649 u88 88) u98 98),Z528⟩,⟨(R u76 Z1447 76),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2243,(R (R Z5569 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6378,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z793 16),Z4367,(R Z7802 u104 104),(R u16 Z793 16)⟩,⟨(R u93 Z1594 93),Z5137,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2393 45),Z5718,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3454,(R Z6552 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3712,(R (R Z6771 u68 68) u104 104),(R u1 Z90 1)⟩,⟨Z1120,(R Z4623 u103 103),Z1120,Z1120⟩,⟨Z1925,(R Z5322 u20 20),Z1925,Z1925⟩,⟨Z2600,(R Z5978 u68 68),Z2600,Z2600⟩⟩,⟨⟨Z328,(R Z3982 u8 8),(R (R Z7249 u98 98) u104 104),Z328⟩,⟨Z1353,(R (R Z4788 u8 8) u20 20),Z1353,Z1353⟩,⟨Z2154,Z5463,Z2154,Z2154⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6146,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z548 76),Z4215,(R Z7692 u98 98),(R u76 Z548 76)⟩,⟨(R u93 Z1489 93),Z5060,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u76 Z2283 76),Z5607,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3258,Z6426,Z3258,Z3258⟩⟩,⟨⟨(R Z907 u20 20),Z4426,Z7832,(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2452,(R (R Z5744 u60 60) u124 124),Z2452,Z2452⟩,⟨Z3498,Z6578,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3758,(R (R Z6839 u68 68) u98 98),(R (R Z163 u8 8) u12 12)⟩,⟨Z1167,(R (R Z4682 u60 60) u124 124),Z1167,Z1167⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R (R Z5370 u20 20) u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6006 u68 68),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z4023 u8 8),(R Z7509 u88 88),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1380,(R Z4815 u8 8),Z1380,Z1380⟩,⟨(R Z2187 u98 98),(R (R Z5496 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2968 u60 60),(R Z6202 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z618,(R Z4247 u126 126),(R (R Z7743 u98 98) u104 104),Z618⟩,⟨(R u29 Z1505 29),Z5091,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z6466 u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4502 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1782,(R (R Z5191 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2493 49),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3563,(R Z6610 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z6660,(R u65 Z23 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4548 u126 126),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1826,Z5253,Z1826,Z1826⟩,⟨Z2522,(R (R (R (R Z5835 u60 60) u103 103) u124 124) u126 126),Z2522,Z2522⟩⟩,⟨⟨(R Z270 u8 8),Z3818,(R (R Z6859 u68 68) u104 104),(R Z270 u8 8)⟩,⟨Z1254,(R Z4751 u8 8),Z1254,Z1254⟩,⟨Z1999,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1999,Z1999⟩,⟨(R Z2757 u56 56),Z6058,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z492,Z4152,(R Z7588 u98 98),Z492⟩,⟨Z1413,(R Z4850 u8 8),Z1413,Z1413⟩,⟨Z2224,Z5537,Z2224,Z2224⟩,⟨Z3043,Z6288,Z3043,Z3043⟩⟩,⟨⟨Z724,Z4328,(R Z7774 u104 104),Z724⟩,⟨(R u29 Z1566 29),Z5118,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2356 109),Z5697,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3370,Z6528,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,Z6694,(R u1 Z40 1)⟩,⟨Z1099,(R Z4592 u103 103),Z1099,Z1099⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z5295 u60 60) u124 124),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u113 Z2557 113),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z3877,(R Z7015 u104 104),Z294⟩,⟨Z1327,(R Z4772 u8 8),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R Z5441 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2818 120),Z6094,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4185,(R (R Z7664 u88 88) u104 104),(R Z533 u12 12)⟩,⟨(R u76 Z1456 76),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2264 u12 12),(R (R Z5578 u60 60) u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3180,Z6390,Z3180,Z3180⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4386,(R Z7809 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1623 16),Z5141,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2397 45),(R Z5725 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3460,(R Z6558 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R (R Z6808 u68 68) u98 98),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1935,(R Z5334 u20 20),Z1935,Z1935⟩,⟨(R u113 Z2605 113),(R (R Z5983 u68 68) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,(R Z3992 u8 8),Z7285,Z334⟩,⟨Z1357,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z1357,Z1357⟩,⟨Z2158,Z5474,Z2158,Z2158⟩,⟨(R u49 Z2895 49),Z6156,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,(R Z4224 u103 103),Z7731,Z556⟩,⟨(R u93 Z1493 93),(R Z5071 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3263,Z6434,Z3263,Z3263⟩⟩,⟨⟨Z922,Z4447,Z7846,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5170 u103 103) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2456,(R (R Z5751 u60 60) u124 124),Z2456,Z2456⟩,⟨Z3506,Z6586,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3765,(R (R Z6843 u68 68) u98 98),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1174,(R Z4688 u126 126),Z1174,Z1174⟩,⟨(R Z1975 u98 98),(R Z5375 u20 20),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2666 120),(R Z6014 u68 68),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R Z7523 u98 98) u104 104),(R u1 Z420 1)⟩,⟨Z1388,(R Z4819 u8 8),Z1388,Z1388⟩,⟨Z2193,Z5502,Z2193,Z2193⟩,⟨(R (R Z2995 u124 124) u126 126),Z6216,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4253 u20 20),(R (R Z7747 u98 98) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z5096,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),(R Z5652 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R Z6478 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z962,Z4511,Z962,Z962⟩,⟨Z1789,(R Z5195 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z5801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3578,(R Z6617 u104 104),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,(R Z6624 u104 104),(R u1 Z4 1)⟩,⟨Z980,Z4527,Z980,Z980⟩,⟨(R Z1814 u103 103),(R (R (R Z5205 u20 20) u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),(R (R (R Z5814 u60 60) u124 124) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z218,Z3792,(R (R Z6848 u68 68) u104 104),Z218⟩,⟨(R Z1195 u88 88),(R (R Z4700 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1982,(R (R Z5382 u20 20) u103 103),Z1982,Z1982⟩,⟨(R u49 Z2682 49),(R Z6022 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,(R Z4046 u8 8),(R Z7541 u104 104),Z455⟩,⟨Z1400,(R (R Z4830 u8 8) u103 103),Z1400,Z1400⟩,⟨Z2205,(R (R Z5518 u60 60) u124 124),Z2205,Z2205⟩,⟨Z3012,Z6242,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z682 16),(R Z4280 u20 20),(R Z7757 u98 98),(R u16 Z682 16)⟩,⟨(R u93 Z1531 93),Z5104,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R (R Z5660 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3337,(R Z6494 u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,Z6670,(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z4555,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5263,Z1831,Z1831⟩,⟨(R u49 Z2527 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3843,(R Z6864 u68 68),Z281⟩,⟨(R u93 Z1287 93),(R Z4757 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2031,(R (R (R Z5416 u20 20) u60 60) u124 124),Z2031,Z2031⟩,⟨(R u120 Z2776 120),(R Z6070 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4163,(R Z7611 u104 104),(R u76 Z500 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z4857 u8 8) u126 126),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2236,(R (R Z5548 u60 60) u124 124),Z2236,Z2236⟩,⟨(R Z3048 u124 124),Z6366,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4336,Z7792,(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z5127,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z5708,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3388,(R (R Z6538 u98 98) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,Z6709,(R u1 Z45 1)⟩,⟨Z1108,(R (R Z4610 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u45 Z1873 45),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),(R Z5956 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z299,Z3882,(R Z7149 u104 104),Z299⟩,⟨Z1337,(R Z4777 u8 8),Z1337,Z1337⟩,⟨Z2138,(R (R Z5451 u60 60) u124 124),Z2138,Z2138⟩,⟨(R Z2839 u103 103),Z6118,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z541 76),Z4198,(R Z7679 u88 88),(R u76 Z541 76)⟩,⟨(R u29 Z1477 29),(R Z4888 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2270,(R (R Z5595 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3216,(R Z6412 u98 98),Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4402,(R Z7815 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5148,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2420 109),Z5732,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3471,(R Z6564 u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R (R (R Z6821 u68 68) u88 88) u104 104),(R u65 Z125 65)⟩,⟨Z1152,Z4655,Z1152,Z1152⟩,⟨Z1945,(R Z5347 u20 20),Z1945,Z1945⟩,⟨(R u113 Z2616 113),(R (R Z5992 u68 68) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4008 u8 8),(R (R Z7354 u98 98) u104 104),(R Z350 u103 103)⟩,⟨Z1363,(R Z4804 u8 8),Z1363,Z1363⟩,⟨Z2165,(R Z5482 u103 103),Z2165,Z2165⟩,⟨Z2942,Z6184,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z601 76),Z4235,(R Z7736 u98 98),(R u76 Z601 76)⟩,⟨(R u93 Z1498 93),(R Z5079 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),(R (R Z5630 u103 103) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3280,(R Z6450 u88 88),Z3280,Z3280⟩⟩,⟨⟨Z930,(R Z4463 u126 126),Z930,Z930⟩,⟨Z1733,(R Z5176 u126 126),Z1733,Z1733⟩,⟨(R Z2484 u80 80),(R (R Z5771 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3540,Z6596,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z6634,(R u1 Z11 1)⟩,⟨Z986,Z4536,Z986,Z986⟩,⟨Z1819,(R (R Z5232 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2514 113),(R (R Z5821 u103 103) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z6852 u68 68),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z4723 u60 60) u124 124) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,(R Z5389 u20 20),Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6036,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z4124,(R Z7545 u104 104),Z478⟩,⟨Z1406,(R Z4839 u8 8),Z1406,Z1406⟩,⟨Z2211,(R Z5530 u126 126),Z2211,Z2211⟩,⟨Z3018,(R Z6256 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z714,(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z7763 u98 98),Z714⟩,⟨Z1553,Z5108,Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z5673,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,(R Z6502 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z6680,(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z5279,Z1835,Z1835⟩,⟨(R u49 Z2531 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z286,Z3861,(R Z6873 u68 68),Z286⟩,⟨Z1307,(R Z4763 u8 8),Z1307,Z1307⟩,⟨(R (R Z2053 u8 8) u56 56),Z5424,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2803,Z6080,Z2803,Z2803⟩⟩,⟨⟨Z510,Z4172,Z7631,Z510⟩,⟨(R u76 Z1442 76),(R (R Z4866 u8 8) u126 126),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2240,(R Z5559 u103 103),Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6371 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z780 16),Z4351,(R Z7798 u104 104),(R u16 Z780 16)⟩,⟨(R u93 Z1591 93),Z5132,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),(R Z5715 u126 126),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3427,(R Z6546 u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3707,(R Z6766 u68 68),(R (R Z87 u68 68) u98 98)⟩,⟨Z1116,(R Z4616 u126 126),Z1116,Z1116⟩,⟨(R u109 Z1906 109),(R Z5317 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R Z5966 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3886,(R (R Z7230 u88 88) u104 104),(R Z321 u8 8)⟩,⟨Z1348,(R Z4783 u8 8),Z1348,Z1348⟩,⟨Z2150,Z5458,Z2150,Z2150⟩,⟨(R u120 Z2877 120),Z6134,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z545 76),Z4210,(R Z7687 u88 88),(R u76 Z545 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u76 Z2277 76),Z5602,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3235,(R Z6420 u104 104),Z3235,Z3235⟩⟩,⟨⟨Z900,(R (R Z4412 u60 60) u124 124),Z7825,Z900⟩,⟨(R (R Z1657 u80 80) u88 88),Z5160,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u16 Z2442 16),Z5737,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3493,(R Z6570 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R Z6830 u68 68),(R u65 Z129 65)⟩,⟨Z1156,(R Z4667 u126 126),Z1156,Z1156⟩,⟨Z1949,(R Z5364 u20 20),Z1949,Z1949⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6000 u68 68) u104 104),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z4015 u8 8),Z7395,(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1370,(R (R Z4811 u8 8) u126 126),Z1370,Z1370⟩,⟨(R Z2184 u98 98),(R (R Z5491 u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2963,(R Z6194 u98 98),Z2963,Z2963⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R (R Z4243 u60 60) u124 124),(R Z7740 u98 98),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u29 Z1502 29),(R (R Z5086 u20 20) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3299 120),(R Z6460 u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z934,Z4479,Z934,Z934⟩,⟨Z1737,Z5182,Z1737,Z1737⟩,⟨(R u49 Z2490 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,(R Z6604 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z6654,(R u65 Z20 65)⟩,⟨Z1024,(R (R Z4544 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1823,(R Z5245 u126 126),Z1823,Z1823⟩,⟨(R u113 Z2518 113),(R Z5827 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z256,Z3813,(R (R Z6856 u68 68) u104 104),Z256⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4728 u60 60) u124 124),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1994,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1994,Z1994⟩,⟨Z2743,Z6052,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z488 76),Z4140,Z7565,(R u76 Z488 76)⟩,⟨Z1410,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1410,Z1410⟩,⟨Z2215,(R Z5534 u103 103),Z2215,Z2215⟩,⟨Z3038,Z6272,Z3038,Z3038⟩⟩,⟨⟨(R Z720 u80 80),Z4323,(R Z7771 u104 104),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),Z5115,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3363,Z6512,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z6684,(R u1 Z37 1)⟩,⟨Z1095,Z4588,Z1095,Z1095⟩,⟨Z1852,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z5862 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z3874,(R Z6883 u68 68),Z290⟩,⟨Z1321,(R (R Z4768 u8 8) u20 20),Z1321,Z1321⟩,⟨Z2083,Z5434,Z2083,Z2083⟩,⟨(R Z2810 u56 56),Z6088,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z529,(R (R Z4180 u60 60) u124 124),(R (R Z7651 u88 88) u98 98),Z529⟩,⟨Z1450,(R (R Z4874 u8 8) u126 126),Z1450,Z1450⟩,⟨Z2244,(R Z5570 u126 126),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6382,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4371,(R Z7803 u104 104),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1595 93),Z5138,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),Z5719,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3455,(R Z6554 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R (R Z6796 u68 68) u98 98),(R u1 Z91 1)⟩,⟨Z1140,(R Z4627 u103 103),Z1140,Z1140⟩,⟨Z1930,(R Z5329 u20 20),Z1930,Z1930⟩,⟨(R u113 Z2602 113),(R Z5980 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,(R Z3983 u8 8),(R Z7257 u104 104),Z329⟩,⟨Z1354,(R (R Z4789 u8 8) u20 20),Z1354,Z1354⟩,⟨Z2155,Z5464,Z2155,Z2155⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6148,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z550,Z4219,(R Z7697 u104 104),Z550⟩,⟨(R u93 Z1490 93),Z5062,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2286 76),Z5608,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3259,Z6428,Z3259,Z3259⟩⟩,⟨⟨Z908,Z4427,Z7835,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5165 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2453 16),(R Z5745 u126 126),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3501,Z6580,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3759,(R (R (R Z6840 u68 68) u98 98) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨Z1169,(R (R Z4683 u60 60) u124 124),Z1169,Z1169⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5371 u20 20) u126 126),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6008 u68 68),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4024 u8 8),(R Z7511 u88 88),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1382,(R Z4816 u8 8),Z1382,Z1382⟩,⟨(R Z2188 u98 98),Z5498,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2970 u60 60),(R Z6204 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4248 u126 126),(R (R Z7744 u98 98) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5093,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z5646,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R Z6470 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4503 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1783,(R Z5192 u126 126),Z1783,Z1783⟩,⟨(R u49 Z2494 49),Z5796,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3566,(R Z6612 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z6662,(R u65 Z24 65)⟩,⟨(R Z1039 u68 68),Z4550,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1827,(R (R Z5255 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2523 49),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3821,(R (R Z6860 u68 68) u104 104),(R Z273 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z4752 u8 8) u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2000,(R (R (R Z5409 u20 20) u60 60) u124 124),Z2000,Z2000⟩,⟨(R u120 Z2763 120),(R Z6062 u98 98),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4155,(R (R Z7589 u98 98) u104 104),(R u76 Z496 76)⟩,⟨Z1414,(R (R Z4851 u8 8) u103 103),Z1414,Z1414⟩,⟨Z2225,(R (R Z5539 u60 60) u124 124),Z2225,Z2225⟩,⟨Z3044,Z6350,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z729 16),Z4331,(R Z7775 u104 104),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),(R Z5119 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,Z6530,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z6698,(R u1 Z41 1)⟩,⟨Z1101,Z4595,Z1101,Z1101⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5300 u60 60) u124 124),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2575,(R Z5923 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z295,Z3878,Z7021,Z295⟩,⟨Z1329,(R Z4773 u8 8),Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z5442,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2820 120),Z6098,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z534 u12 12),Z4187,(R (R Z7665 u88 88) u104 104),(R Z534 u12 12)⟩,⟨(R Z1461 u124 124),(R (R (R Z4881 u8 8) u103 103) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5580,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3181,Z6394,Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4387,(R Z7810 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1624,Z5142,Z1624,Z1624⟩,⟨(R u45 Z2398 45),(R Z5726 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3462,(R Z6559 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,(R Z6809 u68 68),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R (R Z4643 u103 103) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,(R Z5335 u20 20),Z1936,Z1936⟩,⟨(R u113 Z2612 113),(R (R Z5984 u68 68) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,(R Z3999 u8 8),(R Z7312 u104 104),Z340⟩,⟨Z1358,(R (R (R Z4797 u8 8) u20 20) u126 126),Z1358,Z1358⟩,⟨Z2159,(R (R Z5478 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z6158,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4227,Z7732,Z557⟩,⟨(R u93 Z1494 93),(R Z5073 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),(R Z5623 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3264,Z6438,Z3264,Z3264⟩⟩,⟨⟨Z923,Z4451,Z7847,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5171 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2467,(R Z5752 u126 126),Z2467,Z2467⟩,⟨Z3528,Z6588,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z194,Z3767,(R (R Z6844 u68 68) u98 98),Z194⟩,⟨Z1190,Z4691,Z1190,Z1190⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5377 u20 20),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u120 Z2667 120),(R Z6016 u68 68),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7528 u98 98),(R u65 Z434 65)⟩,⟨Z1391,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1391,Z1391⟩,⟨Z2197,(R (R (R Z5506 u60 60) u124 124) u126 126),Z2197,Z2197⟩,⟨(R Z2996 u124 124),Z6218,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4272 u20 20),(R Z7748 u98 98),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),Z5653,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,(R Z6480 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z967,Z4515,Z967,Z967⟩,⟨Z1799,(R Z5197 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2506 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3581,(R Z6619 u104 104),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z6626 u104 104),(R u1 Z5 1)⟩,⟨Z983,Z4531,Z983,Z983⟩,⟨Z1815,(R Z5214 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R Z6849 u68 68),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R Z4702 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1983,(R Z5383 u20 20),Z1983,Z1983⟩,⟨(R u49 Z2687 49),(R Z6024 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z459,(R Z4047 u8 8),(R Z7542 u104 104),Z459⟩,⟨Z1402,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1402,Z1402⟩,⟨Z2207,Z5521,Z2207,Z2207⟩,⟨Z3015,(R Z6246 u88 88),Z3015,Z3015⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4284 u20 20) u103 103),(R Z7758 u98 98),(R u16 Z683 16)⟩,⟨(R u93 Z1532 93),Z5105,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z5662,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R Z6496 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z6674,(R u65 Z29 65)⟩,⟨(R u29 Z1050 29),Z4556,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1832,(R (R Z5265 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,Z3847,(R Z6866 u68 68),Z282⟩,⟨(R u93 Z1292 93),(R Z4758 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2032,(R (R Z5417 u20 20) u126 126),Z2032,Z2032⟩,⟨(R Z2785 u126 126),(R Z6072 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u76 Z501 76),Z4164,Z7624,(R u76 Z501 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z4858 u8 8),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2237,Z5550,Z2237,Z2237⟩,⟨(R Z3049 u124 124),Z6368,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4339 u103 103),Z7794,(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5129,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2381 u126 126),(R Z5709 u103 103),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3413,(R (R Z6540 u98 98) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R (R Z6754 u68 68) u98 98),(R u65 Z66 65)⟩,⟨Z1109,(R (R Z4611 u60 60) u124 124),Z1109,Z1109⟩,⟨(R u45 Z1885 45),(R (R Z5311 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2586 49),(R Z5958 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3883,(R Z7151 u104 104),Z300⟩,⟨Z1341,(R Z4779 u8 8),Z1341,Z1341⟩,⟨Z2139,Z5455,Z2139,Z2139⟩,⟨(R u120 Z2867 120),(R Z6122 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4203,(R Z7680 u88 88),(R u76 Z542 76)⟩,⟨(R u29 Z1483 29),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u76 Z2272 76),(R Z5596 u126 126),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3232,Z6414,Z3232,Z3232⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4403,(R Z7816 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2421 109),Z5733,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3473,(R Z6565 u98 98),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R (R Z6826 u68 68) u88 88),(R u65 Z126 65)⟩,⟨Z1153,(R (R Z4662 u60 60) u124 124),Z1153,Z1153⟩,⟨Z1946,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2617 113),(R Z5994 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4011 u8 8),(R Z7359 u98 98),(R Z351 u103 103)⟩,⟨Z1366,(R (R Z4805 u8 8) u103 103),Z1366,Z1366⟩,⟨Z2174,(R Z5483 u103 103),Z2174,Z2174⟩,⟨Z2946,(R Z6186 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z607 76),Z4236,(R Z7737 u98 98),(R u76 Z607 76)⟩,⟨(R u93 Z1499 93),(R (R Z5080 u20 20) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3286 u56 56) u60 60),(R (R Z6454 u88 88) u98 98),(R (R Z3286 u56 56) u60 60),(R (R Z3286 u56 56) u60 60)⟩⟩,⟨⟨Z931,Z4467,Z931,Z931⟩,⟨Z1734,Z5177,Z1734,Z1734⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5776 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3543,Z6598,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z6638,(R u1 Z12 1)⟩,⟨Z988,(R (R Z4541 u60 60) u124 124),Z988,Z988⟩,⟨Z1820,Z5236,Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R Z5822 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3800,(R Z6853 u68 68),Z244⟩,⟨Z1203,(R (R (R Z4724 u60 60) u124 124) u126 126),Z1203,Z1203⟩,⟨Z1989,(R (R Z5392 u20 20) u103 103),Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z6038,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4126 u20 20),Z7551,(R Z480 u12 12)⟩,⟨Z1407,(R Z4840 u8 8),Z1407,Z1407⟩,⟨Z2212,Z5531,Z2212,Z2212⟩,⟨Z3019,Z6258,Z3019,Z3019⟩⟩,⟨⟨Z715,(R (R (R Z4304 u20 20) u60 60) u124 124),(R Z7767 u98 98),Z715⟩,⟨(R u29 Z1554 29),Z5109,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z5674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3355,(R Z6504 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z6681,(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z4579 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R (R Z5282 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z5856,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z287,Z3866,(R Z6875 u68 68),Z287⟩,⟨Z1309,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1309,Z1309⟩,⟨(R (R Z2054 u8 8) u56 56),Z5425,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2804,Z6082,Z2804,Z2804⟩⟩,⟨⟨Z512,(R (R Z4177 u60 60) u124 124),(R (R Z7643 u88 88) u98 98),Z512⟩,⟨Z1444,(R (R Z4868 u8 8) u103 103),Z1444,Z1444⟩,⟨Z2241,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6372 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4358 u60 60) u124 124),(R Z7800 u104 104),(R u16 Z781 16)⟩,⟨(R u93 Z1592 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),Z5716,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R Z6548 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R (R Z6769 u68 68) u98 98),Z88⟩,⟨Z1117,Z4618,Z1117,Z1117⟩,⟨(R Z1920 u103 103),(R Z5318 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),(R Z5968 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3892,(R Z7237 u88 88),(R Z323 u8 8)⟩,⟨Z1349,(R (R Z4784 u8 8) u20 20),Z1349,Z1349⟩,⟨Z2151,(R (R Z5461 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6138 u104 104),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u76 Z546 76),Z4211,(R Z7688 u98 98),(R u76 Z546 76)⟩,⟨(R u93 Z1487 93),(R (R Z4903 u8 8) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2279,(R (R Z5605 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3237,Z6422,Z3237,Z3237⟩⟩,⟨⟨Z901,(R Z4415 u126 126),Z7830,Z901⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5162 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u16 Z2444 16),(R (R Z5740 u60 60) u124 124),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3495,(R Z6572 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R (R Z6831 u68 68) u104 104),(R u65 Z130 65)⟩,⟨Z1158,(R Z4668 u126 126),Z1158,Z1158⟩,⟨Z1950,(R Z5366 u20 20),Z1950,Z1950⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6002 u68 68),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4016 u8 8),(R Z7493 u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1374,(R Z4812 u8 8),Z1374,Z1374⟩,⟨Z2185,Z5493,Z2185,Z2185⟩,⟨Z2965,(R Z6196 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R Z4244 u60 60) u124 124),(R (R Z7741 u98 98) u104 104),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u29 Z1503 29),(R Z5087 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R Z5641 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3300,(R (R Z6462 u88 88) u104 104),Z3300,Z3300⟩⟩,⟨⟨Z936,Z4487,Z936,Z936⟩,⟨Z1765,(R (R Z5184 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2491 49),(R Z5788 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3550,(R Z6606 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z6656,(R u65 Z21 65)⟩,⟨Z1030,(R Z4546 u126 126),Z1030,Z1030⟩,⟨Z1824,Z5249,Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3816,(R (R Z6857 u68 68) u104 104),Z267⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4731 u126 126),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1996,(R (R Z5401 u20 20) u126 126),Z1996,Z1996⟩,⟨Z2754,(R Z6054 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z489 76),Z4148,(R (R Z7570 u88 88) u104 104),(R u76 Z489 76)⟩,⟨Z1411,(R (R Z4847 u8 8) u126 126),Z1411,Z1411⟩,⟨Z2221,Z5535,Z2221,Z2221⟩,⟨Z3041,Z6274,Z3041,Z3041⟩⟩,⟨⟨(R Z721 u80 80),Z4326,(R Z7772 u104 104),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z5116,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3366,Z6514,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,Z6690,(R u1 Z38 1)⟩,⟨Z1096,(R Z4590 u103 103),Z1096,Z1096⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5290 u103 103) u126 126),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2553 113),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,Z3875,(R Z6951 u104 104),Z291⟩,⟨Z1322,(R Z4770 u8 8),Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z5438,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2815 120),Z6090,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z531,(R Z4183 u126 126),(R (R Z7652 u88 88) u104 104),Z531⟩,⟨(R u76 Z1451 76),(R Z4875 u8 8),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2247,(R (R Z5574 u60 60) u124 124),Z2247,Z2247⟩,⟨Z3169,Z6386,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4378,(R Z7806 u104 104),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨Z1606,Z5139,Z1606,Z1606⟩,⟨(R u45 Z2395 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3456,(R Z6556 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z6797 u68 68),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),(R Z4631 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,(R Z5330 u20 20),Z1931,Z1931⟩,⟨(R u113 Z2603 113),(R (R Z5981 u68 68) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,(R Z3984 u8 8),Z7277,Z331⟩,⟨Z1355,(R (R Z4790 u8 8) u20 20),Z1355,Z1355⟩,⟨Z2156,(R (R Z5470 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6150,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z551,Z4220,Z7725,Z551⟩,⟨(R u93 Z1491 93),(R Z5065 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2289 u124 124),Z5612,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3260,Z6430,Z3260,Z3260⟩⟩,⟨⟨Z920,Z4435,Z7843,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5166 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2454 16),Z5746,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3503,Z6582,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3762,(R (R Z6841 u68 68) u98 98),(R (R Z165 u12 12) u20 20)⟩,⟨Z1170,(R (R Z4684 u60 60) u124 124),Z1170,Z1170⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5373 u20 20),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u120 Z2660 120),(R Z6010 u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z406,(R Z4027 u8 8),(R Z7514 u104 104),Z406⟩,⟨Z1383,(R Z4817 u8 8),Z1383,Z1383⟩,⟨Z2189,(R (R Z5500 u60 60) u124 124),Z2189,Z2189⟩,⟨(R (R Z2993 u124 124) u126 126),Z6210,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4250,(R (R Z7745 u98 98) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5094 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R Z6472 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4504 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1787,(R Z5193 u20 20),Z1787,Z1787⟩,⟨(R u49 Z2497 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3570,(R Z6614 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z6664,(R u65 Z25 65)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4551,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1828,(R Z5256 u126 126),Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R (R Z5837 u103 103) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z275,Z3823,(R (R Z6861 u68 68) u104 104),Z275⟩,⟨Z1278,(R Z4753 u8 8),Z1278,Z1278⟩,⟨Z2001,(R (R Z5410 u20 20) u126 126),Z2001,Z2001⟩,⟨(R u120 Z2764 120),(R Z6064 u98 98),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4156,(R Z7594 u98 98),(R u76 Z497 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z4852 u8 8),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2229,(R Z5540 u126 126),Z2229,Z2229⟩,⟨Z3045,(R Z6354 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z750,Z4332,Z7776,Z750⟩,⟨(R u29 Z1568 29),Z5121,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),Z5701,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3375,(R Z6533 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,Z6701,(R u1 Z42 1)⟩,⟨Z1105,Z4596,Z1105,Z1105⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5301 u126 126),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2576 49),Z5931,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z3879,Z7028,Z296⟩,⟨Z1330,(R Z4774 u8 8),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5443,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2822 120),Z6102,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4188,(R (R Z7666 u88 88) u104 104),(R Z536 u12 12)⟩,⟨(R u29 Z1471 29),(R (R Z4882 u8 8) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R (R Z5584 u60 60) u124 124) u126 126),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3182,Z6398,Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4392 u103 103),(R Z7811 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1625 16),(R (R Z5145 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2409 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R Z6560 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R (R Z6810 u68 68) u104 104),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),(R (R Z4644 u103 103) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,(R Z5339 u20 20),Z1937,Z1937⟩,⟨(R u113 Z2613 113),(R Z5986 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,(R Z4004 u8 8),Z7323,Z343⟩,⟨Z1359,(R Z4799 u8 8),Z1359,Z1359⟩,⟨Z2160,(R Z5479 u126 126),Z2160,Z2160⟩,⟨(R u113 Z2927 113),Z6162,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,Z4228,(R (R Z7733 u98 98) u104 104),Z564⟩,⟨(R u93 Z1495 93),(R Z5074 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),Z5624,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3267,Z6440,Z3267,Z3267⟩⟩,⟨⟨Z924,(R (R Z4458 u60 60) u124 124),Z7848,Z924⟩,⟨Z1723,Z5172,Z1723,Z1723⟩,⟨Z2473,(R (R Z5758 u60 60) u124 124),Z2473,Z2473⟩,⟨Z3531,Z6590,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3769,(R (R Z6845 u68 68) u98 98),(R u1 Z195 1)⟩,⟨Z1191,Z4692,Z1191,Z1191⟩,⟨Z1978,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1978,Z1978⟩,⟨(R u120 Z2673 120),(R Z6018 u68 68),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7531 u104 104),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z4824 u8 8) u126 126),Z1394,Z1394⟩,⟨Z2198,(R (R Z5507 u60 60) u124 124),Z2198,Z2198⟩,⟨(R Z2997 u126 126),Z6230,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4273 u20 20),(R Z7749 u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5100 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z5654,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z6482 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z969,Z4518,Z969,Z969⟩,⟨Z1800,(R Z5199 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2507 113),Z5806,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3582,(R Z6620 u104 104),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z6628 u104 104),(R u1 Z8 1)⟩,⟨Z984,Z4534,Z984,Z984⟩,⟨(R Z1817 u103 103),(R (R Z5219 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),(R Z5816 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z6850 u68 68),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R Z4703 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1984,(R Z5385 u20 20),Z1984,Z1984⟩,⟨Z2705,(R Z6026 u68 68),Z2705,Z2705⟩⟩,⟨⟨Z466,(R Z4048 u8 8),(R Z7543 u104 104),Z466⟩,⟨Z1403,(R (R Z4836 u8 8) u126 126),Z1403,Z1403⟩,⟨Z2209,(R Z5524 u103 103),Z2209,Z2209⟩,⟨Z3016,Z6252,Z3016,Z3016⟩⟩,⟨⟨Z688,(R Z4288 u20 20),(R Z7760 u98 98),Z688⟩,⟨(R u93 Z1534 93),Z5106,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,Z6498,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z6676,(R u65 Z30 65)⟩,⟨(R u29 Z1051 29),(R Z4560 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1833,(R (R Z5274 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z284,Z3852,(R Z6869 u68 68),Z284⟩,⟨(R u93 Z1293 93),(R Z4759 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2035,Z5420,Z2035,Z2035⟩,⟨Z2787,Z6074,Z2787,Z2787⟩⟩,⟨⟨Z502,Z4167,Z7625,Z502⟩,⟨Z1440,(R Z4859 u8 8),Z1440,Z1440⟩,⟨Z2238,(R (R Z5556 u60 60) u124 124),Z2238,Z2238⟩,⟨(R Z3050 u124 124),(R Z6369 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4340 u103 103),Z7796,(R Z774 u80 80)⟩,⟨(R u93 Z1583 93),(R Z5130 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,Z5710,Z2382,Z2382⟩,⟨Z3417,(R Z6542 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R Z6755 u68 68),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z4612 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u45 Z1886 45),(R Z5312 u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2587 49),(R Z5960 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z315,Z3884,Z7165,Z315⟩,⟨Z1342,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1342,Z1342⟩,⟨Z2145,(R Z5456 u103 103),Z2145,Z2145⟩,⟨(R u120 Z2868 120),Z6126,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z543 76),Z4204,(R Z7685 u88 88),(R u76 Z543 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z5599,Z2273,Z2273⟩,⟨Z3233,Z6416,Z3233,Z3233⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4410 u60 60) u124 124),(R Z7817 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z5158,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2424 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3489,(R Z6566 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R (R Z6828 u68 68) u88 88),(R u65 Z127 65)⟩,⟨Z1154,(R (R Z4663 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1947,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1947,Z1947⟩,⟨Z2628,(R Z5996 u68 68),Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),(R Z4012 u8 8),(R Z7362 u104 104),(R Z352 u103 103)⟩,⟨Z1368,(R Z4806 u8 8),Z1368,Z1368⟩,⟨Z2178,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2178,Z2178⟩,⟨Z2952,Z6190,Z2952,Z2952⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R Z4241 u60 60) u124 124),(R Z7738 u98 98),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1500,(R Z5083 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z5636 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3289 u56 56) u60 60),(R (R Z6456 u88 88) u98 98),(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩,⟨⟨Z932,Z4475,Z932,Z932⟩,⟨Z1735,(R (R Z5180 u60 60) u124 124),Z1735,Z1735⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5780 u60 60) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3545,Z6600,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z6644,(R u1 Z18 1)⟩,⟨Z1017,(R (R Z4542 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1821,Z5242,Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3809,(R Z6854 u68 68),Z247⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4726 u60 60) u124 124),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1990,(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),Z1990,Z1990⟩,⟨Z2734,Z6046,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),Z4131,Z7558,(R Z483 u12 12)⟩,⟨Z1408,(R (R Z4841 u8 8) u103 103),Z1408,Z1408⟩,⟨Z2213,Z5532,Z2213,Z2213⟩,⟨(R Z3020 u60 60),(R Z6262 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4315,(R Z7769 u104 104),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3357,Z6506,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z6682,Z35⟩,⟨(R u93 Z1083 93),(R (R Z4580 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5284,Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z288,Z3868,(R Z6876 u68 68),Z288⟩,⟨Z1310,(R (R Z4766 u8 8) u126 126),Z1310,Z1310⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5428 u60 60) u124 124),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2807,Z6084,Z2807,Z2807⟩⟩,⟨⟨Z524,(R (R Z4178 u60 60) u124 124),(R (R (R Z7644 u88 88) u98 98) u104 104),Z524⟩,⟨(R u76 Z1445 76),(R Z4869 u8 8),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2242,(R (R Z5564 u103 103) u126 126),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6374,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4360 u60 60) u124 124),(R Z7801 u104 104),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),(R Z5136 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),(R Z5717 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,(R Z6550 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R Z6770 u68 68),(R u1 Z89 1)⟩,⟨Z1119,Z4619,Z1119,Z1119⟩,⟨Z1924,(R Z5320 u20 20),Z1924,Z1924⟩,⟨(R u49 Z2591 49),(R Z5974 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z325 u8 8),(R Z3980 u8 8),(R Z7248 u98 98),(R Z325 u8 8)⟩,⟨Z1350,(R (R Z4785 u8 8) u20 20),Z1350,Z1350⟩,⟨Z2152,(R Z5462 u126 126),Z2152,Z2152⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6140 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z547 76),Z4212,(R (R Z7689 u98 98) u104 104),(R u76 Z547 76)⟩,⟨(R u93 Z1488 93),(R Z5057 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u76 Z2281 76),(R Z5606 u126 126),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3242,Z6424,Z3242,Z3242⟩⟩,⟨⟨(R Z906 u20 20),Z4418,Z7831,(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5163 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2450 16),Z5742,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3496,Z6576,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3756,(R Z6834 u68 68),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1160,Z4671,Z1160,Z1160⟩,⟨Z1970,(R Z5368 u20 20),Z1970,Z1970⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6004 u68 68),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4020 u8 8) u103 103),(R (R Z7504 u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1377,(R Z4814 u8 8),Z1377,Z1377⟩,⟨(R Z2186 u98 98),Z5494,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2966,Z6198,Z2966,Z2966⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R Z4246 u126 126),(R (R Z7742 u98 98) u104 104),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u29 Z1504 29),Z5088,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z5642,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u120 Z3310 120),(R (R Z6464 u88 88) u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z953,Z4495,Z953,Z953⟩,⟨Z1770,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2492 49),(R Z5791 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3553,(R Z6608 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z6658,(R u65 Z22 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4547 u126 126),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1825,(R Z5250 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R Z5831 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3817,(R (R Z6858 u68 68) u104 104),(R Z269 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4732 u126 126),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1998,(R Z5403 u20 20),Z1998,Z1998⟩,⟨(R Z2755 u56 56),(R Z6056 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z491,Z4151,(R Z7577 u88 88),Z491⟩,⟨Z1412,(R Z4849 u8 8),Z1412,Z1412⟩,⟨Z2223,Z5536,Z2223,Z2223⟩,⟨Z3042,Z6278,Z3042,Z3042⟩⟩,⟨⟨Z722,Z4327,(R Z7773 u104 104),Z722⟩,⟨(R u29 Z1565 29),Z5117,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2339 45),(R Z5696 u126 126),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3368,Z6518,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z6692,(R u1 Z39 1)⟩,⟨Z1098,(R Z4591 u103 103),Z1098,Z1098⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z5291 u103 103),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨(R u113 Z2555 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z3876,(R Z6998 u98 98),Z293⟩,⟨Z1323,(R Z4771 u8 8),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R (R Z5440 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2817 120),Z6092,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z532,(R Z4184 u126 126),(R Z7659 u88 88),Z532⟩,⟨(R u76 Z1453 76),(R (R Z4876 u8 8) u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2253,Z5576,Z2253,Z2253⟩,⟨Z3179,Z6388,Z3179,Z3179⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4384,(R Z7807 u104 104),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u16 Z1620 16),(R Z5140 u103 103),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u45 Z2396 45),(R Z5723 u126 126),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3458,(R Z6557 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R (R Z6798 u68 68) u104 104),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1934,(R Z5331 u20 20),Z1934,Z1934⟩,⟨(R u113 Z2604 113),(R (R Z5982 u68 68) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,(R Z3991 u8 8),Z7284,Z332⟩,⟨Z1356,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1356,Z1356⟩,⟨Z2157,(R Z5473 u103 103),Z2157,Z2157⟩,⟨Z2893,Z6154,Z2893,Z2893⟩⟩,⟨⟨Z555,(R Z4223 u103 103),Z7730,Z555⟩,⟨(R u93 Z1492 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3261,Z6432,Z3261,Z3261⟩⟩,⟨⟨Z921,(R Z4439 u103 103),Z7844,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2455 16),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3505,Z6584,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3763,(R (R Z6842 u68 68) u98 98),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1172,(R Z4687 u126 126),Z1172,Z1172⟩,⟨(R Z1974 u104 104),(R (R Z5374 u20 20) u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2661 120),(R Z6012 u68 68),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4030 u8 8),(R Z7522 u98 98),(R u1 Z408 1)⟩,⟨Z1386,(R (R Z4818 u8 8) u103 103),Z1386,Z1386⟩,⟨Z2191,(R Z5501 u126 126),Z2191,Z2191⟩,⟨(R (R Z2994 u124 124) u126 126),Z6214,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4251,(R (R Z7746 u98 98) u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),Z5095,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z6474 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z960 u20 20),(R Z4507 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1788,(R Z5194 u20 20),Z1788,Z1788⟩,⟨(R u49 Z2498 49),(R Z5800 u126 126),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3575,(R Z6616 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,Z6666,(R u65 Z26 65)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4552,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1829,Z5261,Z1829,Z1829⟩,⟨(R u49 Z2525 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3825,(R (R Z6862 u68 68) u104 104),Z276⟩,⟨(R u93 Z1281 93),(R Z4755 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2002,(R Z5411 u20 20),Z2002,Z2002⟩,⟨(R u120 Z2772 120),Z6066,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4159 u103 103),(R Z7597 u104 104),(R u76 Z498 76)⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z4854 u8 8),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨Z2231,Z5542,Z2231,Z2231⟩,⟨(R Z3046 u124 124),Z6358,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z767,Z4334,Z7779,Z767⟩,⟨(R u29 Z1569 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3382,(R Z6534 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,Z6704,(R u1 Z43 1)⟩,⟨Z1106,Z4599,Z1106,Z1106⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R Z5304 u60 60) u124 124),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨(R u49 Z2577 49),Z5939,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z297,Z3880,Z7029,Z297⟩,⟨Z1335,(R Z4775 u8 8),Z1335,Z1335⟩,⟨Z2133,Z5448,Z2133,Z2133⟩,⟨Z2828,Z6106,Z2828,Z2828⟩⟩,⟨⟨(R Z537 u12 12),(R Z4190 u20 20),(R Z7672 u88 88),(R Z537 u12 12)⟩,⟨(R u29 Z1472 29),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5585 u60 60) u124 124),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3183,(R Z6402 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4395,(R Z7812 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1626 16),(R Z5146 u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2411 109),(R (R Z5730 u103 103) u126 126),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3465,(R Z6561 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R (R (R Z6819 u68 68) u88 88) u98 98),(R u1 Z103 1)⟩,⟨Z1148,(R Z4647 u103 103),Z1148,Z1148⟩,⟨Z1940,(R Z5342 u20 20),Z1940,Z1940⟩,⟨(R u113 Z2614 113),(R Z5988 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4006 u8 8),(R (R Z7335 u88 88) u104 104),(R Z348 u103 103)⟩,⟨Z1360,(R Z4800 u8 8),Z1360,Z1360⟩,⟨Z2161,Z5480,Z2161,Z2161⟩,⟨(R u113 Z2933 113),Z6178,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4231,(R Z7734 u98 98),(R u76 Z594 76)⟩,⟨(R u93 Z1496 93),(R Z5077 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),(R Z5627 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3268,Z6442,Z3268,Z3268⟩⟩,⟨⟨Z926,(R (R Z4459 u60 60) u124 124),Z7849,Z926⟩,⟨Z1729,Z5173,Z1729,Z1729⟩,⟨(R Z2482 u104 104),Z5760,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3533,Z6592,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3773,(R (R Z6846 u68 68) u98 98),(R u1 Z200 1)⟩,⟨Z1192,(R (R Z4698 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1980,(R (R Z5380 u20 20) u126 126),Z1980,Z1980⟩,⟨(R Z2678 u124 124),(R Z6020 u68 68),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4043 u8 8) u126 126),(R Z7539 u104 104),(R u65 Z446 65)⟩,⟨Z1395,(R Z4827 u8 8),Z1395,Z1395⟩,⟨Z2199,(R Z5508 u126 126),Z2199,Z2199⟩,⟨(R (R Z2998 u124 124) u126 126),Z6231,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4276 u20 20),(R Z7751 u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5101,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R Z5655 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R Z6486 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z970,Z4519,Z970,Z970⟩,⟨(R Z1812 u103 103),(R (R Z5200 u20 20) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3583,(R Z6621 u104 104),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34702 ok34702)
