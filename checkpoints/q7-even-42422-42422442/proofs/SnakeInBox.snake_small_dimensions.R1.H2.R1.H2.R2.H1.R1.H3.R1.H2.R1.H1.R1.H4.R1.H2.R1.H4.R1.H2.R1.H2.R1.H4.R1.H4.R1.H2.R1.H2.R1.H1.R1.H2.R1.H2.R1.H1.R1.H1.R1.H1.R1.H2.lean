import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26043 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 138552693194836) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575901) (lf 2097184) (lf 4362575901) (lf 4362575901)) (lf 1876069)) (node (node (lf 1006739467) (lf 112159850332176) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 792724804284579878) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736550504451858438) (lf 1153022671488221232) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 139104127639725)) (node (node (lf 9731956877) (lf 9297915703657241051164) (lf 9731956877) (lf 9731956877)) (node (lf 97318390276241) (lf 8707691942095406694412) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 9003074071839315427408) (lf 1712209) (lf 1712209)) (lf 2072701)) (node (node (lf 963870386017198226) (lf 1671244) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651826838) (lf 107762206408726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778315) (lf 3522857))) (node (node (node (lf 4630814725) (lf 7822104113566684741648) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 85221680873486) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16980091053) (lf 1153018272636338212) (lf 16980091053) (lf 16980091053)) (lf 15906676901)) (node (node (lf 81000834017446539126980612) (lf 95667712540696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 936849887965347896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 107764488110136) (lf 13490512069) (lf 13490512069)) (lf 7986913395)) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177462849682) (lf 936826793187606542) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 114912656949392) (lf 17248936159)) (node (node (lf 237595) (lf 7527055300772736909352) (lf 237595) (lf 237595)) (node (lf 31339638497305) (lf 792724797103849504) (lf 31339638497305) (lf 31339638497305)) (lf 8389402717) (lf 3375425))) (node (node (node (lf 1171591) (lf 109960827043856) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 936833944576983060) (lf 11879653543) (lf 11879653543)) (node (lf 11806208975238779568176) (lf 96768163708966) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040911047)) (node (node (lf 112711552835717) (lf 94568200896536) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 15570526312) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 108864805060676) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576181)) (node (node (lf 117108525670547) (lf 116559775957036) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 8560226076996030562318) (lf 101716973625493) (lf 101716973625493)) (lf 12544308438262509879364) (lf 3350935)) (node (node (lf 18143888220177) (lf 9298113868637915480104) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115288604825) (lf 140749299908640) (lf 106115288604825) (lf 106115288604825)) (lf 14832738461) (lf 3359055))) (node (node (node (lf 10268844165) (lf 7379481334988652527632) (lf 10268844165) (lf 10268844165)) (node (lf 11611234443) (lf 107762541953056) (lf 11611234443) (lf 11611234443)) (node (lf 11953940561512800755716) (lf 8781587019075087368230) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 128108407095464)) (node (node (lf 95667176464518) (lf 94568469331996) (lf 95667176464518) (lf 95667176464518)) (node (lf 26941189333009) (lf 936825693675978764) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306155323533) (lf 9076734941847163109446) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575)) (node (node (lf 7822230220957683957892) (lf 138550545711156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 8560081965106489327636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 47834326425623) (lf 3440925)) (node (node (lf 99517413531813) (lf 105565196386356) (lf 99517413531813) (lf 99517413531813)) (node (lf 417835) (lf 13288128544) (lf 417835) (lf 417835)) (lf 141302345490641) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 85221546655756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8389107765) (lf 1071986461069115424) (lf 8389107765) (lf 8389107765)) (lf 7047258149)) (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 936839992360697894) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200129735) (lf 8781587024572645507120) (lf 126458200129735) (lf 126458200129735)) (lf 130307497500845)) (node (node (lf 14026940557) (lf 7379508363183486566428) (lf 14026940557) (lf 14026940557)) (node (lf 797232803100295312) (lf 114358605185036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510223433) (lf 129757942218856) (lf 6510223433) (lf 6510223433)) (lf 14020088513050138345532)) (node (node (lf 18143619768341) (lf 1753174) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813353) (lf 127553416003606) (lf 31339772813353) (lf 31339772813353)) (lf 1810635) (lf 3178801))) (node (node (node (lf 1613957) (lf 6198808649475800924176) (lf 1613957) (lf 1613957)) (node (lf 57727112241189) (lf 828747553117241358) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592311) (lf 7305793448880598712356) (lf 4362592311) (lf 4362592311)) (lf 9003074085041038983332)) (node (node (lf 112709673787531) (lf 112160387203096) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060943) (lf 891820488761327684) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399365) (lf 8560226100085774745656) (lf 14027399365) (lf 14027399365)) (lf 16577880275)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 140747018076174) (lf 64324987297813) (lf 64324987297813)) (lf 1728595) (lf 140753998954686)) (node (node (lf 1286173) (lf 6715425583125804515368) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 11140382752) (lf 4362543145) (lf 4362543145)) (lf 6241820701) (lf 3506497))) (node (node (node (lf 10134610055) (lf 1179664) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 738675561106538518) (lf 101716705222821) (lf 101716705222821)) (node (lf 11806208974138999439392) (lf 1153018272770555942) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15503777959)) (node (node (lf 7527046280383705464964) (lf 7379508360984463310872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 140753058881640) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 9002947964452679057476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664330421)) (node (node (lf 117108525703317) (lf 138550008840236) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859460757) (lf 129751902421006) (lf 134702859460757) (lf 134702859460757)) (lf 117112149942421) (lf 3244301)) (node (node (lf 53328528777233) (lf 98967589650476) (lf 53328528777233) (lf 53328528777233)) (node (lf 833265998702641304) (lf 12348489760) (lf 833265998702641304) (lf 833265998702641304)) (lf 6510338135) (lf 3424597))) (node (node (node (lf 13490135173) (lf 95667175669776) (lf 13490135173) (lf 13490135173)) (node (lf 15771984011) (lf 127553751547936) (lf 15771984011) (lf 15771984011)) (node (lf 125907840344261) (lf 127554489745446) (lf 125907840344261) (lf 125907840344261)) (lf 15906726091)) (node (node (lf 26939175854093) (lf 112160655638556) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 1071933684510359564) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 130855172161606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577781975)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 114359142055956) (lf 135802505339063) (lf 135802505339063)) (lf 118211661586583) (lf 3178789)) (node (node (lf 125906229469349) (lf 112162266251316) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548459) (lf 140750776483872) (lf 1548459) (lf 1548459)) (lf 140752589668572) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 828747552983023628) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559221) (lf 8560036937906308562980) (lf 12953559221) (lf 12953559221)) (lf 7852564517)) (node (node (lf 1155085) (lf 6420169582758764707864) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 828759098861748272) (lf 130304007577741) (lf 130304007577741)) (node (lf 126458200121478) (lf 129754184122416) (lf 126458200121478) (lf 126458200121478)) (lf 1135037413930401964)) (node (node (lf 1543675923) (lf 7822284264148849655836) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 135249326424076) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 135255768875116) (lf 44535388905489) (lf 44535388905489)) (lf 1153060609204256988)) (node (node (lf 10330428900450345598996) (lf 6420241649148895789096) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558553) (lf 792723697592205344) (lf 35737953558553) (lf 35737953558553)) (lf 1826971) (lf 3424565))) (node (node (node (lf 11074183301) (lf 7526974222785304559632) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061861) (lf 10403037198) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 129753378816036) (lf 12953575599) (lf 12953575599)) (lf 7449927719)) (node (node (lf 86321394720901) (lf 1245208) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169894) (lf 1071964473856475204) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 630859) (lf 127555697705016) (lf 630859) (lf 630859)) (lf 2007157)) (node (node (lf 83417800140907063963435012) (lf 116559507521576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568007182266614972436) (lf 7674638246268285353998) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16309199059) (lf 17249050817)) (node (node (lf 85837127663781805736280076) (lf 7084369471799921393704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 101717107974313) (lf 140748628738080) (lf 101717107974313) (lf 101717107974313)) (lf 15101305045) (lf 3227973))) (node (node (node (lf 13355901063) (lf 7527028265980833103888) (lf 13355901063) (lf 13355901063)) (node (lf 15637749925) (lf 891797948437413910) (lf 15637749925) (lf 15637749925)) (node (lf 869299194305118384) (lf 8707691956389057855526) (lf 869299194305118384) (lf 869299194305118384)) (lf 7047028777)) (node (node (lf 1140973579) (lf 105563317338136) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959783715651726) (lf 7674485122781442850828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 130855037943876) (lf 130306155323595) (lf 130306155323595)) (lf 1135041812513849524)) (node (node (lf 99516339626117) (lf 116559910174766) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 828743699054985236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 134704470204565) (lf 3326229)) (node (node (lf 53330676293657) (lf 117659287601196) (lf 53330676293657) (lf 53330676293657)) (node (lf 499763) (lf 936856480001851424) (lf 499763) (lf 499763)) (lf 1843423) (lf 3391835))) (node (node (node (lf 13490266257) (lf 9297969740255699828752) (lf 13490266257) (lf 13490266257)) (node (lf 26941055082509) (lf 792723704772952100) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747289221) (lf 8707908129171172032550) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458493610)) (node (node (lf 44533509398543) (lf 138548935098396) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 90169349013516) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854107422429315212) (lf 1153051260267364422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1112522164304265398)) (node (node (lf 118207768879251) (lf 116561118134336) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 134150351650836) (lf 135801968418983) (lf 135801968418983)) (lf 999917328870719638) (lf 3309861)) (node (node (lf 810742502202318980) (lf 105565330604086) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564827) (lf 1071971067906097184) (lf 1564827) (lf 1564827)) (lf 1594336947366314084) (lf 3482023)))) (node (node (node (node (lf 2483134469) (lf 6420151563962208682000) (lf 2483134469) (lf 2483134469)) (node (lf 819750800968704134) (lf 10403020812) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12685058221) (lf 6789194542823244169252) (lf 12685058221) (lf 12685058221)) (lf 15638241477)) (node (node (lf 42334217707533) (lf 85772107743256) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 1044931880975925296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874311) (lf 1153049059767681072) (lf 57729796874311) (lf 57729796874311)) (lf 16040943791)) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 747675606019473422) (lf 16308936883) (lf 16308936883)) (lf 123709085556937) (lf 1139544861982818492)) (node (node (lf 101715094462613) (lf 7822194198753371848744) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655833) (lf 1044925280483049504) (lf 3825655833) (lf 3825655833)) (lf 999920077649821850) (lf 3359035))) (node (node (node (lf 1543626759) (lf 95667175669776) (lf 1543626759) (lf 1543626759)) (node (lf 10920940896786378440740) (lf 747682760227078164) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1564847) (lf 1153049058962374692) (lf 1564847) (lf 1564847)) (lf 16577798375)) (node (node (lf 112710479126669) (lf 7084306412609045069848) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 1071965573368102982) (lf 97318524477583) (lf 97318524477583)) (node (lf 128656552321162) (lf 8707908139066776682552) (lf 128656552321162) (lf 128656552321162)) (lf 8389566517)) (node (node (lf 86321931657363) (lf 95669054717996) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 107761669537806) (lf 99517816152213) (lf 99517816152213)) (lf 16309182611) (lf 3162371)) (node (node (lf 990878240020267148) (lf 105564391079976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107875993) (lf 11811553312) (lf 101717107875993) (lf 101717107875993)) (lf 14832804045) (lf 3539273))) (node (node (node (lf 13490069639) (lf 6641602564839673528336) (lf 13490069639) (lf 13490069639)) (node (lf 8560118009301034123428) (lf 90170355646496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231119024) (lf 108862791794726) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108541542568)) (node (node (lf 96216999387271) (lf 116558433779736) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189365801) (lf 792710503452639244) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871693) (lf 8560226107782356140102) (lf 130305886871693) (lf 130305886871693)) (lf 2023543)) (node (node (lf 6641530511650192507012) (lf 105565196386356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 1098959680723746836) (lf 1499191) (lf 1499191)) (lf 1098995421161226388) (lf 3424537)) (node (node (lf 10773348927599370633253) (lf 117659421818926) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 516147) (lf 1071964470836232224) (lf 516147) (lf 516147)) (lf 1585320401457348640) (lf 3408225))) (node (node (node (lf 900812294115606660) (lf 8265006115321614434320) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 90671650296583557193433100) (lf 11007123492) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1026937276696404100) (lf 7674674293757002055728) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 68726792233005)) (node (node (lf 44533509529617) (lf 6715371533333206204444) (lf 44533509529617) (lf 44533509529617)) (node (lf 106114751783081) (lf 96766418878476) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449747471) (lf 134154378182736) (lf 7449747471) (lf 7449747471)) (lf 7852597305)) (node (node (lf 118209782145171) (lf 112163608428616) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 10066591766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076798001593970114710) (lf 3260711)) (node (node (lf 1026919682631049348) (lf 116561118134336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 855787295240175770) (lf 15838576672) (lf 855787295240175770) (lf 855787295240175770)) (lf 1925351) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 10847144912193109426215) (lf 138552827412566) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8389140541) (lf 1062977062656868384) (lf 8389140541) (lf 8389140541)) (lf 7315726437)) (node (node (lf 9597722763) (lf 116557896908816) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 828753601303609382) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023060679) (lf 107763951239216) (lf 127008023060679) (lf 127008023060679)) (lf 130307900154029)) (node (node (lf 11879456911) (lf 6641602571436743295004) (lf 11879456911) (lf 11879456911)) (node (lf 106114751766673) (lf 107761535320076) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 1153051260938453072) (lf 5436448841) (lf 5436448841)) (lf 14020088513050675347548)) (node (node (lf 963870386017198214) (lf 138552156323916) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 108861718052886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 104576584825608356753915930) (lf 3457325))) (node (node (node (lf 1155205) (lf 83572547584016) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 738675560569667598) (lf 1384489) (lf 1384489)) (node (lf 16980091037) (lf 101166076067876) (lf 16980091037) (lf 16980091037)) (lf 16443547845)) (node (node (lf 81000834017453136196747268) (lf 98966247473176) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 12349300792) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 7674737348549831868472) (lf 128107132035271) (lf 128107132035271)) (lf 16577896691)) (node (node (lf 1220629) (lf 94569274638376) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9529720846) (lf 1482805) (lf 1482805)) (lf 123159329734800) (lf 16577847519)) (node (node (lf 1286299) (lf 7822203205952626606120) (lf 1286299) (lf 1286299)) (node (lf 3825639465) (lf 828753594659684384) (lf 3825639465) (lf 3825639465)) (lf 6510321693) (lf 3408193))) (node (node (node (lf 1237127) (lf 112159850332176) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 10403086356) (lf 128104984289447) (lf 128104984289447)) (node (lf 11806208975238779568160) (lf 8560081975002093977638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040911015)) (node (node (lf 112711552966797) (lf 6715398552731947221016) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971431) (lf 15838576667) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 9002902928456405270596) (lf 44535388872717) (lf 44535388872717)) (lf 134706483601589)) (node (node (lf 117110136283283) (lf 117659287601196) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 8781587005880947834894) (lf 134702591025317) (lf 134702591025317)) (lf 12544308438262509879316) (lf 3449251)) (node (node (lf 35736342732825) (lf 117659019165736) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084382990303170461848) (lf 882806686598234144) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16980353181) (lf 3244369))) (node (node (node (lf 11342585989) (lf 7527055287578597376016) (lf 11342585989) (lf 11342585989)) (node (lf 15772000427) (lf 108862053597216) (lf 15772000427) (lf 15772000427)) (node (lf 11953940565910847266820) (lf 9002947947960004640806) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1925227)) (node (node (lf 95667109314694) (lf 98966515908636) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737416622097) (lf 9395503116) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629957) (lf 1153035867104346182) (lf 130306960629957) (lf 130306960629957)) (lf 13798700558169410289718)) (node (node (lf 7822230220957885309060) (lf 105565330604086) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 101165002326036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 65426780905495) (lf 3473693)) (node (node (lf 95119098552453) (lf 9298023803242437673012) (lf 95119098552453) (lf 95119098552453)) (node (lf 94905178124558540946620442) (lf 1044943972181000224) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 141302345474257) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 738675560435449868) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094009373) (lf 6494001601647080685604) (lf 4094009373) (lf 4094009373)) (lf 7315693637)) (node (node (lf 13624270987) (lf 85772107743256) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 11141341222) (lf 130303739125901) (lf 130303739125901)) (node (lf 117661167575174) (lf 9002947953457562779696) (lf 117661167575174) (lf 117661167575174)) (lf 139104127393965)) (node (node (lf 114910844559501) (lf 98966515908636) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446912544912) (lf 8560226075896518934540) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436416017) (lf 134155988795496) (lf 5436416017) (lf 5436416017)) (lf 114852565098911132447113276)) (node (node (lf 31337759301653) (lf 138552827412566) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 17181098006) (lf 31339772813337) (lf 31339772813337)) (lf 1810587) (lf 3211569))) (node (node (node (lf 10000375941) (lf 6346382602065745772560) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061863) (lf 882790748645785614) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592303) (lf 108862657576996) (lf 4362592303) (lf 4362592303)) (lf 7449944167)) (node (node (lf 95118293049483) (lf 116558433779736) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 936856485035114564) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012101) (lf 8707800052675719594040) (lf 15638012101) (lf 15638012101)) (lf 16577880243)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 90169483231246) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5839167571) (lf 140753462083774)) (node (node (lf 18143888187405) (lf 7084360464600666636328) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543129) (lf 1044926379994693664) (lf 4362543129) (lf 4362543129)) (lf 8389369933) (lf 3522881))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (node (lf 11879653541) (lf 747682760361295894) (lf 11879653541) (lf 11879653541)) (node (lf 141300197744825) (lf 7674674288259443916838) (lf 141300197744825) (lf 141300197744825)) (lf 9076870068535266164902)) (node (node (lf 7527046286980976582794) (lf 7084369463003828371480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7010555477762724118670) (lf 1099008059235991579) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344237589254090412032012) (lf 1153035866970128452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134705544077493)) (node (node (lf 99516071190661) (lf 100067235512366) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 130851414065166) (lf 134702322458773) (lf 134702322458773)) (lf 134704470319253) (lf 3490065)) (node (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 864792845495894168) (lf 1044936275599491104) (lf 864792845495894168) (lf 864792845495894168)) (lf 794719) (lf 3539285))) (node (node (node (lf 13490266245) (lf 9297942718657935556624) (lf 13490266245) (lf 13490266245)) (node (lf 1053937981860438154) (lf 130852286480416) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 112713432342661) (lf 129753513033766) (lf 112713432342661) (lf 112713432342661)) (lf 15906726059)) (node (node (lf 44531361898509) (lf 116558702215196) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416572945) (lf 140746883858444) (lf 35737416572945) (lf 35737416572945)) (node (lf 8117504253868195217548) (lf 134153707094086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577781943)) (node (node (lf 10256777027746147745798) (lf 1490998) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107859607) (lf 8560226080294565445652) (lf 101717107859607) (lf 101717107859607)) (lf 135804116164759) (lf 3195173)) (node (node (lf 99517413499013) (lf 7896161325630509187124) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548443) (lf 13959299104) (lf 1548443) (lf 1548443)) (lf 1153045214564942032) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 5756068777307456864272) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 882790748511567884) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559213) (lf 8707610890496253411364) (lf 12953559213) (lf 12953559213)) (lf 6778560549)) (node (node (lf 24740957888523) (lf 6715317487938654404632) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884133) (lf 891809493645049904) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 130853695766576) (lf 1646665) (lf 1646665)) (lf 1135037413527748780)) (node (node (lf 5570207763) (lf 105563585773596) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 17181016076) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 135256305746036) (lf 53331750395921) (lf 53331750395921)) (lf 1153060609204256956)) (node (node (lf 1261038684137005078) (lf 7084324435803647606824) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543159) (lf 828752495148040224) (lf 4362543159) (lf 4362543159)) (lf 1728715) (lf 3522869))) (node (node (node (lf 13221666949) (lf 85771570872336) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 1044920335231418382) (lf 57727649128485) (lf 57727649128485)) (node (lf 1581247) (lf 130852890460196) (lf 1581247) (lf 1581247)) (lf 7986798631)) (node (node (lf 95117487743109) (lf 138548666662936) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510375) (lf 936857584546742342) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 129754720993336) (lf 15772262603) (lf 15772262603)) (lf 8389566579)) (node (node (lf 83418980840616371656237074) (lf 117659019165736) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568025198314593222676) (lf 96766553096206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14295916691) (lf 17248821441)) (node (node (lf 85837127663780156267462668) (lf 7527091329569755938856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 828759092217905184) (lf 101717107974297) (lf 101717107974297)) (lf 15101305037) (lf 3293509))) (node (node (node (lf 13356032135) (lf 7822176171160722800656) (lf 13356032135) (lf 13356032135)) (node (lf 12416589993) (lf 1044920335768289302) (lf 12416589993) (lf 12416589993)) (node (lf 9445602264933595545776) (lf 9076626837863919976486) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13282128667113555558440)) (node (node (lf 3154255887) (lf 7822320290746845429784) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 666609712812425228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 134153572876356) (lf 114912724082829) (lf 114912724082829)) (lf 1103514964915290292)) (node (node (lf 117108525670533) (lf 117659421818926) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 936830091722489876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1098999269653364932) (lf 3211543)) (node (node (lf 53330676293649) (lf 138550008840236) (lf 53330676293649) (lf 53330676293649)) (node (lf 499755) (lf 13153894432) (lf 499755) (lf 499755)) (lf 1827031) (lf 3490139))) (node (node (node (lf 13490266265) (lf 7084369458605781860368) (lf 13490266265) (lf 13490266265)) (node (lf 59926672416805) (lf 828752501791981604) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276964864197) (lf 9003056034351061729318) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1941613)) (node (node (lf 26940249612301) (lf 6346436651858344083484) (lf 26940249612301) (lf 26940249612301)) (node (lf 97318524526761) (lf 6494001588452941152268) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898083468) (lf 127557308317776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986913385)) (node (node (lf 100615582834823) (lf 123158187999296) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418967) (lf 135249863294996) (lf 135801968418967) (lf 135801968418967)) (lf 1108007568553951382) (lf 3326245)) (node (node (lf 1026919682631073957) (lf 116560447045686) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1466539) (lf 1098992666072973344) (lf 1466539) (lf 1466539)) (lf 1892581) (lf 3252619)))) (node (node (node (node (lf 4630618117) (lf 6715299469142098378768) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531660455) (lf 1044920335097200652) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12685058205) (lf 96768029491236) (lf 12685058205) (lf 12685058205)) (lf 15638241445)) (node (node (lf 42333143932933) (lf 9297861658262689251352) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 1071953478740197424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874309) (lf 1153051258790969392) (lf 57729796874309) (lf 57729796874309)) (lf 16040911023)) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 792711602964267022) (lf 12282388627) (lf 12282388627)) (lf 114912724066449) (lf 17249001711)) (node (node (lf 12416393367) (lf 94569274638376) (lf 12416393367) (lf 12416393367)) (node (lf 35737953542185) (lf 1062939679260966944) (lf 35737953542185) (lf 35737953542185)) (lf 1810525) (lf 3391803))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (node (lf 10920940896786848227364) (lf 792718756500865044) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1581121) (lf 1153051257985663012) (lf 1581121) (lf 1581121)) (lf 15638257863)) (node (node (lf 112711552868493) (lf 7822176175558769311768) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 13959913552) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1153051259327840312) (lf 1679437) (lf 1679437)) (lf 7852433461)) (node (node (lf 99516071190675) (lf 100067101294636) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 7674737325460087685134) (lf 134702322573477) (lf 134702322573477)) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 990895282651873428) (lf 109962437656616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288703145) (lf 1044931877552914464) (lf 106115288703145) (lf 106115288703145)) (lf 16980353237) (lf 3391821))) (node (node (node (lf 11342651527) (lf 7379472327789397770256) (lf 11342651527) (lf 11342651527)) (node (lf 3154485291) (lf 91269867290656) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620096901296) (lf 114360350015526) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1049465172316979368)) (node (node (lf 783705509597364358) (lf 117657945423896) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622125) (lf 828739301008474124) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 8707800060372300988486) (lf 130306155323589) (lf 130306155323589)) (lf 7986896983)) (node (node (lf 7822122132367603810436) (lf 112162266251316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 90169885884436) (lf 31339772698647) (lf 31339772698647)) (lf 9003002017000365523092) (lf 3522841)) (node (node (lf 10773348923201055662084) (lf 138550143057966) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 516139) (lf 1098986069003108384) (lf 516139) (lf 516139)) (lf 12986944728738600452128) (lf 3440993))) (node (node (node (lf 900812294652477572) (lf 105562780467216) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 90673421238059478307651620) (lf 1044925283906158628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026937276964839556) (lf 101166881374256) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13429720636300764741676)) (node (node (lf 82209907429036952849072140) (lf 7527028272577902870556) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 97318524493969) (lf 8560081960708442816524) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449665551) (lf 135253889826896) (lf 7449665551) (lf 7449665551)) (lf 206716105818168)) (node (node (lf 118209782145159) (lf 1638472) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 101165136543766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778333) (lf 3309863)) (node (node (lf 1368103) (lf 9298113881832055013440) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 15972810784) (lf 1548349) (lf 1548349)) (lf 1990887) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 10847144907794660253702) (lf 698136016963354636) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4094074925) (lf 1071984262045827104) (lf 4094074925) (lf 4094074925)) (lf 7852597349)) (node (node (lf 11476770955) (lf 9298113855443775946768) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577771) (lf 882796796832153638) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 108863462883376) (lf 118210990497927) (lf 118210990497927)) (lf 139104127590605)) (node (node (lf 14026940559) (lf 7527046286976412385308) (lf 14026940559) (lf 14026940559)) (node (lf 106114751733905) (lf 7674737324360576057356) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223437) (lf 1153052360450097232) (lf 6510223437) (lf 6510223437)) (lf 14020088513050675347516)) (node (node (lf 963870385950048390) (lf 1736788) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 114359276273686) (lf 1515577) (lf 1515577)) (lf 1827037) (lf 3506477))) (node (node (node (lf 1220741) (lf 9297843639466133225488) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 747682759824424974) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298023808193998979228) (lf 8560118002699601379364) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16443547813)) (node (node (lf 86321394720907) (lf 100065759117336) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189316623) (lf 1044936279022436408) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399367) (lf 108863999754296) (lf 14027399367) (lf 14027399367)) (lf 16443662547)) (node (node (lf 15944596496403) (lf 95668786282536) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638464533) (lf 1044913185855111182) (lf 31339638464533) (lf 31339638464533)) (lf 123159329702032) (lf 140753999085790)) (node (node (lf 1269907) (lf 95668786282536) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 882796790993436704) (lf 3825639449) (lf 3825639449)) (lf 6241820749) (lf 3440961))) (node (node (node (lf 1368199) (lf 116557896908816) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 1044920335634071572) (lf 12416524455) (lf 12416524455)) (node (lf 11806208975238779502624) (lf 8707655927592038826022) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16577781959)) (node (node (lf 6346382602072256233604) (lf 6715425574329711493144) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 15838961772) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 114362363281476) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461525)) (node (node (lf 86321931657349) (lf 123156845821996) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025301) (lf 1153035863346249742) (lf 134702591025301) (lf 134702591025301)) (lf 12544308438262509764628) (lf 3514795)) (node (node (lf 53328528777241) (lf 138549740404776) (lf 53328528777241) (lf 53328528777241)) (node (lf 864792845495992488) (lf 891813885987192864) (lf 864792845495992488) (lf 864792845495992488)) (lf 9298167940976408625308) (lf 3342675))) (node (node (node (lf 13490069637) (lf 7822203192758487072784) (lf 13490069637) (lf 13490069637)) (node (lf 11745452171) (lf 114359611818016) (lf 11745452171) (lf 11745452171)) (node (lf 11953940565911115702276) (lf 9076734924254977064998) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7449976939)) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 1044912086343483404) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793800333) (lf 127556637229126) (lf 121509793800333) (lf 121509793800333)) (lf 16577880279)) (node (node (lf 1237015) (lf 112162400469046) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 107762072190996) (lf 101717107957927) (lf 101717107957927)) (lf 12618104422856248672278) (lf 3490077)) (node (node (lf 125905692598437) (lf 7822320306140008218676) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564861) (lf 1062958370958917664) (lf 1564861) (lf 1564861)) (lf 1153045214564942032) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 747682759690207244) (lf 96218610196615) (lf 96218610196615)) (node (lf 8389107757) (lf 6789149506826970382372) (lf 8389107757) (lf 8389107757)) (lf 7315693605)) (node (node (lf 13624500363) (lf 6198808653873847435288) (lf 13624500363) (lf 13624500363)) (node (lf 97318390243469) (lf 1044926383417786406) (lf 97318390243469) (lf 97318390243469)) (node (lf 126457260597382) (lf 1153035865627951152) (lf 126457260597382) (lf 126457260597382)) (lf 1135037413930598604)) (node (node (lf 14027202705) (lf 9297969746852769595420) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912512144) (lf 127552744914956) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6510223377) (lf 135255500439656) (lf 6510223377) (lf 6510223377)) (lf 141304224719085)) (node (node (lf 31338296188951) (lf 1835104) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825655861) (lf 8707908120375079010326) (lf 3825655861) (lf 3825655861)) (lf 1827027) (lf 3244337))) (node (node (node (lf 11074117765) (lf 6420169578360718196752) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 891797947900542990) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309039) (lf 114360215797796) (lf 4228309039) (lf 4228309039)) (lf 7047274535)) (node (node (lf 112710479093899) (lf 117657945423896) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049777679) (lf 13154607172) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638077641) (lf 8781587028970692018232) (lf 15638077641) (lf 15638077641)) (lf 16309182643)) (node (node (lf 29139004465157) (lf 109962437656616) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 7674593210272011567118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12470512451469814947858) (lf 135255903944894)) (node (node (lf 85837127537679366701088780) (lf 7822230227550390878248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 3825541145) (lf 1062940778772611104) (lf 3825541145) (lf 3825541145)) (lf 6241755165) (lf 3547567))) (node (node (node (lf 13355835527) (lf 6346436645261274316816) (lf 13355835527) (lf 13355835527)) (node (lf 12416524453) (lf 792718756635082774) (lf 12416524453) (lf 12416524453)) (node (lf 106115557171377) (lf 101166210285606) (lf 106115557171377) (lf 106115557171377)) (lf 1908841)) (node (node (lf 7527046286980976582788) (lf 7379517368183718068248) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715651750) (lf 639588115048153100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 127556503011396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135041812513980628)) (node (node (lf 117108257235077) (lf 105564793733166) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 738671705165398036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 134705007206597) (lf 3522833)) (node (node (lf 35736342700049) (lf 7527172396562072010796) (lf 35736342700049) (lf 35736342700049)) (node (lf 864792845361676440) (lf 140749836845088) (lf 864792845361676440) (lf 864792845361676440)) (lf 778327) (lf 3359063))) (node (node (node (lf 11342651537) (lf 7822230214356251344912) (lf 11342651537) (lf 11342651537)) (node (lf 1417261) (lf 17181138976) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 130853024677926) (lf 117111478853765) (lf 117111478853765)) (lf 16040943819)) (node (node (lf 26940249612303) (lf 123155772080156) (lf 26940249612303) (lf 26940249612303)) (node (lf 91880723694654925561987088) (lf 6493992581253686394892) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707800064226900869260) (lf 135253218738246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577650871)) (node (node (lf 84023517546404981246148614) (lf 138550679928886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 127553281785876) (lf 135802102669479) (lf 135802102669479)) (lf 135804116066455) (lf 3227941)) (node (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564851) (lf 1044949469739221024) (lf 1564851) (lf 1564851)) (lf 140752589668560) (lf 3244397)))) (node (node (node (node (lf 80273610948740) (lf 83572547584016) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005875364007) (lf 891797947766325260) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559197) (lf 9002758795676143108132) (lf 12953559197) (lf 12953559197)) (lf 15906709733)) (node (node (lf 24740957921293) (lf 7379400274593406222360) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 936845489918836784) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 135251742343216) (lf 44535120453701) (lf 44535120453701)) (lf 1957999)) (node (node (lf 10134659219) (lf 7527172387765978988572) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 1153055654421626892) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 1153052362329145452) (lf 53331750363153) (lf 53331750363153)) (lf 1153060609204125884)) (node (node (lf 1261038684137005076) (lf 7379472340983537303592) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 31339772715033) (lf 882795691481792544) (lf 31339772715033) (lf 31339772715033)) (lf 1728667) (lf 3359031))) (node (node (node (lf 13221798021) (lf 92368640737296) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 1071941932995690510) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292335) (lf 135250937036836) (lf 12819292335) (lf 12819292335)) (lf 6912794663)) (node (node (lf 112709673787525) (lf 6641584554839210524696) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221931) (lf 13288824902) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 134152767569976) (lf 13758980235) (lf 13758980235)) (lf 8389566565)) (node (node (lf 83418980840614172431630340) (lf 1376296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 8560081961807954444302) (lf 101716973740197) (lf 101716973740197)) (lf 16309215443) (lf 141304224555201)) (node (node (lf 121506572181645) (lf 100066832859176) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719529) (lf 882802288551657504) (lf 106115288719529) (lf 106115288719529)) (lf 16980386013) (lf 3342661))) (node (node (node (lf 10268844167) (lf 9297915697060171284496) (lf 10268844167) (lf 10268844167)) (node (lf 15637815465) (lf 1071941933532561430) (lf 15637815465) (lf 15637815465)) (node (lf 1153027620231151800) (lf 7305793449980110340134) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108474212521)) (node (node (lf 3154239495) (lf 109961363914776) (lf 3154239495) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 738667307118886924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 1153051260133146692) (lf 130305886871749) (lf 130305886871749)) (lf 9298262528114529304756)) (node (node (lf 117110136348821) (lf 1425454) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 9932374036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 990909030104334484) (lf 3277079)) (node (node (lf 1351717) (lf 105564793733166) (lf 1351717) (lf 1351717)) (node (lf 499739) (lf 1044942872669356064) (lf 499739) (lf 499739)) (lf 1843297) (lf 3318163))) (node (node (node (lf 756688309946728580) (lf 7379562399781945344016) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 59926672416781) (lf 882795697320525860) (lf 59926672416781) (lf 59926672416781)) (node (lf 954875284611965060) (lf 1153049059096592422) (lf 954875284611965060) (lf 954875284611965060)) (lf 68726792478765)) (node (node (lf 44532435656717) (lf 6420223628153316507676) (lf 44532435656717) (lf 44532435656717)) (node (lf 106114751783085) (lf 6789194529629104635916) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747527) (lf 129756331606096) (lf 7449747527) (lf 7449747527)) (lf 7986913337)) (node (node (lf 118207768879239) (lf 1572928) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505322663) (lf 9076843000750429503508) (lf 135802505322663) (lf 135802505322663)) (lf 1108003719927611542) (lf 3162407)) (node (node (lf 1026915284316102788) (lf 138550679928886) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1466523) (lf 140751447654432) (lf 1466523) (lf 1466523)) (lf 1925349) (lf 3277175)))) (node (node (node (node (lf 2483200005) (lf 7084234350616960499728) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583082487942) (lf 1071941932861472780) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16980091061) (lf 8560081973902582349860) (lf 16980091061) (lf 16980091061)) (lf 16443613413)) (node (node (lf 42334217805837) (lf 92369177608216) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 882806692436803640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1477224663142154308) (lf 7305793459875714990136) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 131407344877742)) (node (node (lf 14161207443) (lf 9298113862040845713436) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 828740400520101902) (lf 16308953267) (lf 16308953267)) (lf 123709085556881) (lf 17249001695)) (node (node (lf 12416393365) (lf 9297933724652820332584) (lf 12416393365) (lf 12416393365)) (node (lf 35737953542169) (lf 1098968476816801824) (lf 35737953542169) (lf 35737953542169)) (lf 6510321749) (lf 3440955))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (node (lf 97318121824421) (lf 882790749048438804) (lf 97318121824421) (lf 97318121824421)) (node (lf 35737953509409) (lf 6789194543922755797030) (lf 35737953509409) (lf 35737953509409)) (lf 15638257831)) (node (node (lf 95118293049477) (lf 9297915701458217795608) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458762415) (lf 1044949473161969744) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388921925) (lf 1153055657374416952) (lf 44535388921925) (lf 44535388921925)) (lf 68727329169461)) (node (node (lf 117108257235091) (lf 105564659515436) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 108861181181966) (lf 134702322573461) (lf 134702322573461)) (lf 1744981) (lf 3219847)) (node (node (lf 990895282651873420) (lf 7822338313941447966760) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703129) (lf 1062946276330831904) (lf 106115288703129) (lf 106115288703129)) (lf 14832803997) (lf 3457357))) (node (node (node (lf 13490135175) (lf 7527046280379342618640) (lf 13490135175) (lf 13490135175)) (node (lf 7181033515) (lf 96767425511456) (lf 7181033515) (lf 7181033515)) (node (lf 1613893) (lf 8560226090190170095654) (lf 1613893) (lf 1613893)) (lf 1049465172316979368)) (node (node (lf 79174434898054) (lf 138548666662936) (lf 79174434898054) (lf 79174434898054)) (node (lf 26941189365777) (lf 882782497342226444) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724033677) (lf 8781587036667273412678) (lf 114912724033677) (lf 114912724033677)) (lf 7986896951)) (node (node (lf 7822230220957885309074) (lf 116560312827956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 91269397528596) (lf 65424767508519) (lf 65424767508519)) (lf 1098999269653250196) (lf 3375389)) (node (node (lf 10773348927599102173188) (lf 7084369478396991160372) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 516123) (lf 140750642249760) (lf 516123) (lf 516123)) (lf 1585320401457250336) (lf 3473761))) (node (node (node (lf 900812294652559494) (lf 7527172381168909221904) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 90673421184014633310388236) (lf 1071946881670430756) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630279) (lf 8560118009296671146032) (lf 1630279) (lf 1630279)) (lf 110016824868412175078228012)) (node (node (lf 10035389090458612408334) (lf 7822176177757792567324) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 106114751783057) (lf 8707655913298387664908) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322920488879407054918) (lf 17181573200) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 206715971502136)) (node (node (lf 819738705199775878) (lf 116561923440716) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 9002839852772854530070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761883) (lf 3326247)) (node (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 16375513120) (lf 4362575925) (lf 4362575925)) (lf 1990891) (lf 3539321))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3416479) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144912192706764806) (lf 698139315498287116) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4094074909) (lf 140753058463776) (lf 4094074909) (lf 4094074909)) (lf 7047258181)) (node (node (lf 13624254603) (lf 117657408552976) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 891803996086911014) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044231) (lf 114361021104176) (lf 127008023044231) (lf 127008023044231)) (lf 139104127590573)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544936) (lf 108861046964236) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436448785) (lf 1153055658985029712) (lf 5436448785) (lf 5436448785)) (lf 14020088513050675216444)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 8560226081394077073430) (lf 35737953558581) (lf 35737953558581)) (lf 1810643) (lf 3359023))) (node (node (node (lf 1351813) (lf 85771570872336) (lf 1351813) (lf 1351813)) (node (lf 31338833174565) (lf 792718756098211854) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 8707691955289546227748) (lf 1564735) (lf 1564735)) (lf 15369543845)) (node (node (lf 95117487743115) (lf 105563317338136) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060967) (lf 1071957876786708536) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012103) (lf 114361557975096) (lf 15638012103) (lf 15638012103)) (lf 16443662515)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 1071934784021987342) (lf 64325255864357) (lf 64325255864357)) (lf 1008921229187940496) (lf 140753999085758)) (node (node (lf 1269899) (lf 9297942731852075089960) (lf 1269899) (lf 1269899)) (node (lf 35737953443865) (lf 936839987327189024) (lf 35737953443865) (lf 35737953443865)) (lf 8389369941) (lf 3473729))) (node (node (node (lf 1630343) (lf 123154966773776) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 140747891441684) (lf 15637749927) (lf 15637749927)) (node (lf 11806208975238511067168) (lf 9002803832771928522790) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16577781927)) (node (node (lf 7526974222789667537028) (lf 7084360455804573614104) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458746023) (lf 1071984265065775208) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 8707800059272789360708) (lf 59928551661581) (lf 59928551661581)) (lf 139104664461493)) (node (node (lf 99516339658901) (lf 1409068) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 127552879132686) (lf 103915996881045) (lf 103915996881045)) (lf 134704470319301) (lf 3547567)) (node (node (lf 35736342732817) (lf 95669054717996) (lf 35736342732817) (lf 35736342732817)) (node (lf 864792845495992472) (lf 936849882931986464) (lf 864792845495992472) (lf 864792845495992472)) (lf 1826911) (lf 3391829))) (node (node (node (lf 11342651525) (lf 7895990169053459496976) (lf 11342651525) (lf 11342651525)) (node (lf 15772016811) (lf 1269792) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 1153035864956862502) (lf 117111747322053) (lf 117111747322053)) (lf 16040960235)) (node (node (lf 18143082831885) (lf 105563585773596) (lf 18143082831885) (lf 18143082831885)) (node (lf 26941055115281) (lf 1062926485121400844) (lf 26941055115281) (lf 26941055115281)) (node (lf 130305886822541) (lf 129755660517446) (lf 130305886822541) (lf 130305886822541)) (lf 16577880247)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669491) (lf 108861583835156) (lf 135802102669491) (lf 135802102669491)) (lf 135804116164807) (lf 3522845)) (node (node (lf 99517145063557) (lf 109963242962996) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548467) (lf 1071965570347876384) (lf 1548467) (lf 1548467)) (lf 123709958095056) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 792718755963994124) (lf 127005338443943) (lf 127005338443943)) (node (lf 8389107741) (lf 91270471270436) (lf 8389107741) (lf 8389107741)) (lf 7852564549)) (node (node (lf 7453250302387237781643) (lf 6346382606463792283672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1071947981182058534) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575462789254) (lf 127555160834096) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1067481769849749676)) (node (node (lf 936845489248256140) (lf 100066027552796) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 864788446778294416) (lf 129751768203276) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750395977) (lf 134156257230956) (lf 53331750395977) (lf 53331750395977)) (lf 141304224719037)) (node (node (lf 31338296188949) (lf 2064508) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953558569) (lf 747687700647411744) (lf 35737953558569) (lf 35737953558569)) (lf 1827019) (lf 3391797))) (node (node (node (lf 13221601413) (lf 7379400270195359711248) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 936833944174329870) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575607) (lf 127554355527716) (lf 12953575607) (lf 12953575607)) (lf 7986864231)) (node (node (lf 112711552835723) (lf 123155503644696) (lf 112711552835723) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 1044942876092203076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044949476249747652) (lf 1153035866164822072) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1108019665060905138)) (node (node (lf 46732801187861) (lf 112161460944936) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 91268994875406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14430150867) (lf 17249050849)) (node (node (lf 85837127663781805736280084) (lf 9297969753449839362088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288719541) (lf 1071947978161569824) (lf 106115288719541) (lf 106115288719541)) (lf 8389369885) (lf 3195205))) (node (node (node (lf 11208417415) (lf 6420223621556246741008) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 882790749182656534) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197695665) (lf 8560118003799113007142) (lf 141300197695665) (lf 141300197695665)) (lf 7047274569)) (node (node (lf 1171471) (lf 7379562404179991855128) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 6493893502061884063756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 129755526299716) (lf 114912724082885) (lf 114912724082885)) (lf 1135041812513980596)) (node (node (lf 117110136316053) (lf 112161863598126) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 792714901499150356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 121510330671253) (lf 3277077)) (node (node (lf 53328528744465) (lf 116559775957036) (lf 53328528744465) (lf 53328528744465)) (node (lf 516157) (lf 891820483057057824) (lf 516157) (lf 516157)) (lf 15101321431) (lf 3359067))) (node (node (node (lf 13490135185) (lf 98965710602256) (lf 13490135185) (lf 13490135185)) (node (lf 59926403964965) (lf 747687708499165220) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377247941) (lf 135251071254566) (lf 125908377247941) (lf 125908377247941)) (lf 16040943787)) (node (node (lf 44532435656719) (lf 1277980) (lf 44532435656719) (lf 44532435656719)) (node (lf 11215841098488869093392) (lf 6789140486433576091660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898132620) (lf 17181491270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805189939383)) (node (node (lf 100615582834835) (lf 112163071557696) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 129752305074196) (lf 135802102669463) (lf 135802102669463)) (lf 1108007568553951430) (lf 3260709)) (node (node (lf 125905692565637) (lf 7379562420672666271798) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564843) (lf 1062963868517138464) (lf 1564843) (lf 1564843)) (lf 140752589652176) (lf 3285391)))) (node (node (node (node (lf 1409392645) (lf 6346364587667236257808) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427527) (lf 936833944040112140) (lf 127005338427527) (lf 127005338427527)) (node (lf 16980123837) (lf 1153012775078117412) (lf 16980123837) (lf 16980123837)) (lf 16443580645)) (node (node (lf 42333143965709) (lf 7526974227183351070744) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 11812429872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 17181311024) (lf 57729259987013) (lf 57729259987013)) (lf 7449927727)) (node (node (lf 12013707411) (lf 7822320292945868685340) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 675618011578810382) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 1153055660864077932) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1153060608667254972)) (node (node (lf 10268893333) (lf 7527046293573482151976) (lf 10268893333) (lf 10268893333)) (node (lf 3825655849) (lf 11006148640) (lf 3825655849) (lf 3825655849)) (lf 1663131) (lf 3408183))) (node (node (node (lf 1105927) (lf 94567664025616) (lf 1105927) (lf 1105927)) (node (lf 57728186064937) (lf 738675560972320788) (lf 57728186064937) (lf 57728186064937)) (node (lf 1564855) (lf 8707908128071660404772) (lf 1564855) (lf 1564855)) (lf 16040927463)) (node (node (lf 95118293082253) (lf 6715371531134182948888) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015240155303) (lf 1044943975603830854) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 135252279214136) (lf 15772246155) (lf 15772246155)) (lf 8389566549)) (node (node (lf 83418980840616371656237060) (lf 138549740404776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025331) (lf 101164599672846) (lf 134702591025331) (lf 134702591025331)) (lf 14430134419) (lf 141304157438144)) (node (node (lf 846763051944411276) (lf 7527136365566029725736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719513) (lf 936845484885409824) (lf 106115288719513) (lf 106115288719513)) (lf 15101304989) (lf 3211591))) (node (node (node (lf 11342585991) (lf 6420241635954756255760) (lf 11342585991) (lf 11342585991)) (node (lf 15637881001) (lf 140747891458070) (lf 15637881001) (lf 15637881001)) (node (lf 1153027620231151792) (lf 107763280150566) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 128108541542600)) (node (node (lf 96216999387275) (lf 7822338305145354944536) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 747674506507845644) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 114362497499206) (lf 112713566560397) (lf 112713566560397)) (lf 1135041811574325428)) (node (node (lf 117110136283269) (lf 100067638165556) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 1044916484389994516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1098999269653364884) (lf 3408153)) (node (node (lf 29140078370853) (lf 116559910174766) (lf 29140078370853) (lf 29140078370853)) (node (lf 1007677) (lf 1062957271447273504) (lf 1007677) (lf 1007677)) (lf 1585320401457348688) (lf 3375457))) (node (node (node (lf 900803498022584452) (lf 7527136352371890192400) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 59926403915789) (lf 891802896575283236) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026932878649892996) (lf 1153051258119880742) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 68726792429613)) (node (node (lf 44533509398541) (lf 6641584557038233780252) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526737) (lf 7674638245168773726220) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436399631) (lf 130855843250256) (lf 5436399631) (lf 5436399631)) (lf 7986815033)) (node (node (lf 118209782161559) (lf 138551351017536) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 936831191234117654) (lf 135801968320663) (lf 135801968320663)) (lf 1108007568553853078) (lf 3211559)) (node (node (lf 1026919682362613892) (lf 109964048269376) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1400987) (lf 15570108448) (lf 1400987) (lf 1400987)) (lf 1990885) (lf 3408249)))) (node (node (node (node (lf 4630683653) (lf 7526956208386795044880) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981128999046) (lf 698140415144149006) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12684992669) (lf 8707655926492527198244) (lf 12684992669) (lf 12684992669)) (lf 15906676933)) (node (node (lf 81000833945388945089052676) (lf 94568200896536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 891813891691561016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 7674728341350577111096) (lf 114912455614661) (lf 114912455614661)) (lf 1990771)) (node (node (lf 14161436819) (lf 117658213859356) (lf 14161436819) (lf 14161436819)) (node (lf 16308920467) (lf 882783596853854222) (lf 16308920467) (lf 16308920467)) (lf 123709085524113) (lf 17249001663)) (node (node (lf 101165338640532) (lf 7379481348182792060968) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362543157) (lf 140748494503968) (lf 4362543157) (lf 4362543157)) (lf 6510321741) (lf 3350935))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (node (lf 11342766245) (lf 891797948303196180) (lf 11342766245) (lf 11342766245)) (node (lf 96716463925156082222497824) (lf 7674638259462424887334) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16577847527)) (node (node (lf 112710479093893) (lf 6715389545532692463640) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221903) (lf 1071971070926241872) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 7674737355146901635140) (lf 59928551710789) (lf 59928551710789)) (lf 139104664576213)) (node (node (lf 99516339626131) (lf 112161729380396) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 114358739402766) (lf 103916265447589) (lf 103916265447589)) (lf 64327135043605) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 116559507521576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101716973658265) (lf 1071953475719790624) (lf 101716973658265) (lf 101716973658265)) (lf 16980353229) (lf 3490125))) (node (node (node (lf 13490266247) (lf 94567664025616) (lf 13490266247) (lf 13490266247)) (node (lf 11745468587) (lf 101165472088096) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 8707800042780114944038) (lf 46734412161093) (lf 46734412161093)) (lf 128108541313192)) (node (node (lf 95667176464522) (lf 92369446043676) (lf 95667176464522) (lf 95667176464522)) (node (lf 35737416622121) (lf 891789696731185164) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510062301325) (lf 9002947965552190685254) (lf 121510062301325) (lf 121510062301325)) (lf 7986798647)) (node (node (lf 7822230218758660702340) (lf 1474612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 8560036929110215540756) (lf 65424633159703) (lf 65424633159703)) (lf 1761367) (lf 3391773)) (node (node (lf 10773348927599370608644) (lf 7822284277342989189172) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1007679) (lf 936857579513495584) (lf 1007679) (lf 1007679)) (lf 1585320401323032608) (lf 3490145))) (node (node (node (lf 900812294652559492) (lf 109960827043856) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 90673421238059478307651596) (lf 140748495216676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839069255) (lf 8707691961886615994416) (lf 5839069255) (lf 5839069255)) (lf 139104127639757)) (node (node (lf 10035389090458612408332) (lf 92369446043676) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 106114751766697) (lf 101164465455116) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920488879407054862) (lf 8781713142954398154832) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1024123)) (node (node (lf 963853893275631750) (lf 117661435084876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076626847213796245654) (lf 9076626829067826954262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778323) (lf 3457321)) (node (node (lf 30239724199943) (lf 138551351017536) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362575917) (lf 16509747232) (lf 4362575917) (lf 4362575917)) (lf 133056612319460) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p26043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16342bb4da980a636a21c0c52f0ae50dfe1bf83ed0701399601181011c7505ae01c816a9cc71b3418c86d08eab0034004817c831700240bf416d8222062c1ad820702da1de43f787549cc30134246435783ce055c1a9c35707ce0d4a72fc5b11cbb173c2f34d8f80a6363a72dc1490b7a155a0c1c5190dad06060c180110301396601681f087430e841c4839b1195395e5aa8bc903162de272ac11502b11b5e2d885e68da31b5c2fb86d08d27004c0568d308d231a4c2fa86909ca71bfc2d580991bca19e413f8e5190161e0e3f887829c9f1ae435d89fa83f3189c0fc45498a921662726c6a30d9d392e35186230d9d392631183699c66391a1b3c36906ce0fe2722ce451161391e2e885e69c8b07344ba4e43886a0de2720c11502fd2bde6798cf90df2329a568c11502bd2b3e5678af715a203cc5984e3f82aa0d4271ec08301b538ee04180c89c7322c40e7898c8443191c1104e3791de07044584e358e6617b26ecc4311bb138ce2d885b308f538c62098dd18866115a2f7cdd11c6117b62f785850bd938c645781c111d938be2de84469c5b38b471781d3114d38be4578e2d839e07344b941bd834606f257bc0ed01ce2bda715c083018d38a60d381a3018d389e29886ae9c4b020c06e4acf81de03d407c8ace9c47098400a4e2188621142689cd130df232da240c03f0901387e18a83f89c3b0d541e64e1b8dea32c270cc03302b5385e32185fe9c2b12ac32b4e13821e01f2708c2450c862216022821c90e30104087486d910a21c435b886c910b1ae435d88848f1b1fcc3c647e981c21fa23c4c7ff0f11383e008801301b9383612f82ca9c1720243e4c7fb0f91234646888ee9c132634703cdd11091381631b865893df0e641d589ee83bf360c0ef4e038ca226e23fcc8090df61d0e3a187f89c0316843814dff9bfe38045d5822517313806119822d171d37fe5c88bbb04522e826fec58b0b2e13aa468c1c703822342382c6ff0e0937ee165869c8e071bfc3814a4594d229140c4804314a537e637f84090e0937de31b86569beb0a944344df38c0e126c2304df18e921db26f7c69d04be0fe2352c6a50b3100761928609003a0772566cacd01ee03a45904acd959a03c45704ded8d921c52066c11502b5032e065800b019937866f085d89bd716e423384ea9bd3174c37687289b7f10ac6df4de78d8a1afc2ff4de5881a19e43844de3880616842e481d30bb637862228ddf8fbe1f843d44ddd8866174439987290c7e105c2da8ddb8e2e199c0b14dd58ba237526ecc25f05ea0b426ebc59d0bad37563998dd388661caa6e8c1cf0392222a22dc5bf0e2d058e38a87170d4618742ff415d82ba00340b14459804e18941a1824d03ed01fe22d83e508b101f603f800900f91cf601984748e77001c39e873a9b9f19b425c4dcd810e134c0644d6585ea35923acc7fb0eb1372e21c872c9b9318240ed4dc7886e1c9a2a6c5470a9a16626e2c6170cb1370e18e83f898df31a437b8c6e9b830c541bd4dbf880611126decca719e61bdc67d4dbb84da0c2a6dcc52f0b3128d651a85989b6f1dac3f548018c4e00d423b47b38faa1eca3b5c8010ed50e1e1c388b49b6b128c3b9c63b09191d4608b83f88e831d043b942b78e821d42047c1a7011d0ace15b82b307f136ce04580dc9b631924166433b8676189435386d49b5f078c00a4dad8c421a3a6d5c2210c86191c3964da98c9212326d3c647043d046e08d817c9b4b04540be4da38a32179a68dc5b71a35368620f81ba9b3f054c0a080149b3b04f40a68014837716f40dd4d9b8b7215526ccc649092136260d18d889b2f19241104d95882a115a6c9c5b30a3213aa6c8c52f0ab51d263f987488f8320443e0474f8fde1d3a3f6c7f30fd91e4e35186cc8e8f1d1c3c947af90021eba6c7c649043d1f3640887cc9b1b1d7c3ec4d8b900a1f626bcc1a31af136262e084150379361e17c84529b0b07746c1c7b30faa1dc26c0c4131ab534762e08d1c9aff1e443fd87609af3170c6bc4d7d8f5e20043f54d7b834e03726bcc423037935de35c84090e0d358e17c8d629aeb1e443fd88089ae7097c1664d718c72195a6b7c25f0d12079414c466197ee1be45e4465f8cbe17cc3304d6d8eca20326b5c0910ce6356a6b4c15708e215726b3c8051a9d359620984509a9f101c6a74d63878211426b0c3bd1a41357e1c18d5d87e60b526adc25f0539356637a8bc89aaf12d42cc4d5588421a2c38c4d2f8dfe34ba6a9c04100f2002c06e4d51809203726a7c6ff0b5e1ae43834d4d9a6a110a6a5c7a30ebf201c3af474b9a6a11023a2c7450e95352620c825f05e607846a384e10531351e0f08419052d351635b85428f1f201c3c74d438a56150a6a0c52b0ac934fe06081eb053d34f609186b10aad34ee18a8d3984be10641fc4d37834216bc0d74d35900a1e8a699c41b028e111a698c1bd0372106c0af4d2f8b5e1c1a696c62308f134ae3b480e18ffe1dd206fc0df001e03823d5c7470f551e1e40887869a5314bc2ab4805900e2012693c04101b93496048829c9a470eec690c41108a1347e20c82989a3b068c0618d1b883e06f268cc42b0802068416d8445012a1ea40d887658e8a1d92224c5cb0bb506ee0d181490375111e0d181ba879f11241e784468bbf06842d18401039606ba2eec4b309d115ee2ef857b0bb9) (q (ReplayFast.packedGroup 6 0x6ca487c51d121e260248cc3c1060a01fa487cf57128e3cbc28084b11e86101448c89f5121e16ac33c86b9013a13347a4870a9e8712c448589ed0b5a3d0a48cc4b1128e147c2808919131d3d5e39984330b6e10540de810b08ad246633c85ab080a0c4c2e88733071a1ae4385880910161e443de832f099a13240918091013a304448c845f12363d562d885e89ea71d0c4044f518da2342a7a7c9351e9b19444bd4f45804e01ea797c10d1e5e147428f87331e893d2e3228e949e931efc4064f478c4a07ca7a2c42f08ae01fc2098417076a263c3488981126a25ec4a386510cf234227a1c6790fc202747a0c80b0f7a133279fc0b703793cf614b8f3b84c61a3279cc5570aa600cc6b446cf8c3a1b3c79bc5fd0d19348621783af1a413cd601881f09e5f043428f8f2f1a313cce4a3809d11dd3cc610582ca9e5f0ed432f4f2d8b6e06f2795c42f076e115277fc6131dfd3ca60cb8e409e4f186c792c02703e93c8e31a82049e43045c1904f1f8c5a18243294f1d8ba21ca278dc04d1d59183e29f860e900f012c4034e8f8bf63a3a785c6271e151a9e35383209e3300c4312834b03ed00be01784749e2f182477f4f158c4e00d423d4f13810e373a788c78d05dd09ae337826a9e1f046429d4f0d8bfa17d43694f0b806a11e2784c27105dd39a63188e688c230c9c3084f078c261182308c61103b93c1630d8658896712cc3384f03862a0df2780c64904390bc621e82f09dff006413881da9dfb007c19281dc9df718940fb4ef98b0a15ca77bc4191ab53bd605d84ec9de7053c6944ef182e20482777c043033601ea776c58d0bcd3bae31381f69dd300a425480789dcf189c0fa4ee58086066c03a4ee3804e07c22aec0470ab91fa60a3841b0b82111a279c62d0fd113b6276858909e5201e16488069afb35f46b74ee18a721aac0904edf876e1142145c28b0cd63b3a76ec31506993b6e323821c9db30c747134ed784ce17fa76ac19b06d60602387c70f0da13b4e2a8847a9da317e43464ecf810a09aa75fc6371ce930ce30a8e0496572cac75f8c2d1856011c619409f803e03bc04084c3013d3b3630a86589d9710dc1fc4ec9889e0c3a763c5b50e21081e01e8206986713e4248864118653b162d885548fd31fa46bb4ec38b6613a2760c143024135be00d8d6e9d7f13dc616460f8c1e118a75ec3e507053aee014861908ed197631b865c9d6710542234c0d846e2e42605cc0b184a30341168c189d3f163c2f34e978482011440847c38f861ec2737c0470915394e31c865a9c3712d40474df394ee16626afc4351abd37961f983829bbb185432d4d7d9afa3a7a3f4c7e91d3d35de01d82a50c5a08126b7c4c31be535a630f84769a63029400a4d198e6601fa60ec5b7083606f2608c5b70371302e6058c1d04563042605c22f046e302a408c2bb100f190c10e448f8c92123a3ffc5a30bb115de31f85768ff7068c69847f5881a394a330c66117f91fce0e38d188fe3010475947ef8c6e3a5a121c61504851f9e01f8e6e8fcb1bcc70d47e18dfe37923efcddd1ba91f562dc8d68835f06840d7470b8dfe1c2a0d8c1a1036106ce0d081b2835b06840d647d385e635ba3d6c6ff1aed1c1e37f87068e131bfc38447818f5a1e023b3c7ad0ecd1d6e3d6875a8e9b1eb43a6479d8fc21e723e8c7e10fbd1efe3f087be8e7f1f5439f47bd8fe21ef23bfc7f10efd1e463fd87908f37201c3cd4739900e1ce23ddc8070f75160e40885828f2b20443ca47cf8fde1fd23e1c7f30f85001e3ff80068be31f9c2f847c58fca17c22c1c7cf0b051e763e985828f371f442c1452d8f8a14b21f1c79d07c51ce63cd83e2800f1ce4003473f8e7e001a743c1a31d0d3ae63208488803b08d400e4d658862359268dc1a31a3504860d28120836f068c0db41b9834606e20dfc1a3037d34be2078d2e86ef013c1bb4de9886e37a26cbc0531b2d35562df8d549d6f14bc2b74eb5867a0fe2150c04504820ae410e429b85360fa41504eb384a6040c03a4eb1808e1242757c0471d5b19042464eab8cce1a32272c61f09c9369e1868d39061d34ee21a8d3a858f09140228e110c860b0c1638da69d530114122879e840f08bc1034da7843e0d941fc409f8356027a1bbc3771b4d0db61b68ea78c8e086a349c5c10d253a963ec87c7900e1f1a751cd4b087d153e08c85988a93153c2a44ea1855a0812103c62d040d3a7e30386528443013c1bb82209ce718747394e9d86d6363a74dc0870b3139de303862b0ca51e7e3238e768cd319a42cc477d8efa17c43cf87e682db00f40b64e998b72155a74bc2550cb53a56023848c9d2709d430584c70cf51dd63ba82ee8f3320443cc83e29b8b18e46e24e918c2a39ea747c5fd0d3939be1ad8e6e9d1b009403b4e8b8866348a2aec63b094e12322acc5590b0e1572744c2570cbd3a1e2de81b89cfb17d434e4dc59cfa1bc23c4c6391b891dd63c487749d0b0fa4165420786b6081a272c02f09c919ee332867a89cb139c23b44d789ca135c2cc4e838c7a1962740c6a707f10dc61b8837507f139fe31c86589cfb17dc32c4e7b8cce1a3a73cc43907f139de1b6821e9ceb199c34e4e679cce1a32739c6a30e1a1b32738c26707f1090e12186589cdf18d41034e6d854a0812735c6f10c7e3752734c2a70409399e2fe86cc8aef1a642ff45758aea) (ReplayFast.packedGroup 6 0x89407882a5034a069c00a88638b2e162c01484eb1342218c427850300d621824d0c06500c6267c28189a0a0cb41d4841906509ee2812832c3f72106165c1f59079052e41d454b858b20ca41fc2758a2b0986413c8428271139a019442e508589ee288a832c1a5034e12548328a2b89ee28aa841c3eb07ee41e414b9075152e165c2c58a1920b2385483f84eb10fa1264840c495155d21f682a80f70346413c428897a90b721f4417809d10b521460358065109b20a4428809d109941fe0d281a720cb00a400a4e15920a0fac1fb9079052e18548328e911c2a37f282cc3f707e2416283ec27114e941e60d381a520f541d650b8a9720ea03cc532507595122a5c0d281a720ea41e4112907b185941e60d281a714ca41e483dc027002941e650b8a9707ee0fac14b8c2d04e2413c0d1802500c6290483bc1ab11e541d66bd8a89142e2a5c1fb81a507d60fc40d382cb145e0a9400a8027052e30b41388856a0e7285427a8a1c956313d455850718c2a3a0a784cf0914e92a165448a8514de130c13889cca0df18e43964daf852e06940d38daea0b30b3482c4f1790d221ec730c2db10bd37c66f880a09bef18546fb4db187ee0fc40d380e31b62398226dc61f09b539ee1198f1689b7136c73d506d834a068c018815a9c2f199c70b4a71845229c2248c573092141ae2fc868ea0d307ac14b506789b611da832c3f707e2069c31b863d059a038a482c905152d217607b84c310b9418e0d38f1b00ca0372482cac5209e0fac1fb829d0b1600a4012859709e2286413a9063098e290c0d189050356299a831c0291559418604080e90141417e0d189050356018c42e80f714c91e2e3b5878aa0a3069c828505d8c7a087282dd05b05520a94547505b8b2e16442c58595144a0a9c51a5059834e038a82bca85054a28aa6fdc3f707e237ea82ad055046608b4537505594f608945465053820a35ea828c10501b5413e0d281a7002937b62dd841d1bd940be0e9902e83e70d0c0f9504d841a083c248504b813a06c2824c61f0c3a154a823c5a31ed541166bc802b2035410e2978554a08309941684fcd8b3e3f3281fc6c10d8e17fa81ec5fb0be61b4a81dc5a3039240ca81cc5a3039240cc6c685d8a06f14342e590358b4607248198d8d0bb503ee2bd80fb0e9b1d343f143d3817e06fa140c5930b1e15ca13ec28107a609f2819c40b012a06c2818c83f205f0724473502d88461c527ecc5ab1e823f627ebc5c31fad406e2e1901aa057051c1a9502987fe0b6c814501f8b86407a169c5d30e510b3e16983ef059d3ff60a48e869ee7106c7fe47e18b3e3dcc3f0502984b609fa1bec6ed06f9409e2e885b70bd140960a48554a04710e439550218b6e34ca80fc1472035407605c8d78a037108c2235019884635e4270845aa02f02e40dc501588661ccc8034f7d8e663df2809c5a10f59404620b84330e62115a807c25b05ba1fd2806c1390a6e04826b1c4311ac5402e01280788e2f105c38b50098b6e400e3999002a00f10441de8454a00b1adc2958fc99f9220221bec17706f9400e2e885e896c32bec0d58b60a00310cc39884549fff1cc438a4ffd828e06da7fdc62103e93e060918f809fb710c47ed4ff9841a084c1e44ff782321aa429d4ff58d563c827f9c41108a93fc63fc8d2e9fdf013c10c4fed8c4207ca6bacd7506593fae2d88f2e9c5f105471744cd899a16042eb4fe987c20cb27f3c20b05993f961f483e507ce082c166871b06f53f8e189838d065906ce3c2876503653f860f986250c421c627efc0b91b113f7617c84569fb70bf46b04fd98cf216ac3854fd788461c5a7eac5ab0fc13f4e21181ba9fa311047e7c3d9065d3f3625884cc9f97173c2f54fc98f92150a7e3c2131c851f1639f87c49dbf10bc76f4fc5901e3d727e1c43308a13e5620f80b7036e04e40a28f3f0b12015403680151c463e54081808e9f4716d421085d10e5e10dc38b87290e561a047d14fc18a3a16cc2f34fbd81663ef27dfc1e106993ef605380149f770c541a844bd897a15027dcc61f08f13ede3a587069f6b1d1c3e54fb3887234e27a9c5a70df63d4c3834fb18b6a3eba264c4b109913eb62db8fac9f5f174439785e89f5b346c223802b015604e400a4f8f88123e3a7d5c62308ed3ea6321821a9f4f16dc2234fa588720b2a7cbc41f1f2d3e8e31f81629f431cbc2f64f9f8a6604827cec7cb0e8e0cca7cdc7670f953e663d587fc9f2f16dc79f4f95816e06dc14e8297028a3e427c9c2971f2318840fb4f8f865e1e4440487069f1b10cc209873108ae3e2e6bc85c305221c5a7c4c40f0b5e19cc3844f8783c20d3a7abc41305ea3d5a7c2c52f0ae13e0e05b8d789f031ac41a84f7f83fa0d827bec90f0bd913fe25884fe9ef73a7c2774f79829e0d427bbc04b00293cde2fb8f369eeb14842f64f73901a1f442eb4f45821e0a5c020824d1e893dc62d387ac9edf394413d4f6d882e3d627b0c6450911243e487841306063d827b5c127035d3da640287ac9ecf0d541f982989ecb14bc2a94f6387de0a627b0c4330e66115a487c733121d3d7e2d386b70e0d3d7635b8d2e9ba30554223490f921e04346e84f5b886611526e8c4111ba11e6e294879a921f1f7c4874f5985fa3d5e21884569e9310c41684f438b6e3aca1b1c16906c53cbe2e785e88b4b10142d2809d025e))) (q (q (ReplayFast.packedGroup 6 0x2064438881510ba28dc0c48a3a90e321c404f486590fa289a416c63f0d392066255865e902f0a5404f8041008e0fc41fb8045059603a41a084590446068c2c585950ab628745118c331426416c02c882d10ca206450388169447287404f804501d2288c02c8815146f21745228189045a28e2511c09f0082088c7094a1d813e01040238a95144e13dc5494a1387ee0fac7a2807c9123088c2488a1d0212043404f8059008a011c509862103ee0d044484a138446197c82a897b15322a0450984971429224650e8109021a027c0228105112128660d5888a91230fc41fb82cb03462a2c5218a971462286453382a5035606244484a1d844601f403a84ad008a2a2c50d8a11158208b454b4a1b94f208a45604a15956e08a453b4a1394ea08a45574a11851e3fea507c3f707d6068c0d380c7019600b414c4a0d8212008c03c48798012038a42dc1a310f2068c42d4a0b8b5e103c3844a098922011c4154a079206281627c84f71571273653184f514d5267e0298f00933316bc38447a78f061e9a4cac79f0ae524161f885910e55240e2cb85910b1616545178a3509ea28b243eca33045a289243cc8270396211a42eca5d14d208b452d478b9cf61e2c17748598e36058a3bac2a70eea39a211fc6411ce905b631a816c81d303a404f823f141e039c0208a26847f03cc0768041140903a604f8a5d141203a40208a20813f08fc04f806b209d027e11f83f707d636bc0d281a720f608fc54b8859013e03cc42e827114f121760d281a7106e21460318014813f241404f849114c22a5c04f823f0446214442c84bb003629641388eff0eda1d24830885c8f6b008430987b51dfd21768298a2090b3282404f8a9712f621648288a0510f203b442e4879847e018c8274859920a027c248823f07ee0fc443c82d1059a36c442c4879920a027c248823f07ee0fc48298ead05962166123885890bb027c54b83eb07e24144502883905520a9450e8a0d1c22114478b485ba06221e242cca131436125c50a4851a09e027c11f80630a4120ae5568ac1092e2ad2248c61f005212a4833423fa09e009c53c904f07d60fdc0138297047e248c0128a97092209c4503449194ce08fc1f583f7209e009c14b8a97034628641389076847f413c013823f152e08cc53c423f9582027c078c4ad0cbd027e48280f10922027c11f8abd048e30ca11fc1a5034e41ec11f48178a7a04a48368a40847f027c50b8a9701e2124411f8807145e03a483f8aab120a199c2cb858b09d60fdc1f581a30b2a0a5c5378c2d0466413c4cb802510a2265422f868f133218742ad423f81e241fc04f8a170b2e162c2758a9707ee06941f581a7048a08fc14b8a6f002a30b455083eb03460fd4012806314820d3482f83251206025c42c409f8b2e162c078907f09d62a5c1fb81a507d6068c1fa81a7143203dc04f8247048a08fc14b8015004a018c0358067069a216c42e849b133e28f44158817024e216242ecaaf14f609c442e47b59b061182315c49909362aa204fca970c56241407885970b1641fc27584911866201c50c80f707ee06941f581a7002a009c012829710fa27346b787b10f6a1d243a08e7b144628dc04f8a58939b009c0d1899f139a21444ca487d8936267c4e6899a8c5724142488c3315811246078907f034a068c43e84910446091411f8abb0c56282c50d8a1d142628440108609093639dc3f587af0ed6118c0ee801d0a7a0c8c503802502c118ae54b80f1092208fc55d8a730c562a1451f462b8b2e2a5c078858b20fe13ac43e849107d60fdc11f8297157629cc315904e94e706940d38649002a01ac246449190fa165c2c580f120fe13ac54b83f7034a0fac0d181a7092229cc50b8abd14fa3c0400a82a3004e0a5c61682331cf623cc4cb876d012e3c4253ec87d14e62af455f907f155606940d38ab3092e13ec51780dd12f6019400a4a73834a069c83d8a9701e221f424885970b1641fc27583f707d60a5c8278a730c923c041518a1901ee29f442e8065091929f65578a75139a3c243c58e7a94e7165c2c584eb0c552736557823314e918ae839862b0986217403289cd092a126c55b462b95622aa2248d07914de41fc4cf84910936286c1388a7a892341fc4cf85910b2a2a3451f8649143209c453d8a7d0c5635f411b8a731d3a1e7c2484a8d88fa41cc542c27109ea29f2537ca1704e230b24cfd07d142521f6078863d048e3b34482486394b208c452f40f181e241640788d7b20fe03c454b907520f20fac1fb829720ca218c82a85970b1613ac4cf8a0914c229a424d887c933f06940d3899f147e418c00a4a3f8b2e16442c58595142a09c46f9499f8346413c012906300c628fc83b8a1490c73854078c3f720f241d454b890507e20b2c078886320b63afc4cf89a11cf61dc43d9907f1ade415a4d0ca33054a2a324cfca6f054a288a431d075152e03c407b83f107ee0b2c83283eb20f20a5c0d281a720fe267c249801510c641544d0827114ea126c53d49a190ae018c4c848638b2e16442c5859510c61dcc4d0499fa0ea2a5c07880f707e20fdc165906507d641e414b8597034a068c2c8858b0b2a069c2758015133e415454284a7134326845434a85a0aa165c2c8858b0b2a1dcc54289a1844a37ca4cfc85110b6018c4cf40f187e20fdc165907920ea2a5c5068a051416) (ReplayFast.packedGroup 6 0x27c02385910b2a010c2b883f1008a0fdc02082cb01d217ac5628df7102e416c2cb8251109d205e02388648b2f027c023804107e201141fb82cb01d2416c42b886110ce11fc51f44e590c62b142c88595102e0a54272887d209e011c0228041008615c4595885b105618dc2cb485b834e068c062826d1c5212ec2f5885910b521f6431887d209d2166309885890fb218c7148ac5034e068c0628683102e011c02280411bf6165a307c6130042183a315c62b1566125c55548638012008c04f42958346069c14a80c490b7216c554485980422162307c60f0652361231cc6391529215e07483f707d6215c4278251052d165e43185970b22162c2ca8abf157213dc51a486387ee0fc41668862902f042440b48718042184c0ed486595262a6c02084fb144d218e06f8a07120613ec559485d81ca205c074485b94562aaa42cc4611b06076a40cc1cb1115196e33383eb0b16196a3cfc6131df9196e42c859107e20fd42ca86af0e1a1ca2324c60708c118e654482a5145d17be01688628bd7036c562448f9cfe1cb2150c2a11579090e0bb819e81b7036c111848f0c92090c545822714f1090e24782230c92036c1218a79046a2b0206dc0db1545123e24780db07ee0fc432c8041008a0b2c2f780550bd62a445148a8301da37d22f5c6590bde015406d83f507e217ac02283790082002424783eb08a2217431c80e901de03b440b8a948c7320fc1c7883c8bdf196402380450082036c42d863910ca17bc32d84fb151e08bc56345ef954a17bc54846398cb2011c020885b01b618e45148a9f09f62a9a31cc5910bd619640238595044620642568ddd0c7215e43cf897a90bb28941158a2690b7199c40c848f07e2036c1f584510346234432c804107ee011416580470bd616442c585950d3a20b42f986370af221744bd805910b614647d7868c90bb196440c8491008e036c3cf8aa5153e125c54e479f8cb2011c02285eb091e196c3cf847f031a22b240cc3f10cb201041fb80450596011c00480db0446217403e810f10c620644388ebf140d21c65448aa104562a52431c621052a07d242ec48f07e2036c1f584510b2219640d188d10b1601642f3885a8bd7010c32c42438c7a090a247c5eb091e296c31e8243091e296c02280db14ba41e4431448f81b6297c111822b044e123a3cfc223149608ac1138a4d0c92292232dca8704562a4a2f7c237045a2a0a2f5c0db0446297c5348235046e123e52c864914b9036e11185910b2a036c0cd85eb0bde1e7c83f857320e2196c24789cc902f138471447f18202040c04f45ef8bd6036c11185ef0cbe196e034904e8bdf17ac83c885c8bd7036c02e897b0446036c02e8041008a011c2f58009033a162c2ca8a09105621c47dc84590aad17ae30a8c331ca60fc42c8872c81b7088c2f580db0cb6010402280470086292c5268a1f14a208b42f7465b81b6196604f8023209d036e111864914f2036c2f58223008201140238043143e292c52882290bdf294c61984fb14a90a868408ab681b717ac11185ef01b60a8432c836b10f9196611185910b2a294c114899514950a8611181a50b2216540be8a530452292c3cf8d8f0af1036e11181a502fe294c1148a4b1d2e29546cc8a5101b6086415c865881b741fc5278e9714aa294424b897b01b60a8432c40db94a229540d3904f042a019406d865989f6287a2f7c1a507e20fd430a8e7f0bde05fc32c865b0c7a0e0a32dc3cb089e295a324c027142117be32f85910b2a129c2b745eb84461fc42f585f50bf2299c0048023013e00940d185910b161924086807d0bde17a4509844f11a22052324c009005219242c8858b0bce17ba324c97b0cb6123441545eb8fe2088c3248a670012008c04f8025004e00a42c8858b102e17ac086830f089e17a22f5c59707d616442c583f509d617ac2278691079a1c341aa48178012008c04f80250052165c2c585ef00fa25ec08684eb1426205c52081890346286450b4817915e143c45445ef804a01942f746498fe20024011809f004a088c2c8858b0c92224450288168bdf284c2f7481780fa008c01280270052299c2cb83eb03460fd4468885b1b26205a509c1891485224632487f1004a008c0048891013e162c2c88a05889e17a453685ef0312291a2f7c1a30bde2052448c2230fe20024011809f061a1fc4013816504460fc41fa83cb042a0e0c31c885c8c931fc40048023013e009c01482230b2e162c0868065060613ac448865f079619243cf885c8c9305941f883f5070619244e6c82b12f522463f88025004e088c1f583f5102f205c30e8e1c90bb286c545481787d60fd43468e1d207e0f323f8d04f044628142c8885d0fe222440238045102e0fdc1f8858b10e230cc16a85e706122a2c14889cd142e28bc55f8a6501ce284a4e6c047139a0fdc1f8804505aa011c0d185ef142a13dc4814a15945a2ae4509c2ad107121c65098871143a13dc50a8a86943b28cc1148a24942716442cb858b0b2a30b48428df2940b21743f888171122088c02c865f008e01140b285910b2a15c4595887d958208a45454871951208a455e485d902e2244111904f00820114023881910ba05942c885950ae22a2c1128b2a90bb30cc0238041152a28145134819a0aa2a645388a80902f2244111862103ee28440fa8341052a03a404f8045102e)) (q (ReplayFast.packedGroup 6 0xd32783c41d1e0e1152823c3bd144d0926124835494d31a64534503187fe09fa816c00902b52a6e20e8a9b0e3140a616882cd00963892812c00f00120322800c41d0d9216ec38c4639804618e27fdc5b909e2164c2ad47059f2a009c1a6426f84de1c127e6c2cd059e09946934fc78bfa17e43784fc58a5e3ebe2338d9a9f5b191c3784f818e363e02728ce510e0930662e9872c95eb31fc60c827715e93e561a68f2303e93e2e0208e249f0f083c1674f8185860dea7bbc52f0b72119c2a94f6b805600b41a94f6385a20b2c7a9c643043d3d161858bb89b270c2c6c94db98b7236e2783cf07142909ae044826a8f4f1e9c7944abf8b82106c55f4f3f8ebe40ca1b1c6e106c53cc629b85989e530ffc2224f278eb20642791c34d0c4a0d4254dc34f0c422a6a100c02502b507fe10081ff0f893c7e1d681949c7b34d46974abb825238f2526cabb1499310e11a8c429e2305940c84f098c6e41ba783c345203536c618a86c7207e297c6d84d4b9a96110a780c25f05e60a62769c5a91da53bfe7308ddd8046377277ec5c320360d1438c4ee59dca398402283829dcf170c6bc82910e313b6e2d484011da704a40d74ba384522e8a10bc21705a93afe020804505953aee0b98fc69d63385c1654e9d9ec6114a73bc1291a8536be20c81eb1b5d39b620c86c70d0e1c4a733c40f0cb134de2078d3682a310640a880bd036d2efe03a8e61004a06da5d0cba116360ab45df4e61804601d238ec6f10e3a3e1272dc04302f9123e702848e9ca70c4439c4e4387e60a5a71fc02300ed293e2de8a4e9c7b103c69b87671f891d563aa804300e937ce0fe8df2971f08d45c74e1d883207ac0a8834c9c2b013c4084e139f523a9c3934e11808a3b6a6fdc2d1059637de3218df5808a087a6f9c3971745377600780c69ba300941a94db184220dea54bc439152d36be05e829694e316f453842199d4e365c10c804f0ae9366621483910885364e39b8bc09b07100c3834d7d8dda1cb26bdc14f06a535de1d982429a831a6c6e54a978d361a6454b47a78f4e40a2689c6810d0e17fa53bc6c914ed04de2c38570826705d42428574800304dc00081329867161c2c984f09657098c1fc47458e8a03f2566c04100f12a560618a9487c3067c021807886c314bc72d423b8ca208ea155c3e105560d82563c1a5062e34e2562c5af081e2aec0d74ac18d6e3d4a55fc15107a52af61cc8b1c957735b46974ab99c7a002471d4ab7809e0872559c6cd06a12ac609f815100292abe1f982cc955b0d4c50b85589557106c71f4aa98cce0a62553c5f31cf9292e3448a4a954b0fe4131869c95470fcc1f4834e954304ec00a4a9f8e6e300254ec3190d5d2a6e1a78351006207d254cc31700292a5e69c83190bfd21f6022887c952b17040df4a938d620d5252fc6eb14bd1d163a287a8951f0b3454782d095233b5c1fc4a8f8096087a546cd4b079d1fd617487f481d72b3456c8bb701d62c6a19ac3f9066a0a5a545c31907f12a262fb85f30de1291e523835494eb106453a4a8783da0a6a542cd2b03b92a0e2918bf4950313842914a7d9d6212ba53dc045043129e61f082b094ef119c2ac4a75853229ce19a83f894e305540df4a6f86820a6a534c69b0bfd298e19a829e94bf1b9c2ff4a5984c612ca52bc4291a9929563d5844294a7107c061829c94a31a6425947f588063f543fa880f07b61eac2224a1f8836287a527c41902aa030c0df4a4d8b5e40ca525c4690c5129261d383ce948f0fcc14f4a458f0609fa521c41b088d29064338f94947f16742a14a3d84663c7a279c49b09e51a4e0058692947717246a0462b85c63982150c62b05410df621b837c947314bc8124a378a0a3f3251ac1c5208d28ce2108f8a9463101c7b54a2f88323e1a516c03b1cd928361798a0c9413102c5044817881e205a2cbc0470b2d28ae0108f06945300fc79141f38c4a07ca513c417200128960218f289447107c79f4a1f8b7a374250ec22d1aed286e68986f30dee32d250cc415037517ae19e85ea89cf188c2734a17806a3b9a50ac5c32059284e1288f26942312ac75d41f9806a07e2506c4390d36083c6b942799fd209e2504c5ad2095281e2d68ea3209528162d684431a96412a4e6c5a3080e07142ec8d8d208d26860a981be932b103c2d7875f100a06bc7c08d2e9207169c094840f035d234620e814f0d920d42456c20b1c8519662d686589123107c7d6487d80820b3a433c0b71ee5219605c8ffc8fff17243ff486387560f3a430c38f079d217620d81ba90b710d4798485787e60f9c0f08298909f0b3416880831eed20ae2018f5e902f16bc0d847f18b8206f2353c68b08b5196604b81b08c730114120807889c7009c1258a1089ab135427185988bd7045c3534597894a2832273c0331da51396014807a88c70084309846287e31874733424984920d4214ac29507e201043f843f1852a17ac56283f707e213942498659008e011402b82cb09ce11744158df7102e416c49244e7958a19640238ab514622ab424884f71575139614a88630bd606940d3801500b2015c496429590c6413c272849310c617ac56285910b2a011c02f8041008615c441a80e910ba38a414a84e710b62caa272ca9709ca027c07483f1008a0fdc02082cb1072165c0238ac51342210441584910c72126455a459789ca) (ReplayFast.packedGroup 6 0x131c2304847a05e42bc42348af903222bc4b981c311d928b678585191e2918d631a8225145a34ac4385133882e44ca8a7c27315e1453644486791101452e20a81b6a2930ce47904f2782523c9c7695147838e19628a2c43514e5450e1c9905ea28304a40e28d371b1a1ffa0efc61303bd2a9620c8d39154944fe0208076890318d4240513d864e332289dcda9059544e620a90b8a26f104488884529a0f16e42a941df83be1192657cc2d1a0e0c9c6575135821a01fa816c01120593a762098e9c997732ec61d83271a2d1c4e20b8712a2671cd438a51318b6234a2523c41903c2291a531c41907e6298a824c5af0bae362c6974669a09219a43464f79862a0ecc7bc45418ff2360a25fc6b70b561bfc29585c91bae1f5c3ec87c7100a1504383870307aa12fc2c1512f8886377c2bd512d8b4620ca259c67f096544ae34286c50e3122b61fe88aca2531cc46f44fc99ee21af47e4505d880e06ba773c04b20b92b3e2108ee694ef053c53b40eb959e03aa349c1a30d250b161dc82c48c73041c31c4a5184ce294251ac407146914e618f8538a24f0fdc14a867307d60a7213cc40504f144960248e40940f102c503465b8bf6196a88ec401223941ee0d2907aa1b322940e288e498db31b45978b4b054e2cca636cc6d21b23102891c40d0e0d448620581b0a23f05bc090511d9a9606c2778c13b1de1446e311847a9adb35b47ea5119809e3902692c995102e0fcc69246af86321b0c357511786ee15ba134c2690ce144562c985890aad444e20e8718a2230fb41f2834ea21f15ec6ef83cea21b004c00680c8a2170c647135109898e2b82883c11902b544162e187189c431044710510387e60c54547510196d606ac58550ff801a0c5c0a18f9494e3106c5384ec18a663b02876c533030943ae18c90ea940b102c5024ab19562111a865c40103613dae81c88e69247432c49182eb21d9248e49188349c773dac71d4ef18a6e3bc239ec80108e61cf431183529dfb107477e49fb8b4216744fd50fd88160b9450350fb883a40fc38c50f988362a645588350a1ef025c47050f59286262c33c897e816b02d400a50f3862a10dc1bc4ec1862e3b02878c6211e493bc618b8ef086870d041a150ef8d960d3a876c83705ca432a875c6c31c4d2e8e5d18b92a1d3053c0ab8074a1a3285c2aa834b0aa524762d085a30b3a2472279cbb917d62ea45fb8b2309e62f4a863c4370e593d9e20c8f669033206445381c511cd20660e8881895430094550807aa183431c1d483931251422686090d08dcf10dc3739088a1cf026404a88e894e7297c396433f867e29ca765c3151d9543965448792a1c717242ec50db9272436a870c3f307d20d52817d02f107e072c413492385d2248a86fc5a10b3e260a1a1c8010686156286eca9907f12ebe15482a5175d436e49e894d05ba20fa636c2a9054a31b286cc2ad192540ae2fd85f30d99398e731902aa1af194437e50d5a1aa434e86982e305d6249286ac839107e0b7c41a50d3929a0b8449547f181721fc2868c92b129a0b6449e50cf9056100c6a650cd8a2624fa49cd0cd12720b8c41b50cd85b60ba441c4af995f209dc60d50cb925624f4173883ea19308b451450c792560e5c4b150c5872624ea861c42b1b7e3ca44a44f7f885a3dfa716c5d51c5a20540e8883ea183430449282db1245430616f82e512713c8e1a886a315673c8c55950bf8fa215ea40dc39310351d163a283ce90e70e644394fd98cf210347ec4a238b7a288a7c8c29d00623e42848c04f0ae12666207875f100a205c4cc8091212135fe35d8d7ea0ab1ae482a4f359cb23cd40db50bd87f20d9416550bb8b86058a51cc5bd147142e62de81bca16f0ed41dd832081bb002c00480dca16b07dc00885f7064142ce01380749cfb18dc73e50b18ba6408a53cc1fd072e29e47bf41b98b8205140dc42c582de0b12857c973038e23b27f9c3bb1fe52a5620f8a94934316f420f80bd134142b60df8f19052d42ae79a8ffaa1533d1c7f68712865f0ff419741b9817e06e23bec77d0405429e148830aa14b100c3845025a04a38fa851c12b1a851c2e204870aa143002c009815ea13f406c822815e88ab10bc1da84548d4f1084353508d83c6423284ec42107f141b6203906c9acf359c3d1839f079d42562dc84f1212a13ba84dc2970cce18843464d7f880e35fc83050999aaa1a2c38d86e914b2379a84bc6e10df542562338524a1271aec6a150918ce60a6a847c6ed070142360608296a1171ab429b8320a1130c741bd508786260cb2842c2f30416420e21a8d72a103129403b45398a721aba83ec52517e941ee18f83f8a0f3004c00680c6a0ef004c06350758d7a169c0958f8ea0e741846b68f709aff04bc6bf50718046031a82cc5af20b13f762188fdc9afb10dc6be506f825e1aec19743e38f220f8a7c0c20b10b60b3c1f98f809e4f3c9c3b0506d9ace1e8c456c39f08850b1618d88ac84d70b14135506786360fe2832c61b0535418e3b3880f1a9d416682c8d4ea0c3101c2d4812f035d417e21484429ad7103c2d7875f100a205c6b587089dd73a9c7d4872c806b00d4775505b88620bd42294d7f9afe0cba2f5c5eb07f1416640687651461415e006801100e941562d78f8e805b0a7414c802d1df5414e252857097472e8c5e550518b1e13aa825c02d0056)))) (q (q (ReplayFast.packedGroup 6 0x4412911c1a51f7a449a476c8df11da24aa833c43504be0b2c109842124463ef40d29066a447108421a825f224e46fe6e191bea44310046f051e9873e2c62847c5d3211d1e9e16d87a6a36f07143ff4f9b825e3e6a847c177211d416e209905a9db7070c76d5147885e46da7b2c5b11ec93de620e8f7881e30954078512b8b7e44aa881c401228d29663418a58a17b12947574ee580463b92856c435217929e62168a78a13342643534f3f883e42b23d3c42b0f4d2ac620d8ab09be30fb4881436387320d8a155c42d0555377e2e98dcb04ce47b263ac5d3189f105c2198baf8e6247c46274ba1873e443a593c5330aa92c666ef85d894d71cbc8f44a55870a29523c5c0f70f15076e20f8f3e803300646f881da94b72ebc5d08b27054e2c62510c225046631d2156ca5b14420ab45354659880e196290fc345078d48762e8872aa1fb0ea487e521b833615ca90cc4010b5a06ba61fc6b1187d45f62c5917ca40f0ec49035075869e2b141a645418b4e1adc2a04b9b9b16438a56ac5d10dad09de5cd8ae704ee2b541398ad89a6b34d41ec9074a42f0c4c83a52158b42360a71ece3d0885352e2008d4b1db5484e2d085d8987f048c89842a9855a0aa461f52118e5e28527ccc6fb1f320f3a8c5c5c3231531fe28f86d6981f12a42ac4b01981e08b46174271984e31fc1388b00a063202c40787830f5640c41ed84409a2f19e468b520f88521d2a7bdc5b31ef534d67b88d352379483628c85e4a4172ffc2b18b78977b065c72a4b9d8d722e725cdc277173609c45de427784ee09d45c84dc794be371a904c0ab017a0052779c6c91de521fe284887ea40f082c6e0520599661bd4687514da29a217a901c50d10453ac675882d081fb03f43a685daa403141442151e18bfe478431b84aea3ff053c89844b3838e16b404b911c84cf099c25951fd8a2a15ea8fdc115088d47e67b88d8b1bad47de30b8792a3eb12f42c151f388620be469151f19bb61ca28f7c5c923bd47b637486e50bfd0f4e21185c302a60f4a70bc25f1c2d46fe12f91bf05ee385e1658d5b1c2e0a5a793c3ab1e4d47ae2e8873308661ca269ec75f100a34dc69e8706a3d317442da87291bb61caa8f3c6b9073e15022a1c5a9025e150a144c28905260fe28f2c06900ba00528f1ca1721e213b27fdc353142e3fea819c2e9151a40ca6edc63f1bb5478633386410bfd477e2ce85d8a2d707148b551638b9e3ada317c62f0456458a8eececb0de12d2e8ee8b4b09ee33a28eec4f509f22cf28edc105159947662958fc98b4e3f228ebc02908e947567a58570a3a71b447258554a3a3260c206893ea39f18f41238df4a38f01dc01281be928b471c4a251cd8b9627326dbcda50762395251ece7b1b6e28f24b9c25312e5472e0848e3ea3930094021819700ed26ce26089b2889314342244c1988663062698c3f307d20d323c5c23304e21e2a05ac0a9016923f60588d30916b23f445c839f116923f61d283ab135523de47e88f69c2f188470b418b801a062a373c6e714d12c268e491cb1612130458151cb898a131c66251c999ea2c3c2618ccea38f23840e2889ea38b0e6c17283cea3870bac1e751c18802450a8dfc25f05ee0b428dec3fd073a110a392c5d10e4946ee2e98f84a373174c2b74baf819e2eba61ec42f187946de1d78dc0a36b10c417a8d72a367104c6b14baf975e2e8279fc0b7052d313e3988dd29887102c7694c3d875e3c0a605cf3f0fb108c66058c3d046208cc1128c4e987b30f41138c428e4f10cc39351b1833615d28d7c4151dbd361e2188d8698fb169c295812b1f9130f661e822918f90b1e20982c6a35b0edc6b24c39987208b460b51ab838a460451a51a9898613045734a3b8dc228ea8d3d0b71ec546962158444a2131cc43534e0d97a244245f742c79c1a0b1c6b251a3881609d40d851a185ea38328cfc41508a146762918cfc89fb11fc27e519b87560ff409586bb1f9e110a6efcddf0885466628285daa32f1a5427e51958bae3da67b487d8a0c7418c51a4f9b8b52424a2a1d0611f36150a1f1c0b914e10cae1f1832a9d170c147454c538dc2314a8c9c7311bd946462e080b9037d463e7cc86fca31b02dc6a3518b884606fa8c3c411230d405e2e090169f6f100c7db474b88121d2c7b851898b76155242bc857145d461e18a83af06a136662018d98a30b0c541d7842f06f1460e28287e0a30336342bd517f848a087a8bec5910bd1360617a8d80a2f708cc1128c68a2f3173c2b851778ba615c28bac3bd1c4138362188e0ca2e709cc438517184e618d27c0c4371f0145be1388b0e89c3174c2cc41df8042077a148c4e1052203228b6cd2b0c2145ae0948b549f7f0c5420c8fbe9adb35b4504516985fa34828b3c1231a6d2f5e2628bd6958b1ac40918ac4800306ac0c78000a2cb199c33582d0a0d717cc835516386ba0a9c10148fd8256049c47e48f7935a23dc09488b49ef31b247bc51618c3a1c3472648ed838622723dac4c30f69182e30588eca2bf2fdc5f5849917c145763288934a2b715547d58556a2b32fdc5dc82371791455e37b8ceca2ab45545dd82351765455611982311795454e25586190fdd45463e885d8a267174429250af8b6a44ca6a6c4830add27be2078d4d141523b600d88ec92e7043403e48cf845a00ec3ba48cd93de23341c988ce91db) (q (ReplayFast.packedGroup 6 0x4b7c97288750a124b4a972d2df10fe4afc96f912d02a2209c20092e50b96176c1cf91ab0fb22c6440a875f0852418441e908f10894b9641d92df8a1a054496f52e392e2256483088e6a5c3168c2ce891aa5bf175496949118b46167448852dd81824aba96dc5730ade05d47564d5d8a1a17542928d5ca5b32f7c5f6849700522f4296bc15d16aa2fac28a8894a5ab00a46b44f31834a3cc2957d2af015e0052969c52517d54b462ea852510fe2faa967c25f1cf120766d48c5a9037206c40e4873875621ca95fd2bf109137be2f985f70bea0c846f752cd883e111a95fd2bf02a235e406192cb8baa4b2629192c78a1a2faa960c6811e1a4412567d01b027e41146bc81a304be10e469c833d220a2b3c343923b952e213a336d17b1641022e336808b0971393e6f492c11197393c91d88caa58b0b8c4aa52c3905a1caa727d23b1c9d4b066f483c717994afe68e92bd82a2175428692bc9c9f0eac1cf88c493c7172c91448cb91960e944ee49df9c9e278c35b89dea57b1cdc54152bb87520b7c1e7436186c228e277cc5871df13eae33885fe9a53410c7258d2886c33eac1b052b9908a20fc415884aa56f0c541c146838d121a0c2ff52afa55e005295ac68908d230ca91ece23011d1d36095923c81ff15ec3a680fea56711bc68352af9c46386a6b9cda91e3635ca6d7c25f1b5d218617588609b5f0bcc6a3805b1b5e4aba5b5c17516d54ac60ba80470ae1427618d909ca55f02ac00a5081808e4202920c42924813ea62ce859f12f93dfe1cb8f7e82a305444244ea79f523a9c60c52aba02223c20a8c1c902a223ba66cc6b70d7225725b5c171002905460a8884882db05c409c819e82a34aac95792b102a2287c68e841f0baa157c699901f028e0ef47788f730b0e161405591e5002a25ec0ba851500b6011402385791e460fb46b0828d0cbe149c8ae8c2d19b231745c38ca916d6089c0b652afa55e4ac62ea8e38a55f4aac7c6898f1a3a26049558a19130a257c7b892ad901a1f446ebc5cb0a0a375a955c84903a625d279dc2970536185479d4fc98afe3f2290bc38b242d32f67a585728e831ae41cf8cbc8be31d042f843819e960e02954c0110012057a953ca6920514a9626885229e7f170c7ff87310862068c20b82f504be416c84e88c3022e170c0d1909d216e3cfa546c3ab151a3b6a951c6bb0df935fe1ec8d7ea54314342bd529f87fe3782940c533250128fe35d812b147d4a761e08d18a5370c4c1c68d7e9f5b0dc43558faca533363488152978b6617842cc46cf80860612016c6cf005945d62d9900293d71ae435b89eaa2930f0417f919e9ed30bd48ba4e0d9ed21122692c5a10bb6362c7ea4a538ebe34920a2c40d245102f60a280bd229500c621c825f14a60bcc54a80c3083e068c706829f0bee2a2c01881f69c1b068c20f80c3152a0fe48a4829e8243048400a400d801a11e25ebcbd71c194a56257864514f94a4e0e682e9250d4a463688bfca51f144c3f051dd9516477274ec2ff1d3938be0918e2ea45b1ae49165119987a44648a3453b885e0ed48cf400d801a14ea946c3ab1a9541d620c81e1062a41d2945c4131d960ebc52f81ed15454a2685f880ca50f0eac8875285879a0dfa941c3ab163148a67af8d8b23bd3d1e06f8b2883e307c47a39228a50305047d74de78e623002388c5bb1bce1c42713c31d14d11c562dd87150e220f9c342867f14be371c7138a689fff105c7ff527f8a6a2a7293ec3fd228502fe05680bf002949ee38d8ddaa4f33bc47b9805511f934a62de8d28a4ef0fbc04752758d16356a8c1c5cb230549ce39b8728a4e3174c5d7526f82de05cc47e526d876e289a5cdc5a117361eb22a8c68b1aaa154477a4c4f8b76313a935c5b1200549a61818d20a4cf16d439a85e8a4cb3c2432b4c3f900a1d7c69b8c3f1a5d498e2e78380a4c3367400a84710aa9497e3648d54a4bb11dc7b2525b887229aa6a5c1c31a95496635d854287a30f441b14fcf9f9e10fa92bc31507660df292ac393219d494e2118a6aa0cf0bdc833525182aa44c2927c5b70bcd49361d590cea41b16cc906524b8ba2368e2d98da2a4931bb42ba524786b63162922c43714d5490e2088e1ea2f7034c4aa4b01a2f62c02143c287067d49062e58b1881930a1c0644d35873e34d291fc42d03fa0b84157523d9ee23f24406857f0fa2477a91dc39307320e3446351a997862f2c24b8bc494af100c52b8d82a30316d438c4bd797ae46a283bc13911f900ae015907702b542e6179885a88c700842314e81a302240a6aec73717e92ebe21984170b7e2eba4f2c265011d245e00a815902be02ac85c490987da3572469c43905ee35ca464cf83203a41ac7eb48959192242444a812f11a52426093812b122d232648488c902522792730c109004601047158891239536160808e6088c7118c3098d8491873a0438a48bf919622fc16d88c2a47316842e58509232948de2db8e5ca46b106c3f851a9a3522b7200cc08100312f5e70691a917ad48ce603822917613dbe2068fd50cf23dba918c5a1089148be20c8ecaa43b10e490e4fd19012203c3c887ab1fa148b61cf8fb6a45707947805229942e00c42ac51179b1e445a01cc1eb1531001e0888039000d0fc638683f0810f021c2698dcea44f068c2e9852f09ae28e2912c5a10d721fe43d651058846) (ReplayFast.packedGroup 6 0x4ac35d833082f71eb4700814d8d6e2572063c13302f6037c96f8c49018e104c0a885d50ba610cc291814d08a2066c252911a829b23d468e87310a02113c0a689a306c905367e2814d027a479400792ae86cb15ec3ec88051646034c45d422b97522ee41158bc882f7037c40881330826128c21784511a4231242ea85231a3a140496f80c702a2174c3988d7d0dda3a3c269817b133e0d941b586430af2269c34e417b88d605ec25690b31bfd134e44e89270af6362c83e44a3826631242ea85231a3a204496f80c7082605442e984330e623a9c22883c9126a1d5455e8a59183247b437286e90d1207b46ff84d30536128c26f80c11e621c748fb815b1ecd2af638d8e8f08d5269e2ca8b2a9023312496f80c7026605442ea8abd01be148c2278e150ba61bb46be89a71022002484549a78dda0dfc0bd89a69c2b148c22785d31d4e1294256875522a60a345c74abd989217542918d1d02661404063815101be113c44e857b0ba61cc43ec880520fa249c55e86ed1afa363470a8c3c957b249449480d3157936363769146934f12b48598b8e93472f240788d8c91eb267c10c88bd82ee4922269c523254a134c14d48bb91ea269c7ae89a2911b223445e8f5d1175454e2ba8571256a112288dc05d00d215c429b92aea13314bc8c450658c2a4192848c5d31af9422e4cf8219213215d2683cc331a0d41f680991ab1201031e099841305fe031c7e14f859a62351a74dc52f1b56326403b4e2984c2023a6d5c029004a155264cc043008e3e12110c2210ae1292e14e8a2b0d1917166d48f4b06fd135e3d689868897474c2ab40c78baa04cc1e080c71892149429785231f5e0ed402f84a51b4a45da063c0df0896031c09983bb0baa148c02f806b095a129412692af0a6e174c398856f0da2292c224444b818e175429240c782a204cc1e083bb19324b5c22585d30e62037c06340eb8e3615d2063c13307760ed4209805f048a01ac12b80c70b2a14dc7118658818f054409982ff00d6017c07582230baa031c95781a509ae13ca063c5c5018e38a474d4c998baa34742918c4982a24b1a610c5d31b56365c8484b019602306c6208229191d2eae5fb8ba9045a2ee25d1cc49193208a46104b29a2f62ca25c7cba3175608bc5c74bab9732089c5d54f938052446a79ecc2d1e7a08d41138c5c9e7b32a41148c4a9e230bd412f84131f263602779c98f141623ba2c2c5850b1e13c2768c5f31da114fe5aa8bfd0a7e2f4a6c6cbf7045e2ea26bac43104be104c6c08a2b22ca1a323a8c1a50ea1357679e829a97bb07845518d4694570a743108296929b010c5df470b9b861a0a32cd08b07f10af66ba870a84871d647884133826605446004133826621ec15e824302a2175439b865925911ede8ef8d8d12050af609982bd10f512162dd8ef28903037c14f8b20857b04cc0a880df053e2c8a15dc52317d50a7e069894c83bf00a42574133a2d604cc858815103be04cc8b5824314da357483e8a970976097c20c826d0c0207b434482991a7e0a7c0578b9f092629b4191855f057a0aec86e8bb1090a2fa424087b70f5e1dac51581d917ba454c9194d3f883234fa8b5c1330486175439b86591ab91a062e986810d0e2a5c8f68dcaa13305ec0bc92aea0fb175443f907ca0c3053c7e24133a0c205446ae81df0486300477881510baa1cdc6aa86c70892037c968813300d24aba830c1511802357495f81df048605442ea87370d163554800881507562f241a2883322d6220a235cef9050215d42b98f31090a120c9578683018211ac6194d5d82a2077c2ea852324022faa4a5c52519f921d60a18fae88931c6c224466d8d964aca0efc875048619b492f84bb0a5e14f4121832302a209b42ea87371aba3ddc2338bdd03be3ebc1a58b9e8cdb21d4121866d257a1b2480086810d0e174c8f68dcb24fe29a2336c1510baa037c28685230cd921d64a58151048621d4286857b0fb2201432c906090eb054443a8401048642643ec87e30ebe1eac88185df12fa04a48a188a924ae259284cc9810a2615ea4a5c15110ea4b14200824321320b8c222895108522a344a59257114142660a887a90fa24a82830c9851a9b20ac4c74a878d062a1a440c63b0ae921d695f88ee8cb3355436386c125d117762df90fa889329648f64243848621ec12181510cb2112483085dd0fb21f8c3af87ab146a49f441e908f1029177643a8243257e44b432c90610b9614bc0a891990bb614048d28889084216ec4408f7708ce44ac34586bf0bba174c84c8d4ca34b05442e5919925a6210a830c243257e20ca32cc151257e090c22488270cb21f643af9061110519662e5815123be220a224c86f048721d495f8151048646948e188e70b4611243ec875f0cb241740918fc512dd470e12192bf02a2239c2d184490fb21d7c97145438b3a41843af87d90bb21aec2bf8542a34b090c4f042e385c64692121c875257e054447785a325d6090c22487d90fc61d7c3d591030bbe28d493e81231f8a22a484789648487168c22487d90fc61d7c3d585df20c228d493e81231156259c1cf91c304860ee449852eb8b46100422487d90fc61d7c3d591030bbe47044ad812312ae3f144ae8ed31146090c1c283b92386249a974ca691bbd4b9e9448f5ca5cb1bb41bf4d4d9a9a17fa969cf77158a3f1243ac1510baa))) (q (q (ReplayFast.packedGroup 6 0x257c5968691128e096c33c853b05ae0c147b781d7126914ee4a3895f082a14ec49a8f3503ae0b6460f4b2d92be167c3d6880d0fa2288c594cdd713092af60e288ee956f20e40e788a095532374411900f118129be2ea87bf9c722122266c59f0fa21efc2664573930a257c94d896a81d3174c21987290dd21b9463a858b1ba60c0c2b98d1304c603a2507c1fd12d521ae20a80b703b63e448a543378b8631d216ecc0b0af5026e4c08505066e0b74507809b0132276c29ac59f0a69026e50782dd01360cdc537886a941f0b7404d803d138d0b7619b809b141e2aa404c82dd01a603ea554c03d128d283e507888914df4a247ea4a0f807a217a381c09921ed026e4aa83370156026c181857b04331f644028209931e3f544a3409b8156026c1048337086608644c7919f0af61f64402859f1faa0c764c2894720261adc05b895f0e06452c3398a6e843310cc0d1852f0b7a44e461084e1014a373c507409b84120cdc055855f0432222c04d88b284331c4c21985d31a4624d4753831c841302ac21790910af62aa43eb853b0f82467c34a821904112aa60558d2111621c4e4af91ab11dd08665dc8219054a2ea2154c71305522cc41538b2c953b10cc1d78d8d1e062a363218ab694a72edc5f882a7174d29263ec875f1345283e5dc8ba9054e2fea4d3c3051a4507be7de8d13053a0a6c1318e2303de17fa110c2210add268e4a38a0911dd267e81f8a9c91ef172c2244713991231841528b42866f02ac2e9873108661ca43728c750b16374c31f8c4f082e012473a85f50cde1c4c36983f9066e289a47ac51310451ede0e287b688f7143423d48c39e7e462a45dc1c3151922760e28e808903398473244498b3e466219fc48101ca112210cc33f04310826282820890ff143443f48778a1a480240fc1d1250d204621792428f9f00f44c447c5808236123bcc25f21711d5621a92068e3b0bd4710433181ca0cc219acd6504be10c417a912708260cd2279cbab09e51b8e1ff90308d43100471e46678cce478234fc399212d1a5e0e390328d07061c47b4659884642ea319c59d253d18ae215894e8b0310ac4aa44ffa382222a055c9810a0a02aa269c50d103d0f562d18401163102ae4c0895512ea134c05583d488d713fc4a443d587aa22c21ebc7e30f5604d21eac42b09fe263a055c46b12ea134c05588b103ff07fc4a340ab92ea174c269842107aa35f437684370b9610ac2cf85db0fc61eac45882b1237a24d4055895e87ab172c458842b0b3e176c3f187ab237a0ac43eb928705ae25ac49a84b109be47041eb83d511de160c0d185c30a5213842bc918d12bd15e61308263097115ce38d8e6d23d908464738a3112b102ae18083b103c2370410880aa8a6b34947ea86790b023d02296c40109bd13fe20184df875644ba15bc2d702650ac616f8a48855f100449041ff85b64a1a09ac42b05b63ca2089c3ff228503560ff82af0562035434b87c481371bfc0d084b10b96167c97391990fae1f642c1875f100a205c69b87ad1a5e026c08981350d660adc29644d392ea074445844a3a55a20aa240c9d505ba272a23dc50510ed09a625b826888d700f42ea8523061638b42358f1724022eda235c5d50a460c2c2868481176e112631582e9138d01de12c802700ed0fd685a8f62818f1f6440280c68267201409943b59076404c425436d8c7615ba1afca1b1a1500f601e8848867f267c1b6836b0ae90c7e014847a85a73264169431d97522ee45d582251e123c145cb42d39b5601d2099cf8914a5031e43787ad111102ae063869c807b04cc01e8f5701550b1e7eb85c31186344a104c5cb09fd02ae06f80aa82a318741aa40e9882629d422940c784c62aa2055c03d02a22ca2024c82d05a500f609980c7007a012405582f504be104c07491b5009638945158449183103a60638133007a012405582c91ed210c412f84130ba61c6c06e80e91e2202bc5b585730b2a19641db837e81d304cc06391b3007902ae8d08dd908620bd420980ab076e084c1be831d06364b7470b40ab88260bd42188dd923420134321825f01561a0c29a8f631b1e05d4074404d84be423402640ab85ea37648d08f690862097c2098d81053203040578b6b009a3d8c6c781f7002203a42ca8dee809b097c3e9820d14d241ec9574049818e012409991ad0079012609980c705ea0cc401e8f690862097c20986591ac6012406e8f111c5602ac8148e2516d60134074c5d30e3615e2024c4131ac637646fb91a0807b04cc063843105ea00f43768d65076a01241fa8ee501d1012609980c705ea00f42e98d7d0862104c6b2825f1b8642b45348f8b145500f601e8133018e10c417a825f0092069c0d280e90182046e75f80148093104c17a84311aca097c0248a75067e2a2c34492a7052d012620992cf05ea10c46b285d304be19641e487d3211a112460c8a69063e046c0248572823746847fc92ae807b04cc2e980c708620bd412f8413066200f46be8dc314d228ac1638ebf1c4900f60998413018e0bd419892cf0a1a1754291825f054605442af8d65058e383c0248b7702362ffc60c82c9174e00f41af863304121de43e786e30d3e1a84190833717e5046e21886e50e361ba485b8a8e8093012408d42c785ea0b1c6ec43658c1e2f42198c29501d219cc507417b82f622cc4b08987074a) (ReplayFast.packedGroup 6 0x1f6c3ac87c10a0a07fc4aa894707fe0b94941893507ba0f7c258820b0b0614ac4c2852d05d22122296c4b12036048c0a98191059e15848cb44c9876a031c0e880e90a0a17547c182ba876b031c0e8843b03b7175454f40e981d214b40638443123e167c2e481d114921762074c0c70a5a03a422181db0b9246dc3ec81d10ebe48640918edb0b3e28c450487bb080206844e789c9250612c42828ded20020f7c3cd83b483b707444e881db141103a629680c703a2167c22184c90b9217643ec875f100a03a45048946899307444c585cb0a0a34944a143b58b7619cc38683b509910f4621483d12285156e2918a648a5b110c063852d1312167c0e885c90bb21f8c3d587d90ebe10ec2ea850512aa1c4c4778c01220621ac51788488a5b10ac28281d10a5a23ba25ec82d0d3a190c8a34219875e3b72063c0c7039e039428985d50575031e10c80c712ea110c21989890e9a2af42ad8a1f0b92167c34889470ae608244c789851012203437f86790a561adc3e48ac3097a1e723a6c5d5157a1d34398821b240246723a6c4431312251c28285c90ae71f844c7455b8e623c1a1dac45d0ab508664ba80c71652379c10c431d875a2f2210cc59f0b9208642ec421b882a10cc0d187311fae406c6bc8f6d144e232473a828b0e4e0fe41b38ff481d323847ea88f0818f0ed44ba84430866031c18e8abd1f1a2124209830301d202dc3a689a722960d046ae8f3b0be6086c5808934863b0c745378f8d144615ca18ec1c5106607142cf83032022247c2e4831d0a0a175a18ec7d9100a1d7c51a90131215031e0638d2106062122063c59f08862af47c6831d110e172428280c70bad0c767c684330886288c2cf8989063a20243e4895f156e261218eca230e9a0c0c136898f0b3e0c7251dc5d902d21f5c3e68a3a876b0ed45964b3182d22de2596cb2912d605a4221818116f12ca62218988946b27b451a8920945f34ec38e82f7244603648338736876b0ed44ba49eb862a10dc1d88db1145d0ed61da8437075e27ac3a68848940710dc20c831503460fe41308b2b075e387494590f9187a013c6e049eb876a0ebc4f59269144e10641d7859f0b9217643ec83151112265441949eb876a110c934888693471a6c81441db8ebe076a3a6c303233d0ed64d189750e9a167c22189eb0b9217643ec88051f1a0ed23a6c0b71f0644e43a649eb910e02dc7c191390da22ff44f58a02956f1aec85149a38a0a1c4a31fc63f23b92686132809a922f0fcc1f4835088d705a42354577842a46d22b2c1690dc2159229ad04515a2406a26fc1d109bd11ae1ca81928887022c4c041db8fb223da045c08b116102ae1dd8d868117022c055817b839e2122055c08b015605ec0ed4211928e19e44c741db8a2600f44a3929312e905ee055808b007a144c4a3857b01321f6429a875f131e0cdc4d140ab8116212204dc4351c3d0236413809d106d022e55b81d111ee1f8c3d58ab703a2022c10880ab013602347c1896b0722417c1ff8946811b10e42e981d10a0a4a1c16b85d50e6e42c439486e50aee023420f825f016e28aa046c505011a10a40e883ab20be0ffc235408d9276460c4b6408b956e074447b8ab703a21f8c3d587d9100a1e3c3eb82110346167c04d817b0b86076c1ff83ab079e110c2e584b105ae0b941ee83df0b0624d42e990910a52166434c808b0972023442d41db9f06251a0bdc59f041210d40d1841f04be02dc17b81db1ab6245c0ea82890ce6035c06c8d3b06220c6c00a89a102f52ade055897482a7054c0a08aa981ae2a7606c801494db036410682ce928b082c6f2885a922f10d40d1841f04be02dc8df486b92ea1a068e0896a84230844055881911ee20645244211815620642ea859f013621ac48b87370d02232c47b87d90fc61d7c3d58211128a238c93e88e4928b1004518905f12ad1c661e590c117991a06210843905ee097c56386810b160a5489386730166347c38c884f03da1b04534468188720bdc12f86811dee347c05981ed2475245e21c85d305ee097c5368e4f204610645638a9714563afc7de486b813602ac2ea843505ee097c6f490910e6e1a6c210906701b2488c9678dc3063607ba42fc3ff11c115ce4b5895f131e485c4c240ab81560cdc04d80ab0ae6251c8c1898e8e9b257c4c7874d130915ce7c1841503460bf412f80b701d24b3c0ed886b1aea452c08b81e301b2245a074c0b7066902ae055809b05fa4aac0e280e9131e268c3af85d3189e1f6459440e990be07144c785d30e62313c074857290bf44a44c7471d875e1c72055c09b0baa217c05588f70fb21d7c4028fd511c23ccc40b485f957a0bf4718825f082610c447b87d9100a35ac809890b066a2b1c0598fbd109e036438d91a1009e014c2ba43058b961762055d1831289026e4c0809b060a2adc055809b060a381c19b803d155202ac04d83051c0e0cdc0e7888901360c1401e81cf2306217a182c955060a22c229dc6b91fb10c16055809b038a0c1463a85c311dd0c164c780ab01362af4182853b0866269c7538a1f12d6261449a83990d6e07f454e8691128e19e416c8c5118ee113c6224a9d92d610542198303016e467c691914b068a3a9c49a834103fa3cec6238c730466305229dc59f12d6257c1cc921706261ae44c28e2f1f1d0c1637690910a7634841828a9c8a77)) (q (ReplayFast.packedGroup 6 0x1acc3c3875f100a34dc8908ef3024a005c04982750cea052c4b5842d01a92af6938844288af2af44584337807a0cdc22b89471c0e110c4588849131e23bc55d903b130a1d7c96987d923fa25ea3dfd03711e1115e01e8456866f17543df803d128e0cdc50f898f18eb103461bc5cb16ef48a44c242219b2e088252ac40f24510f5620c84030fb21f8c52a8132856f0f541c282b6816b174c778852f0b72053c6cd92b1186e02d40d384d494bb053c6bb49e38b42168c47848f78f461ea440287d125424ae242fc50920911fce20689e2888b3784623885e855f10ac2228dbf055d1a862d0859d130d03ee07d86a1131225d40e588ef08361fc493c84428d4326244aa80fb0fe6175452e873712ea10ac477898f1bd225ac1c991c10d42433c3d187a90d6226143af87d10a5e34dc0918e9911ee260252ec95501f61fcc52e848512ea2614477859d080210ac2e58b190726495c4b54a5d8886297492f8975085622c44c2928d11dd2976221866512ea0f5c3d487d114ba2ddc2bd8bb38a1225ea52ec8b118ea26123f9c98914ba1fcc3328867143e25d421588b1130a49344c747f39766219c3f94bb3a4f2287c4ba83d70f521f442e591df2426280252ed01f0fe748d4221466592ea0b6c4a343d788563ca41e783ab113d03ee4aa85d51312297407d902f203e199207dc95514ba262401e90db0baa03ec6c98485007a21244ba8947130a23bc2ce87f281f725544c480fb07ad199639b866487af21dc01e83d712e903ee4aa8a5d131203ec594c50d109103ee20d81470b8206fc048803d21b62ca407d83d787ae251a594c83f07ae20da07dc29f01f529764c4803d21b60c2c2ea8e2d1652364c2e98bb3191229742ea90011b722ddc952887f176d32264c4803d21b62614458897518eb22ec4774bb38baa38b44c4803d21b6364c6bc8091061622c44ba894707561e9c5d986731df90ade20184190b420adc90949eb862a106c0a3879c8cfb0ef4208843308a2051c083914a81930ecc18a841d0346051c8c58ecb069a412c04280c88ccb00f486d830b192d198e2e583d482970ebc21985d30dda269c0a5445788661cc422b460da46a22ba2eec70103c2088c13684bb0d162fe45cb860d03b21db43f6867d0cc619942ee89eb17f619040c0871b0d5b482c5f043218d5a0c82155c6e10555282e2dc875f100a34dc40b8d2f1416048c04886b10ce644542774c738a561592630c3bb06a129e60f490ee902310347af891a8cdf237444c88d90d6e293446044578822318422b44bd897a19bc40842e1913240e446042ab8f2a1e1c170839714f20aac91f4c53872e07f46294c619fe60c22628c5cb0a12175a627c8050ebe103c40b8d370e12024409186731ff531262168e52988b0e4c62248bf8396168c20092830876378458c8393117d311e0e58c3c93930c044e44a87950e17fa622c6e10a8124362d085a312190f5e1eb857a856f1f6415b8de0987b168c910426f862610143d1826f0f1e421a195c313085a0caa61bc5b924c109ee2028fe904f509be37f87a10f461e64402826e824301840ce8120984f39f432e427b9ca209ea610c3e71d79109621283f8982730846098235044e31c2609cc37045e304a610ccb9184e08a46284879801621e260fc06500b20052482c1151c3116462c5859123e2241260ac6f317fd15e62bc85988d8b1a1c3629104981710ac6a54bdd892a25ea562c3031dbd1e7603687048f2f1e74246431b81ae410209ec31b027a3e7a39cc7390f2e3dfa05ac0b515892f4609786bb1f3a3e6a38ac71b221629a2388c5bf0eaa0ec4549826722251afe38887150cfe1a1435f8a691b8d2dde3648f76968716fc88985dd0d8e1a6c8a24b2d8b7e0ecc18a826722262a6c549875484cf107421c86c704cd29967cd8fb514c91c4652887150e221b1434d8dc6958b13b42778471096a0052561cac30cfe1a1497491ed0d8249fa561c5bf222629442ee86c70d36377a133c6c1156e29a46e08267042a40fa55bc5bf24f6099c52f4a97a4f60b3a549c67f0d0a297a546c15310b529ae34285dc928b10d44a2469987da0a661f983191d6107b6210825f0532356c21c8ac703da213c34d8699152e162c87d4a65880e41ba416c055002907be21c82f704be108483380d9244620b46e181ef042a1a6c4694a4986222a4a0a5c4371b823c0c546872c827704ec0a58014948729a48114a35860207841df8f84946314ac92c48c58b9e499a450c0d31141223e207840d111d22de2958d4483d707ac00a456185ca0ea422044fd883a29aa1cdc5cd0962140c27e438f8e6215821c3c39b071e0e1a1cdc8b707362312517c5b10aad27462078d3c939307846a38bdd158a34c206ec0dd227d04fe20d8a43027e23f40de48c9862a0d5242dc2fb10b5221e5ff8bf70de62ff2434c3cd01360f2a416c25f086a42723cec6411b520b3a0a8cd5d07e605423cdc1a3083e4b3a3a6d2091a351c4e21483d48d3b1b84912466b8b424292321c0c713010a2680086c90cd60d3c1448dac8ae716ec3648a9a8ac310cc783821a8a5b45ec43444c98962160a1e8c16912c50ed61f4845283ff251c172893481d304d44a340c7818e07442cf8443131217242ec87d70fc61e543d583d112d6031c0e8859f088603a41da89890b9217643f187ab0fae13241d583cf05ae) (ReplayFast.packedGroup 6 0x1cdc025830f0e22060416b81691312287c5bc82e1102a2ca41cc404b8baa0acc39b8169200219fc339841d22561b24191808b08720a540258a931d9643ac38a82650bfe085495b8d51059d012e0b483d10566175439b841d2256012c11181810d92287c29e832317722de44128bc9097a124c233855917a60d042318b9680971b248008323011610e41e5857305321594025807485670f444c48169143e0c8c045841123e6464c1eb844f21fe0f540bf8a67056505fe021817e87af05a48c98323011647cc1e88989143e34841eac935116217244f185d90fb61d64235896a87a30c8c045843902d216e429e85d50a5e2b0c2e9873723e60f44227866d21a22f242478b9700fa2fdc11a849308ce118c5e943d18646022c8f981691c4201f41a2cf77068a3f1218eca69183105a660085d502d20b5c191808b063a0be439b8ac30e2206045bc83d10d2608345d4825317920d6c4b543d1931218cc3f187ab05c2205443183d085c3172428682e10733207c1e8431d82d20c3c2088731089e0c742e081bd01220b5c410814a863b0f5c2bd83990fb2201418e83d482d30c8c04585d5104647cc39b8ac30e2226240c08b7912d605a445848259312209440a83ab07a1209641283d105d24312412c5c905c1208e4118bb9126a052c1738946904740444918bb890432ca407f414b8296212a349c5c10d262ac2408cba3187228845d147dd8b46167c44b47cd9046230481b88988f4f3b5c54747878baa149443f8bf48a7314e453440758f0e01d225ec5d50a4a12f23c3d0b31ba11c9e5c2856319ad1c5e5db823317d91b1e1f98a791dad0ace18a841105664612357c877150519be2ea84930a12252a287ca690a62143a269c8f509a518ce8f787ff123517f636386c1207e29a47c342678b7e0c541338a9a83cf079c0128d308acb0fcc18c8a690599143e38d86af14d112f643f8bea87af480c286888911062aec41943d58cde0f521ccc57b0fb220143af888d073226fc1eb903b120626721ebc901102223ca1eac8251042223c7af439990aa214c44e882880ef36a403b40ab882202aa158c2f704be106483442af84ca386a063c08b1162031c0e2864314de0ab67ef88ee818f07442ea8e2d0c1a031c4b742899142205211ec5a10b46226a0dfc50d1049022e4588017011606fc11e85a121c60a2418a84110fb20ebc4ca8643100a0ab452788ee855b23bc18a85a115561ac489189468513168487187db0eb225ac0b48399032508f60df9193131d06fe32184110b9208f438085a121c61f643ed87c70eb209241448315075e26540df88ef062a10cc208855f03462a540618a031656048c88c86b120561a8c6a18a8705fe3c7c4df41bf862a1c044a088e1116e068c2e08123037e3b2a144c5a121c61f5c3e6855f0c86060414482ad1662259a156c5c90a5645042b288e4851317242d090e30fae1f341248d1d128231cc49d4249881a2dda11ec643047a09244c741bf837e2acc2fe8ece849310cc20885bf0e62164438b84bd15261c9a11ec55f0b92060411e86a1130e28ec4b6423d8e622e2c092c16912d5022e00b8955011608f44588975024a10ac4f190e30fc61eac15788ef131e0b5c1ea423d9162022c00b855f12aa0494321925f0d4e35542ee86b125c2438c3ec87e30ebe1f1c3d5823d0562237c76d8930847b239c73b8970824b3474321408b802e2554045823d13c6049211ec125143e1a82092c66521c61f8c3d590c312e9022e092841d002e157c4aa86650a1e0c5421b8bb9060e0ec404585bb20021b24124834f047a43cc1bd912524f62a4c15682891d95022e2e492e1011617643ec87e30ebe1eac1eb893d12e2310c473450f92aa005c2af81810a1e18cc5bc450f8b92229c287888a8c6717240b483d111ca143e21588be824b005c4aa85c90cca3d14092808b246a190a092c3e3200229c432186730122229c3d3889e8117229c44f88ab085618ca00bc98901f6255400b81250976022c1de84110f0e143c1818fc28a1f1e1c25d808b24f210cc4d38d61021a01bc083897b0cbe143c8ae8f3316151e1e35a84bb0116407c01e87868d67403c424412581f6005c4aa81250976022c1de84330ba6495c4d38eeb0d65049601e81250f0f21244a3900f131d049625d9047011502d625d86910baa14142918bef164245ec8a6401781f6255400b81250f0e02d44c047bf9ebe25f205ac3bd144e02d43f488ef131e01bc4bd89850d6e172c42f478793021fa435a477f9096072447846b591de0724424413380c220b2092c12502660ef42199257134e25944978ea71be504ce3f483bd0866289c6b08303131e02d409946b392d637cc49a40b58866358408680b4866f407c50c898323a248a44be414b906e1fcc42241259302174c5d787e9024a052a11cca4d0d6e26120a5c03d131e278c43f857b02661f6429785b913a223ba092c5d3175e1fa401e9061024a04ce2e58c7511c229544a04125807a035642587bf1291005e07d801712a9024e45981c511e1005e19b801708863f7c22b401788863f7c55e89e30822005c4588947131e23bc55d83030176261404992d3126a25ec1d6865118a21f643ee813313321dfc1d781d5141e08e2049c3bb1391005e55e84431162263c7ef88ef15762614969897b04b6278c2e5850918a241243eb87d90d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0a5814f1bda400436490f106a643841aa8ec907da15646fd80290c3e2b3453b871520d637c20a5c08b01aa407c04580d5208e052a115d0470115052e0a5808b01aa107407f8835104e20dc41f90c1107a08ac214898921fa2b0c421414b8116035480f89470b96092207fc3150766099a06ac0ff01aa022c3f48691229a2fe206ac0ff01aa052c045912d1096209c41b883f1ada0ef442182390fb20c1211cc805189e1ac407e414b829603fe07f8a1f131e022c07f814f01aa08e41de8947155a1ac452688ee849340e44774239927a40dc47340ff81aa08e407f85cb049103fe0458147126e25244bb82e70fd2452c4c180910a2603fa124c08b028e09ac2188d610fd2452c16b80910492433407f426b92e2051449e42398472263a133c1f50e0908e64a3823911dd08564c28f5d11dd03f6697912311c1035604580d5028e106c21d892301fa287c21d821481fb0e1486083150e09035606a912d0876248c41a83a9079e1ea42e5915081ab03f44c4843b011603542e3826704d614bc64c85b920c236ac03c426b8876248c07e89890116085492b90c084cf175406582330e6e2baa07ec5c901ab10ec49189e30bb21f643f188050f560f3c1c290c101aa19ac90a86730d62143404583151d7603fc07e8091019e08cc157813b06a6009c50b80151866447a119c70321ce24fa115c5c912464b842ec87e30f560f3c49e8f6b107d085647b83ce83eb0c5475d813b03cf069c4d041ad9f2a07d4731411b8196023a060c3491d69022e01888b0809700c4191808b00961754060811b1a76134c2ad411b8062012c3e785d502360304191808b035a2b3c54f41ad8fba438c3f187ab114e13fc45240c180960c8c04580c10062012c08d8323011606b49018bf51a921c620d6c04b0236175419187cf007a1cdc2ee83cb21822f2208dc04b0f9e00c4191808b04be10c417a871d1eae0cd4814871b17fe1b84452403180960c8c04580310183299c69d40af88722b1c20c82f70176030489392ce8063175401880af153d030620c825f05ee02ec05482b1053a28ac0f38014815f012c191808b08722b1c321825f05ea0cd406080af023500c60258323011610e456386430832097c884925f0d162b0c69f8031030207b40ad8a6705e621a472b4157927a1fcc4b8404b809601d632188b080a314cc43a404b9802012c191808b0baa01d41f18157086a0c548b48737083a4004364912b15861c442b985cb0cfe2a4c38a838521d6372c2ff858f042a4adc0c581f506aa048c720912500a20b3c32582d70cbe089404881ad042f168c47741ad8bb21f643f1875f0f5606b41e788e682af01d4191808b009602a42ea81570e6e10e420e90010d9244ac561867f0e2a0604760822b05f60f2c2b983f3063217fc3ea801501b2085a115c1811d820c8c04580a9183e08ac32f83cb0cc1055e03a83230116012c05491f302ae06047608c1f0cbe08cc5fb86cb151230545fe40a984ca035c25a80a9011d08ce8f982fd08720604760850f0636307c32f8935177208cc17042258a3637aa0f3c0d90531055e191808b0baa055c8f981e682af01d429785b900960c8c04585d515861cdc17e8e21044a0d14365846f0cbe36440ab8143068218a4339829509c212d426c84d1002a0364087422b863629b4428422582d20acc875831c83cf2b0c39b409b9b1e37d4323857480eb1754025832301160b0453381e722d21cdc20e8075156e026c388822481370c5421a841d1ce2026c10a82c3152245142c6899e844b099c20e8075156e299c18a84351ce216fc91a92b7031607d406683550e1a1b045a18a690b1e3bbc28d84ef020e040416741e7809617541608323011608948f9873700ea079c1158245179108ae8268be123e601c403191cf08f22fdc5e984971199079e191808b05f62ee411182a31752079c02b825700e2018c126848b17ee11e45cb8be121922f4c30480211509079e191808b0baa47cc39b841d0872299c17d856507f2099473881e700ae01c4245801517c208ac082826b08c62faa115c2cf0bfa1c6c29c422580960c8c04582c1246a17541158737123a0bf41828bb90fb21d7c40283d5044a08cc2f98df484673a0c5fb82331e4a2e5a112cba9175608945098b9684570c8c045843914ce10743988075079608ac1e88bfb021a2fac08184f9164508ae0c08b790456363c7418be122b22fdc227851b17d60e64231c4f517f5113e496849717a60114272422b979208ac5d483d786b626d21eac5cb137e23fc44687b7188626721e8c43914d20ad454542c180960c8c04585d515861cdc17e91f31a4205a41eb804b0646022c56185d50e6e0bf48f98d2102d2113c1ea84690582186c30a84ed239e15740808bb917a62ea45cb8bf917c245c459142c180960c8c0458ac30baa1cdc17e91f31a4205a4227843908c62a3c1e882c10202478c6ff893488c70f54234804b0646022c56185d50e6e0bf48f98d2102d2113c20884390732019402c904f08c6035c13590dc88c7175439b82fd09e5113e28d83d78cbe24d46fa8baa87ab0c8c04585d515861cdc0b4804b05fa34848f985d30872123c1598c1907320b8449a43d19bea0b3a1ccc2c9058637ea170cf251bfd0ace21c871b0dca1e9a0b4c69b0dd2306203ac5f30bea29aa025cc0107a20c8c04585d50566) (q (ReplayFast.packedGroup 6 0x3f42160ce1b10590ace00b8cd90e0d05be15988ee827b05bc09e427d84fa23bc4a382b3a06e212213ec97501fa09f4157c06f12f509f6284857b0fc61eac00b895f128e4714135c06d1269099e3328954849310dc1c14239802e257a115c01713c1085e0b081a50a9d08566198d9a841f143443741e9995609cc63c41cf896214ea0d6c5d71d4a424a0b4c6bb071a425a0a5c38d0d39044e16d922c81570c4c1c68a64802f02ac00b85a30b3a167c089814b02d2287c91a88ab039e21120b4c0ab002e044c97089e30baa464c457414b8c86225c50f88d6822702ac00b859b1a66168c2d08113029605a48c9892082d3005c2cd8d3302af168c489414b923a02d448841138156005c2cd8d33087603f200bc0ab002e044c716811300ea044c00b80ab0baa1832089c1131ee61fa480f8947130202444c78fd50cf2051e40685050999044e00b80ab01fb23bc0e5897481d325dc0e588f081af25bc0e9884281ab48040e9847a81630ffc2b04017802e02c406a8fdf00e90356055801708ad02c600b8a6f0155005e07480fd01ae051c8a580b11fb6085450f80170abe255438083bd082203547458fef035a25ac49a8a8918a5035e1de80fd1fb6005c4aa80e90822251c206825b11de3a2c49a811312d60c5406b814f0f39035e06b8985024640147ae4145881a1c0414c8981101619e47998a448227068437f842d072e1b847f887390d621adc1888351029e261207ec0fd022603a209ac9470d662602089c7e9128e172c424928f130103f635a80aa81d302ac05a898e81b31fe489140d7862a0ef4208879c816b0c8c2198a270e620ef478380c71eda381a055c0b501b2251c05580d713c6005c4aa90e30fc61eac09a89750156005c06b89e321c61f64402808b016a053c20883bd02260c548c386b101fa23c43ce80e8822723bc4a3840b0342022c1de84110156005c06b89e321c61f644aa825b131e1bfc4ca8c4912d503a605580170586251a06bc08b016a217410b80b50116217407480ab002e17244aa85d90fc61eac06b813512e903a604580b51ef202ac00b855f11c2044c16040d990ba022a06bd193016b02ac00b85c912aa022c06b80e90d4217643f187ab028a02d406c842b218604d449c8215055d02d605580170b92035c0748145011619f4055808b002e172406b80e9028a051c8a587e9157202d419b414591d623840a288f081d3035c05580170b922554045822b203e4b8447388e108560b6c22240d984d625da06bc0ab002e035c0d485c90296263a06bc0ab002e1ffc3f187ab12aa035c09a822b12e9035e05580170ffe1f8c3d589550116411c074893c81ab0ef40cf40ab811602ac42e88ef011602ac06a816914ba035c1d9815701b2168c42e898f1ada260411c87d904cd05a60b481e912d6168c8e087a90fa2099a0f4c15701b203540b4843b0156175439b81e9218225ac06c81690876175439b80ab0a5e022c0ab814f085228141248e99130107a62d1808b10ba0efc17d896b23820e4c3d18c810ebe20148d18ef282af03640b485a3011602ac06a885d029e25240ab83b301ae29744a190e30fb21d7c11c90cb1e6624fa0abc5cb0802168c862893b0226417c52b852f0f521ac474c87d1089224fa06cc08b01563de424290010d9210742dd80d5029e0acc06c41139286431449d85c90e2503560b4843b0116035403981130baa1cdc3c34113811603541df80ab029e1b2480088d11af6245c3398113128e07a40ea831907da2ca453488ef14e2024481482d704fa42fc3c24113811602ac06a83bf1ef205a42ea80731652055c29287d90fc62f1c3af87ab218a40ec089883c82d3022c0b48fdb12e905a60558169011625d450c88ee82d305a44c4820f0587172481c8848841f05a416189890b46022c06a83bf0156252449e8837081e438c208843105f21f643af8805132a399c3838709063224fc358820e858705a405589890b920b045949035232620fa160d193127905a604580ab090a03540b4897481b310e42ac8557142e187c2c685950a6243841aa8a690e5a3f1c7d6868f121202a43ea80d91531035e1df8315058a3aec033801501ae099442d42b385f60efc0a786c9200223441ab8d7b122e0fb418c831703d229a4758831b1539092636586c30ba6290a0b4c16904921a42107c6731af629440f485ff041e1592124c2f9029e14bc2e981691b3619cc14a84d482d30efc0a7841102d209241598d7b06a244540f4831914d23eaa159c2f908721b2c3618a690bfe0b347a48671041a36ca124c6c70d86245a0abc57b011603fc53b887e81ff21dc2bd40ab811602ac124821501fe055c21d85d50e6e0acc16190c105810b0e10a83bf179a4314089896a858307fc1e742b38116051c80b87a3100a0a661048980849303fc04580ab028e106c06a83bf04920a62157c94912824314867429992d603fc0ab843b128e23dc0894157811603fc14c8fdb02ad0a6607f80d523e6055e0ab897684930c547918754842b0ecc4f540ff8116407c055c94711de02ac97080ff011608544b59257165a0924133d0e3131109263ec875f1412260210ac4290726198a055c0ff12ea022c3988fdb0156035207fc0ff128225242e58a5511c103fe07f88eb0fe623c207fc0ff131d052e48e85d91b16085207fc40b186d035604580d5083a) (ReplayFast.packedGroup 6 0x1b4c6e38dc3056a40420e5c513130106de5b5900d0029051680e8074825b2e6c4594075815601d207ec0c7114502ae03780aa81f710ac17040e9880e168c0e582e0815702ac4bd40b18e364b6a055c0d701560bdc05890111ed205144af40b181ae02ac11585d5016203ec39b80e90352257c07e896b12ea263c21485cb056d03a6036865f22ba2b2469d895e816308ac07d80b12472101c2d181a901d225dc4b6839f248102c62ea8737045606a46f480fd0162263a07dc0d7015607bc14a40ab81f6035c21983031ac2257c4aa822b080e035c1818413086611441c290110412068405581b7062610b44c786ff0d72353c91290551006202436e86df025a1e643c8874304ba3f8c37e812f1b9218242f841b7a47227d207dc22b036e09ec07d89550ffe1f8c3d587d90ebe25d406b822b0b46432c2ef92bb0122048c51a8934852b06dc11582950fc61eac43542958456168c628427b836e25d44af85090af61f8c3d58581115908ee2e491948457035c52088ee836f03f406b80b7083e06dc0918da110ce3e0c11d85d512be263c4c289810d7a1cdc368822b04f6130c58a41ed85ee10e412d8ac703da2aa433986870d320a5469c423b81ae347407e422b8b4e08aa0ebc1d7047507d61d981f484fb169c45b41c9883e072213cc6b51319096e05982b084370fac2c8420988262b12055c26d015500c60c38030818f0c8c063411f823e0c820fcc1870c8507ce1f983f4809b0b2402641f18b7a34a20e4c1a3058d06661f98fac82df0ff47e84113833236da06bc0ab128d02c65cd8988815702c40558a1902de01bc05880ab143223bc2d1801712be044c4bd80d712321cc40a2d239131d035e4bd895f143224d406b915d0cbe07c40eb83a312aa2e644c78bcb04b60b640e4814483e3197c21984170b761cc47ac8f2b1fc2301c7098b9f22ba48cc4964113816202ac50c86b500da044a09ac71b240a3442089c239080a02c40558a19002e23bc49a85a303ae035c4aa82d903e20e8c089898f0d721eb4404880b0f221e0c19981ab04f1044e4aa89350866105c3988f2b12d6384c08940d7926a075c17e9011131e1ae43d683a310121e4406b896b076e3b8c037813483e302ac00b81f0839307e40f98fed1cb242aa09ac97b0cbe4574612412f8746435a055c947130a02c410d84150392167405580170412103415988090f22257c42482c3131204bc49a83c11ac605b44aa827d02690b0e2e491d923f2048c2898eb30b822602104c209131d09f66c480ad23c908260588209043702ac00b895f0d6a150c4774209a036067451341c992f6005c10486d10436145405881c9015617544af86bb04fa048c759914b0b8200bc2938cc908be260213ec515131e09ee7e491f8835b16742e481ac843702ac42441c992f6086c2ce8515039223ba10dc21b0156005c420883b2472212a10dc20912f507260e482dc841302c405587310cdd05d60ba81fd95f209d48a74175986245bc648414798ae33341038b80827320ec0e488e2815701b4055412f8d7210340eb83a301ae0cb44b58311076e0df2055c9850156005c4af82af202620243a1915d25460e8c49a40ab931e02c400b821b015602c400b85d30866289c3988baf0e520e1436c895f1302261435d86fb0fee1d7c2d288ee815704bc05581390b92262209cc0170da212ec348859f0412263c4c48803101219e43f087c9130a1bfc35b852b159647d2055c0b101563f7c4c0412f816202ac00b821a8157005c055895f130a23bc4c4812f23b2263a055c239016223bc9368985034210140588417002e04bc5138731070a0f047b690a9015625a4499895303ae096c53f832a815710140558bd103ae24a2089c1fd182d02c6058897481af10140eb82c48163251c06b80b10226005c4af814b1091035e16080b1827209f408980d7002e051c161806d1faa20243c8867901620b6c2518931073e1ae417281d704f502c67ea880f0f5605c40bb817521820f1447e8ffd0da20b9c4988967085202c2173c6b719690b6e0a4852f03763a1c0cf83e7014a015409042c38272263a0a3c1390226035c00b814700da249a0a3c9611faa203c3d585d50162109c21489570ba61bb4939413984fa406c6bc805520ed044e09c898081af04e413e82c30292035c16d81131d0e02444c590f5028e3f52170c5c923d1052e17485131741044e00b80d705b6044c2e4859f131e14148ca4113a306258206bc13912fe0b6c09c801701ae18ac86f895b1306044c4a740d785b609f41618139002e052486f895b13062e6c0a591e701ae259436c81bb1d0e04f493788fd0426308216dc27d1fa60b0e09c898113120b0c09c80170baa1b44348898f0e6e261435b8d16858704e47d4827d002e141480d81230b92175c3ec82c30b92175c3ec87c721262612161c7c70f7635e4048901b024625746a186b1220a19cc51b423b85ce08ea09cc13912e908ee1d1823a8273251c09c82c310920ba45948ba104710b161c49086858725d409c82c183a62122115c6bd1ee2382c2a2413984fa407443282c113f6172c80b8139024606e405c85c1002e27fc4fc822b13c21af47b888090f92151422e84eb096a20b2115c50123f208aa160c27d10ca407435087f107d20fec80b8139024606e405c801705822aa4133898f056626144af86bd073e))) (q (q (ReplayFast.packedGroup 6 0x3244b540e98de21cb205ec04b12bd02e61748946816b06ec716409387d2386a025c04b012600b405a80ab103102d60168093205e012e0258093028a00b471684230b86111c0a482c10096108c2e18093088e048c6bc802d1c5a25c406b803d018626244b78505035902a644182e9139d024e04980a9239a23ba054c0b50096024c0fc812d074a00b4211919107a644ac091814101aa0ff407d80b9103e099c054815301d2005205cc0b91766089425a80bc81d3108c0fc84df0af610a44b587db048603a207dc3fd02460e940fc8d550aa21ac428084df01f615ea096c0930272052c2e583a5139a23ac09586bb0259052e0168157005a244c09cc0b50096024c0fc83a50846464409180d5130a1aec096857f147e1f2c3d58747233504b62ce83fd23be2c6407dc7d907b21e3c19740b58096024c06a80b511de2ca48d540b587fa00b41d281f9084634746bc901b015a048c07d8d9f22562ca426f881f016a15ec21383d908520b5c4b587d90fb6084c55b878f0eb20cbc0c886b102ca3b641c18a69155d03ee016818703f2347421183fd0b7e0c8c84f85351c1e2ca426f881f016a10a416b896b124625141058a9681d32adc10980e88127071404940e99abe389c1244093812603540748d1d01f6035c46082e924062e8207dc09301d2347409640e981aa03a406b8815113e052c45440e981d204e44c485c901aa0e7c1fe804b01261b1442488b11302072c2cf910f16320bac9628429126a25ac1dc828a81d304e44c485c901aa0e7c1fe8fa921c62c643eb83dd07be26044c2852b0991024e04980e90272262442488ef0ffe4a644c040e981260e7c02580fb01d200f406b888b01ae168c34b889e81d3012c04980fb073e0ff44c480e911de168c34b87ff0fb21f8c3af87ab03620f3c04882d7036a108493a40e991de160407440fb81f61f3c096c0d7102903ee896839f07fa03ec87187d90fc6205441388390ebe1eac06b81b1079e108412f868b01220b5c14e409381264b2c0964139888600f406b4093805a024c01681391226055e2a189f8827300b40ab802d131204b487187d90ebe229c025802d0baa035c345850d1226101c82e81b10246024484a8215099e2faa096c02d10f5024e01e80d7114d012e025809303a203560168974817b4a0460f40b5a1b6207a049c02d03b5012e45880ab04ba00f44c789890096024c68e823b005a0352049c02d015640ba025c0ab035e0972016c0b5005a01d405e80af12be024c05e802d00ea44247ef804a812702d40168075017a02ec09c82fd224e104c219825f07f20c4414b81d5053a19cc8848fdf015608f40bd8407025a024c86c86b9071a0af20bdc89b11260e34204817a825b00b405580751fbe02f4884812c82f71ae415e41398866086c34d8576817b00b405a82fd202208e401680751fbe02ac22b802d00ea3f7c055812d009702f4025412d825a236c46e889920e648e446c92d311a902f683188ee809700b41598074805b02f405a82f50866012c808802c8097097c17a8f69158e012c70383351d7e4822016c0bd007a2624016820f02f604e468e81f9114625844ad8a19097e25720bdc17b005a083c05e85d51a3a0aea0bdc0b5005a02f4107803d1312172448685db0fb205ec17a84131ad6242a0bdc02d12c102f611c802d805a02d42ea80bd0e623d5c06b8e071fae35e45408b2919f902f6016817b017906d606b889e817b00b405a80bd1162035c8d6803d131221dc2e590df036a36842eb87d90fb625ac402874302d2135a0dad1950efd02f601685d504f6347413c402d864600b40fc81ef10920a544c7402d816a10cc0df802d0e62097417a825f0392230a016c2090f9e0aac0df812d016a1e6c12f82f5082a068c19184330baa02f48a48d95235e00b4788811f20523c4c43b85230e422fcc2cc81b516a60ca461681f703e6383c6f742098556035c221820913110aae0df8d1d04b9082606b812c837f0c8c2ea81bf0e621abc0f7c731082e02d435381ef01ae289c7ee83c8837f02d4155823d055a104c3e782f50b9208240df85db0fb235ac45942ad8f9a0aae06b81af835e1f3a145d0850457082c373421b84be0bd42098d81224e1c2a0d7cb9b131d02d60d780b5018f02ac15840b5835e031c39884330436105c15580b5202204e45198a151fae406c6bc8309051611542f541af818e06bc0c381f9055608ac06387311c0e2ca480c8cfc8557379c063422b871e115a0d7c8b1018e035c7c688ef018e06bc0fc8baf0b8e27320d7c1af038b02ac45841af835206bc06387310baa037c43b8523168a45ec42441af818e1cc42ea86a701ae382411540c7835e061c063895f038a06bc0fc82ad055507160d781c520b206bc0fc82ab05673f7c8e689208477168411d42ab855606bc0c382b1818e257a155c1af131e061c5378849052b404c40687d1246106be458825d035e286468e80ab007a26244c78295130a26040e584be835f255405585d504f223bc12e898f015600f44c485c90b420a54207917b0a1a176c3eb87d90ebe201440b81af1de634bc04881230ce61ac45cd895f230e291c4b582ab12690a56055884884f7035c537425d81ae22c2115c2891e8d06fe5cd81be841308f44098e0d113506660cc89088393268c0e441ef8866086c20b85bf08b61afc342867f1ffe) (ReplayFast.packedGroup 6 0x102c0d9827e8333091c77340b38422260201cc41907f2437401c80b307ce390a090c19b024106466798ce517ba33320bdc10d239105ce255802908f1054e21b8a691fcd005e00b8516829b16cc2f4414b87720bcc031828b1fca1f4a089c1991b9503de1e688b50d0623b45a840b7996208a462640638446421417980b702e6018c24980f7022606b414d8eab0c3a12a45fe8b9717a6183c5aa41138ef2421417980b70282018c03580f7083e097c6a3807302b2041470740f780c6124c0b980b7210a0bcc105822304da0a8c1ac811304ae0934038829b1d56187c0a580f715c230b45db8ba71cf618b4695820281ef124c07b8ad9176a2e44261885881ef212407b8ae282972e645dd8bed15ca1ed45ea4113841602dc84282f302264194373411384160bcc842825903ca1b9a031c2f3016e42140d780b7210a0bcc0a081730322018c3bc8f1b083e104c12f8d4704160a8c0a982930082457c0a5825907721c6c390873718421b5c08988950299054e84282f3016e05ec14d406383221de48428173016e0bcc0a0841f04be351c0f1829b1d56185430f861d1e360a8c031802500ce088c0a6815325b230b41b28bf282a722c40a9812710de279c28889e8832306443bc41af8c6e419432b4173816e4214179817320ca03ac14d824f045506b60bd9084832304142904173a10a05cc0bdc1e5041609343734173816e42141798141083e104c1058259077205b6458816991de055e0e1897482a7054c41785031061054e283850b1229052e6038bf517d212640a5414d95a62d3c5a68b530f162d5a0a5cb9f180e2bac5e08a3d176102de0a580b71f161de20a5c7790293020c0809070828b27fc0e188f08283097c84d8d5a827316dc6998030825f49dc5b5412d8dd2350207fc5cf1b4503ae30a8eaa813310047518eda812b0254479809911f5025604a8097132d036621c8f1c81ab0b5c138827304ea2bba064cfb1131d02fe037865e815b26240568093131d02b64af802d11de353c40487c91f36200c3e085af130a16c42e88e470a3a147c4c0897b0736479c34a86d90dc21cb421b896a8127005c7d8898c80630364016803d131200c42db852f1ffa36ac9138360806300f44c4802d0b6e397401885cf0bd203f406c80a901aa06e4056816d0192157432f80f1239e016c05f8093002a304479680df0112065c1f280eb059903263688661016a032407f896b130a263c4af8393241d03fe21e8cb48193035c36c89f113f227844ff89cb071a0322056c1b90b6e06741e28c11088e016c05683e7036d03f684890bd11790356016803d131216dc06a80d9806200b401e89890b9e16dc2f48e5d015201cc2568da3094a12a406c8ee30d221b4431488bd078a05b48f280d701f71c6c13491ec81af035c1af40d9829214bc51c81f1093e15ba06bc6b10fca286c68640d58a423972018c031005903262d380d88127170405f8015012606f2017c4dd005d031e06389c10d7226b2063c6b70d7626ba05ecf210f3502d605a814d13d902d635d86b9130d02a601e8989005a22442db8d1d1cba0174290403d807a022e810802c807b00f44af4087805a16dc2908e4680eb1b844b5403d807a012e804802c807b012c01e8da1017a25d41cf86b9109202e44b584290116251a01ec02d0062012c4c78075007a0e7c35c8087018e02a44b589cf015710a40454087988a25aa03ac02d009600c44c7897108123d7c404874302d2258a025c02d007a212405e8975009604f46d081bb1ffa409c1f383e901560c3c043839f128e01d44c0404b92ea02f4424802d00621b442e8803d073e1ae4063894700ea26046d1897b009602d449a40c78d720e7c2db81a3083e347496784470622048c8ec8f8f0b5625f2043c1bb07d23ff409e84350372021c38d884e817b00b4018898e816b0ee465a40ab8ba216dc2f3843504160ee402d837b00e602fc38d848105a9022e20484411f6e15f4137407585d219e404c86e31fa9012e0eb812f0f021ff201ec02d2042257c02580751b42212421d830b258a45ec01e404b805a16dc03a804b130a16041cf843b23b21d2c09192cd21b5021e7fe81bb027a02fc0b98045184101d6016900912e9012e4c7802d064600c63978030807b037c59940319af23f4c50a8fd70c3a170c0d185d11f4240f478686d30cb21a940438724805b263400bc031009600b42ea80170156183403a40178062012c00b8419005a175401e88471c5a02d44c48d1d203e0b044bb897112de21dc25f404b811602ac02580bd03a2228a05ec04b005a2562045c04b005a25640e9883a806300b401880bd002e10e4563808b01560324063896b01aa2124918898e81ab10643ec80d7100a07846d78f010ce63bca064c0bd002e022c0188439158e031c01680ab0f9e03244b580d701fe347406a40d78fc61eac4ba884910c224d206ad25f0c65032612f8419087207841798d4701923c04814865b1515032620c81e1141a344c78040c788320ecc0f381f5062a3b7475d81ea8063012c063804b019200c44af40c98096255406a842b01fa035c3e785c90192212496280fb0396347462388ee81f7035c3e78de3131d032602580fd01ae1f3c2e4895501aa10ac0648d1d10924b1461e88ee819302f402580fd01aa255442492c5039615ec3f187ab05c60f3c20088ef0726)) (q (ReplayFast.packedGroup 6 0x49e3188ea080673d940199130822f257c093812a81b72c1c67384c7198103361dd834c8177095c0cc8c4a814f106414d8151052d02861d88fbe803300b418080190cbe174463f830305ee3e5c0f8816905ae028432f85d118fe0eb44ba803591de1604200843f0f461d7c76d898480330c0c17b83011f2e07c42e8801918fe00d4050c9b90756079a01ac01900b2041c0868fa106060bdc18080a71f2e07c401a8169022e02c4142828f01b63b440fc81c8803304341818301014e3e5c0f88035003205a434a80bb019a0eb405040cd8176045c0818107021a3e841818301014e3e5c0f8803502d227dc1d380cc822f041c2e8810d06060bdc1808f9703e200d400c81690d2a296477a81e30d1207bc53d40cd93022f5c14280db1da207e474a8203178d028605083cb212239bc8af40bb820e04347d083030602029c7cb81f1006a05a44dd89b9017626041d58bd7050a3b4474a82a103f246a205dc107021a0c0c18080a71f2e07c401a81691dea37f414281f9075602865e38bcb09362f0a00cc01903e23e5c053830302ad006601a830105ee045c00c8145019a05b45fd85011f420c0417b826d01ca2a9c70280bb1d56300c260810715ca006c30587b10e9202840408103164905b65ec8bd5154e38120a2c493028a2f646138bd4828b124c24a8145154e1fbc7578be2828b30142ae8be6819b006408b8bfb0602174417b85011f4226ec63f8035154e38140818b25020e05140b684f717c5006608b801917f61404326849b019a079205dc0bb1d2e078a0f2c2f7154e3e8401a8301020e3a5c0a289bb1302078e01a80a706020c0c77a8dfd050a0a3c0fc8b8e819b0bdc553864d0a023e842e8803518fe03340838145095e05b601a81f11f2e0c0417b830305ae08fc0f140cd8a020bdc5538fa1006a041c0a285011f420bdc7478aa70ba231fc366864d1f2e029c18083031d2e01940b68b8f079a0f2c20c8209086e03340ad820f04c61d420b6c501006a0a3c77a89808033045c2808fa10ba200d4053830105ee0c0c5308bd9154e3a3c0b68c7f0d9a2f6c08381031d2e2b740a28b1f174a0064114822f172a08445e140198c0a00d40f88f9706020c0c16b826d01ca00645ca828f03c73bd40f2416d8a023e8401a816d05ee2a9c28081070206051458f89791dea08fc27b8bce82db12647578bce822f00d45e9803506020bdc08b8aa7021a3e840f1849302da38145f641e385ee2a9c18081e30cba2fb20f1c16d092e3abc5ef416d85ee2a9c13680e5020e2b8400d81450c921ec43a480a10102040c590414589763aac5eb4117821a2fc201ac5d11f82043436b8f15006a029c7cb815d0832139c70c8117069e0e1417b902d060200cc2f38e330be6087455389050b6a048c0f8830305ae0f2c84882490db2078c4ff8145079e1e943ac8194806b04340f88f97014e0c0417b8303042a06d42e88a11079a00d401485e70dae38cc07b847502da17cc02c821c8437161c776416d82da2e3a10ac2150832041c08681d1020638a40da821b06a60d444008317183d086e0148e48842b043401480a706020c0c0da83cb042a3924104421595aa3c52108c28303f1083e21b8a5f256e4a12104c4191191080e5e284f7163907e61e5922f079907ce1c383a1118d07c605388b083df10dc53940f782ba03da0f2c9b711f622ec4de415783ca055a0f5cabb13fd079e46f8925181624c20abc1571225079645881c311dd078e4ba840303c610ac560895083c7100c22087a30ebe06e40e18d3683b71bb40e740c9930a03244c441d787ee15e20eac5b10059029e01680a7021a3e820e9c0ad13bd07462c48e9e839f3be472e41cb8b6641447e040a7805a04340538e46839308745c740b197ae2602053c30100de04340838103005a17b42e886d71482018418185890b6638a405880a7025f197c05686d113be27dc7018d0a8163161c0588b6b23aa162477c812f0e59029e0308055153204340538121038b161c0dfce470059029e4c0806100aa2a64180806f1542041c0868419069a138c4008b08811f0984053808f096e292a0ddc05500c20424082923d026506e648981b3123d06de2e883ef04be098c9618f1c8367039402b88b1005a05bc2d888ef1fa621945118a1f1ffa263c7238981128e257c0488501039d05be0b7802d035e2614064c1b312d6311406441b391de10042af80ad086e13f44c78f5f0d6e20243a1826b07521bf432882ae835f00b40b788b1130a23bc0d781c31db604a40928a310ec210dc4af87c909fa09f44c7416f930a00b407281a900ae05bc4af86bb1f2e17447d88fc10da21a440598d0e82df40844584057805a061c2af843b00ae25ac0c0812507221b84477816f143e257c1e38b7f15123ec44c78e4d0d722df20b7c6e1072226142a080c880af212447783ab1f2e16dc21b925302de1fc42238f2d024602440528947131e02cc4c08fd510121b8c3e481ff04fa261402b8d9e82df10dc92983ab0836257c0d983e9086e494c7cb843b128e05bc091901718220a6405980910dc6099c0ff810110b505be21b92531f2e05bc80b869101662dba0b7c41b12be10dc929898f0d720fa47cb843b036a0a640b78267151a07fa0dac5d11f8106ce4c28c7d131d04ae4af812b1235057e297853702bd06c632f8cb0835f070c2008f26835b) (ReplayFast.packedGroup 6 0x32820dccc010bc606e45fb40ab8d7202aa16ad10117d90b3635c839f231e0f3a164c4cf0a910b1e6478c8304ce3212162c3e51d090b0e3938cfa83cb07cc0f289b1071626aa0f2c3a103c90b0632f816a857b2ce459e8267168d0aee4ba82eb12690ade58682b59606099c583429d853a00b2155c2ab033d0ace81580d685632ffc157cd5917f90ab65ff8bc90dee2fda155d13121da28ba150d26b005900f601e8988853b0b5c94e40c584ca097c0624299877e01d2131c26300590a5e4ba81c711dd0a560e884e885271464016429181fe00b2145c5f31d290a060398074847701bc11d423f987e241a0ccc981130a23bc0598f33033108767be802c83ff2dec6528563196d06b62db803d1e5e26220ccc129035902962ba84a5039d01d6016807502660a3c02e8069077a0edc0cd819d014a10cc6ea91eb0e6604f47a98e6b1512371477086ab1d1e07dc8f2826507f2113440840a5805a01d4099828f077a0edc0cd8dd50fbe47ac71a87330ba204f473585191eaa1aac747823f014904f66ea8e35200642f42c39178826701d40169175005a01d47be8075005a1ccc053cf750059029634886d1028a031c687407580ea0874053808d9e9e2fda03ac05d00de087405380a5005a066c0ce807501fe04cc1c28fb112ea02341d986ed033102364b588ef085210048e087a3100a4ae425987bf130501d610e80a7005a066c4c4808d17fe1ab42528fb10ba21b5c0cc83b300e9023609e8ea9051e01bc05380a5005a07fc5448fc7078a3ec42e88da30d1a0234140871b0e3e0a2c1f9825f1b4e43545dc428f834e06948f2428b88320fe453a8a63049205244844281883217448be81b7045210e486a8249177108a631f872a811b032c04641ff84520ecc053802d09523ec47238e4b0b6207fa114c0a7043a2fdc754819d095e0a046078459172e2ea4114893485030ecc0538093016a4a4210ec0a7005a066c0ce865f094e12ac256821b22f226243568dc50f120ecc2ac8fb103ff02d45fe41db8ba200b20e9cdff132105ae0b58bf683732f4c1358bea82d72f841338bd2827b129425084a7252904de2e785ed0bd2129409b40a7814a029c47741338b62410c2e78ee9094204ca053c0a71092071c4ba4133843615c2097c843038e25ba07ec02908ea03462d8915a814f04bc084810d014a029c07e80ad00aa018403780d1033a0f1412181b908ea11dc400813d0be6188c099911502d60874580892a83730294037802d01fa3d3c0978243014e0f140828109021a3ec4030819d191e06e42d8813d0aaa04cc2c9816b1c5242220dcc1d31ea104be01685d11f6203f4053806f014a1b5c09740fd814e00b40cd83c501fa076a053c05500de00b40cd80a71de204cc14081ff1e9e06e2140c06f050907fe2e88109020a3ab47a5828124ee1cb20dcc0a71de204cc037802d00c2197c2e8819b0ae2164c10d81bb021a0424647816b2111029e037802d0ba2034473780a70dae03268eb8f4f0cbe0642053c06f005a197c7d880d1014a0674086810903723d3c5b08975019207fc1a180a6850b173c10d91d5039d078e2c481e282d72aa44f240d1805a06d40684121836a00b2068c02d2496354c42480d10cbe3d3c58680e7168d04460d58b0c81a32124011802d0b66066c0ce81871c8e1464121859709ba2b3403c80371e9e33345b68b89168e007c0888ce501a2086439d875302d502960168139033a16dc22383e718220424052821b02410a0e3488af315da2bf457d8229028909fe249865284fb124c230427b893a25ea13cc51112f509c6285897a84df140c4bd426b893625ea134c49912f5099e24b897a8387193c4bd404d85e6013204cc1c30131072e28e81ca84130eec10440178936005a066c4110199049e0858290807700ec093426381ca04e20b9c61902e504b62e9812c84c313f4016404d8872013212ec3a7073a0e444d441f3870e07cc45c425b8b6e304401287fa849f086c7d7401190f200440ad4249860e00641864243895a3a2211fc25f082610c41fc423d8b660a6c51684ee811b1a4404680b315cd08ee400873d1af6151c3658dab08ed08e62d9802c84570b7c4eb40e380323ef4554810e8023004c00880e282df270c0b789b8844b13044c0408f8b6a00b203bc027008e3d2c737855d0b9e01dc20c81e100f201ec0878fc11de200540dd8e23011e164c14e921b0e1a035a03bce950be6009c0fb824d0bf639bc2e780470aba3d2c68d912700ee179c1158239044a17cc2fd86d501ad01de2c485e31df238a40878b6b00ed08e62d8852f24c62ef42aa422b90023c2c2678db8844b108401381f7044a1c34369829d24c6426408a8e22844b093406b422184a2197a10cc47f12f501de3b98076842b21cc40d421188be25ea107c7df0059082617f81e1226d080e7f5802c83f31ccc01641f18a5e19a204cc3ab013107b67d0802c83cf0ec483a408d8466023442141e5872a27720f1c58f0bd1072608f8424823b3b541b5804f0ba6066c08e812d22fd04762e9804f044204740be41998da2221a0b6c69f14920d8a0abc411043102be0e687f4807302bc20c81ed003210e412d8ac71552097c0478ebf244600e2090c0550241054630d8e7e81ab035457a41459302266c33c89c4825745545cc8c0d1725005e2618d6f0f86005a019c03324b9)))) (q (q (ReplayFast.packedGroup 6 0x4be09788e883c7334c67582671a15076645e81770b8a06ee1dc8074836b197c01a8d708367499401a865e8333097c6b982ca829b1cd409c41359c7e471a086c26705b1042e1fe87570eb21e3c3d28fce81ff086467240fd8e663d6a074c54b1e1d031612e81e4818718dc05dc65f006a195a04ec51d0059026628f802c80ef3a542f98e6f0212011c00c80271e4a07dc03d80771de2078c0dd408d999e34241338ce6807f09e44c0403b852e212201ac2470caa17cc74a8257011a00d430a803b1956185c680861b185a088c30c8cc7004218443b480e118be336c12a803f1452321c73480e8807700ec01a808d04aa321a01dc0990c36023401a8c2d04ae186430a86170caa17cc300822305ae09cc74a809d0ed2038405d80e5018600ec15180df055100ee11182d704e602743b480e10076312c5148ca28077039411182d704e602743b687ed0ed2038462d8a29197e337c66e832700763a4c33d8b3b12be2c1425d88571c75030e2f98e95154e1c6c15180c31896318c37a8c648177088c30086170c2a18640468257006a186c61682d704e602743b6878d0ed203842f986551d2a026407e82ef05460aa452982f1018a02ea07ecaa70e360a8c17680c3189610f45d340c39452338465186f519bd027606181d9227a327a04cc61b011a00d461682570c32185430b86550be6088c04c80e50032091c74a8d031996319c6468ce3018609cc01f87690eea038404e8d0481d30a8c5538cfe818b0a9c6564099805a091c01a8257011a195411180988187008443881e90c22322c1398d008133186c61686190c2e17cc3008ccb18ce32bc01081dd0ed2038404c8aa7054628a474a8ce28133487468280df00762d1201ac0350132212201ac0f10212419406186150c2e00b428e80350165030e30a86171a1e095c078802d1a32185c30a802d006a185412b8cb301fa195430a86190c36095c04c80f1048e17cc74a802d01d2030c07f8c7719360a8c1538aa71a29030e0118f8b018a324486d826d0185031621c8f810596085409c80c481d3195430a8619005a03f429085b309e203a40208db281ff195430a86190c36091c2f98e95044631dc66a8cf11876042c51440e98caa03f430b86150c32186c12b809901e2091c01685210b0a30cc2f98e950bee341c4368353154644448e482cb22f243cc55380e881fb195430a86190c3603c412385f31d2a041408481751922030e6678c3119ce2d2431a8c6a813303fc04c80f1048e2cbc5d480ed1881026632a80fd0132030c0788b328187030c086809903f6095c07882cf18f63e0438d896b06ba3252086c10d0132095c30d86190c02088c553829f026a00ec3bb876b01e2306c63d839f03ba0084641413584aa324a086c65501ca149439980c2821700848b640c38caa039429285210b6644cc2f4409983f6026432a80e522661494061814d0a41030e32a80e50a4a14842d980ff1646030c02d90031c89030e32a80e50a4a03fc591873301860a5c09c91cb1e59030e32a82d701ca1484162833f20ca030c14b40ff8caa03f607285250a4216cc30c8615008238946d984f0813307ec15280fd01fe033c32a82570c360b5c07285250c2a185c0858ec7021a2a9c04c82c508720b2c6c38aa313a6272c3a0895e821b033c16b81fb059e45ea085c2a501da07ec12b8617055e2ffc16b80e50e3e1c6c7e6852c81ff03b406782570c360b5c32a80e50a4a185430b827305d2255416782c5230210e41658aa312be03fc38d82b081ff361c5ce89fe81fb0a9406781fb04ae186c16b86150c2e2554167843905962a8c4af81351975027651482a3154d0266162922a811b1954046826f1301023630a86190a0200b42d98294806b1cbc7634019803206cc4c44019805a006472f80ff0069006607e821d01fe05a404c81870032057408b8b54803300b428e898101fa087407f8169036a006416b8203011a1cbc04e408d81fa087407f8169011a244a07fc02d0b9e043492740338a5e173c0198f650be60b6c007848d0ae215bc3768da4813300b42e78099249e042c60e4099836a00b42e780fd043a006416b8169006a026407f8fc10a5e16c44c08199013b0f3c4c7809d0f45066680086c91e7103fe01685cf18fd02764028fd5047d026607e821d02d200b42e78913011a3f044c0408d843a00644e5809d011a042c571408d843a00644e580ff005900d607e821d02d2006401680350a3e02344c080991396244c07fcfa11ada27fa04cc08d005a00d428f80fd043a05a40da801905ae23bc4c085ad01320f6c4a38fa1033102665038098811b00b407f8035843a25d407e808d05f608740da82d70069023607e821d02d2197c046403582d200d216ecd790d2104fe2db813e836b03f41d582dc836708744ba80fd0756024c0d98187043a006401682d7035e251c4c7816911de35b41e789810f46147450541b3835206cc16e40fd805a06d407e42e19d723d8439642dd843a25d210dc5cf1b1e445c8bc419195aa00b2083c369005903f6458806d01f9040e397802c81fb22c416e806f0cbe08741248055021a041c081802d043607444f280fd09163d3c0c840fda3ae367407e42df8696035a16ec8b1021a0874124802d03a2040c083806f00c227945b58284813302644e742db8bea11bc25c422984521ca216ccb81031a) (q (ReplayFast.packedGroup 6 0x2dcc5ae835d12510c9e5ba8b5f06ba089c494431d84ba2bc45ad8c6f063a06ac5cb431d985e30d4117835d11f109fe034865f00d23d3c672413783ee013c03c84a5095a04dc672831f198201d418f8197194a2dac0fb804f00f208fc5b3831d18b218b4117827f0f3e30ac37b86f919da33bc6758625065109fe303876b0fd609fa18ec075194a0ddc8ab413783ee013c03c84ad094a01d40cf81371e32329418e8ce4826f07dc0278079094a30ac0fb804f00f204dc252857500ea0cb41938bc50e3607fc197c13900750cae1a4870e864f12941938c59026e129401691e50aea01d40cf831f051e08fc04d8e1106ea099418e832b06e10c9e252807503f64b94193432d83ee013c03c84a5095a3392195c0c10e1d0ca673980fa864f08d44da8321a48e2e0a11fc1f7009e075410f852f193236ac182823f00f10c7e0fb804f063e087c64c8ee8863f07dc027831b00ea32940b981f7009e0c6c0148ce5063e2d9c0cb9177038a12a4696831c863f07dc027831b02e63394014807502460f8416d8f93063b1be4675431b8052011c25080788633002c007807886232d9c5b2826716d90bb6039821113090b86138884885af08e40d38d56819307dc06442b383ee02ec0da836c847710a492a42318c3a1e4a0f8c52f0609073e05d81b5110103260ea81f080ef0a5c04782390192087c03b81d3033a065c0e78e7305de07dc027829704720bf40f28661017e2bda0f2c1f7009e212205fc507025d01de03b81d3043e0a5c11c83f080ef01dc0cf82970472087c0f4808f019202fc257831281933b447668073017502fe2b680d680ef0a5c11c821f03d207dc0e9808f038a01d490d82990502095c8b080b500df33e4669826b1a1501b600c8da680c3076c170405583b6013e036807500de018402a8019009e02fc8ed8db51b5201dc1188934817f01b4037804f017e044c047820d00ea02b205fc55d009d02b674a8f4b0565013e0f282d703f2018403782ed03ca0c3406481091ffa01b403a8019009e0c4463d80ad0cbe0b1c647849110020a6c60d8175046a264a027c06100de0bb40f2830d019204247fe81d5009e01b411d80bf063508ee084806d00ea01bc00c83190922200411d80d5053602b44e5431b887a26e44fe823701fd0796036806f00ea0bb406491d7063207940fc91348633329465082670361079603782ed23ae013c0368019017e0b1c21e831903ca333218cc04f00de0bb48eb8019017e0b1c21e831913f10326176806d00de0834064431984222602189c313198a33041348ccc86270c4c66b826719e50c4e5ee826b19c90c460ea806d00ea01bc00c823b0cbe0b1a186d1bb0a5e065c068430781261a420f2c237137100b60f2802c806700cc016414d829a00b207ec0fd005901de03b802c8437086c016413f827e00b20dcc1b9005904de09b802c835b06b401640a5814a00b2068c0d100590c16762802c827b04f40164303a00600b2155c2ab0059093e127802c827304e4016425b84b600b211ec23d00590a16142802c86033b0c01642ffa41a00b217ed23700590bee928802c839f073c01642f99f9600b217bc8c500590bce927802c8397072c01641b7836e00b20e8c1d100590bc6797802c85df38d401642ed9f8200b206cc0d900590bae94b802c85d3499c01642e7a48a00b2172d25b00590b8e931802c85b7368c01642d99ef600b216bcf5500590b2e908802c858b47fc01642c1a3d600b2158d02700590abe8b1802c85533d0c01642a7a15e00b214bce5d00590a5680a802c84f33cb401642739f4600b2137c90f0059097e7cb802c84bb3044016421f9cbe00b2109ce6b0059060e0c1802c841b1b5c01641ff9baa00b20fbc5cf005907ce39a802c83a717b401641bd8bd200b2089c5e7005903162f2802c817b178c01640a98bc200b2029c5b70059013e016804f1f8201b403a806f17c2014c36b8beb23ae2f745e940538032042416084911422200413b91590536266a027c55d005a3f04037806100da015402786d70bce475c0dc404f805a00648ed8109217a36a474a8797009a01dc52d82770536074a026c0931da1002601685b7083e111c0168009083e097c02684350ea21d32026c04d0012044c10f85fb017900260168f97015209bc025804d0226084c06283c3009e014c004841f034626240f981fe801300b420f85b7088e00b40898f97015206f40048053009e057c8bc404d805a107c2db8447005a01340d1841f259e10e42e8925b02260834179820b04be1d447fa92090282372a026c02d0346107c96785d10226082c0268a951fea372a0f9cff5259d06f6016841f04be16dc21c81bd0ea24822089c02d03ee3e5c054841f04ba09cc13c82f3177e01040238112818b03140f94113805a3e5c054804b03ee0f0c016804b1f2e2624054841f0346409c2e892cf0226232c38d81fe84f300b420f8f9704be16dc0de8f8b1f4909ce01681f704ba3e5c05485b70b9e09bc012815f0ae2420472e426f805a107c7d3425d805a3e5c054841f0b6e47ec72d41f7805a07dc20f925a83ef07dc0168f970152107c4a6802d00963e5c05483cd086a16dc1bf837904de0974484426f805a107c2db81bd1f2e02a43e2425d8e361c8c2f440bf80da02fa11fc19720a507de68e806283d3187c18f41e58a6e45e201fc03f1091) (ReplayFast.packedGroup 6 0x30c04f40c781323aba03cc26f12e9002e005807900aa22c404e8099100209bc084801902d2097c0738175128d01e6005802902120064005809d013220046b4829b00f102b60b4807984ee251a005c00b015a01e404fc099013a0154458816b04de042404f80e702d102b604c8e948017002c04c8da9013a01342f98079013e00a423b409f81320154458826f021205ac04f808c80170064005810518d9002e02a81050015027e0b48d790159002e04c80c701aa39bc0ea86450bf2042404e8099003207dc243809f0a5e0b8c2cc84b9001603442fc85f303de369206ac019059e027402685f300f22604084809901ca11cc4eb8211167233346678c5719a22c0c6418275119d031e03c864b00320b3c04e804d1302042404c80e5018e276410c8ce501b6339c59e8ce918b2321440081fd119d031e2fc85f323d901e604e8079009a18f4137810901320064082805511620b3c1108e8918da0a6c4ea89c707560352056c09d0166097c0b44079813202ea033c0f3109100fe0fc807900ce0fc407c80c7007e4b540888f4b01590446063852080cf03e4063852100cd03e606392d50a420c4a063c0c7060d03d674a831281df436c18582c6806b00d465240c780f24b540268e9500aa22c412f80c681cf097c16e40d797062e041338b88818f05a40b540c199e6321c59f8a1d18b502b60378cfb0de633ca03cc04d017501de0fb81d51d35019e10f8e6e808f008c23e81f704720b6c017852f1b5646ec02382ae809f07dc02780df006307dc16d828100d2013c181813d01fa012c2c48b6b07d2104c08d402f806207e401740359962099c650403183ee013c03b81d2805f076401181f7009e00bc8e781cf0566197c0b881c500ce148432f8255017618dc0e78043006a00c464984fb166500d605d812d01bd00be0fb804f027200bc011847d007605aa018d2af059e436a017c1d9004611f40fb804f0052475c7dc8239052e06f401784cf1e6200d403c91b10532066c099824504a600c48bb805b0e3608f404f801501261c7c0e48fcd0113022486d8849007645ec58d4079806a07dc0148d2d02e6013c1978660808f07dc5b5856b05ad00d68eb82390605008e0fb8023047206f40fc8046804700d4011807300ce11dc23a828b0619011e0fb804f0046019c02d803500e641fc0238479027217cc74a803b17c1011e10f82030a5e148426782ea806b00d401180ad008e030403982531e963a5406b80932055011e023802300e607dc027852104720c0c03c40b7809604e2056c035008e008c03980b71e9607dc02780ad018e03040398e95027200ec1568887053240f2063c07300ce07dc02783c1033e2dac2b482d70a4102b6060807303ee067406382e90159031e03381f7018e164c0608587009e04e410b8567033a01cc6d482df04b1031e0cb807303ee32f2060c07303ee14bc1828197070102de01a802300e60b1c14e8078814b07e403f4079806a008c039816b03ee013c1974035804600d403986570c7633040118073006a195c31d81b50c6e073c0cb824704ae094412a8223190a31646528c2b16ce33a4676879f1a5618ba03bc2f104721482023c023008e07dc03981d100ee0c04027803f1989011e011807303ee044c03b821f05fa013c1768047038a0aca023c1d1060206e4177812e804707dc0278075063e011c01182fd00ee074418080a50c9a02dc060831900f209ac8059071004e0c4c653819f16d230b42b683288183031c32684af0c0e07dc089808f0b1601dc0e9823f00ea36f457b856d0da21e4c0cf8323027618941958c2d0136008479e81dd0ee21ecc13e8b09010a1c7c06040c783a201dc18081f7009e02fe4248507130102de0238023063e2f4c66281f7009e079407780f51606389459c40a5863e029405b8ccc813701d40cf809b03ea384205bc047004607140fb80b70aba05442b740b78aba07dc02380230226023c0e2831f047e01d42b78571193a30a41bb91f7032e31546618353044e031a052c1f7008e008c089808f063e071411f8075016e0294253856f0ae247dc0cb815106a602d467540a5814a12bc03481f70226023c2c5823f00ea013c05f819f16d615b407380d70c4a3bec19d8fb31e49039e0e880df01f2039c42440f986120a3471440e7a2f62c945a080f9166902fe0fb804f017e0bbc12488490576323a05fc0a51e32074403b830105fa01d40fb804f01ce3b8c6b2884919e602fc33040e783ee044c2c5813b068e0ce41328e78814b039c0bb86ed0149039e03b84af03a20c040e280750436039c2b6811119523cf462e83d7170d04460888225197104460888225182504464c084c1171a24a41ad8c7081cf071410d807700ea33cc6588c2f18d23434684822706ba26ca05bc0470046074418f8077060207140fb82fd00ea013c0ec831900f2402c10d9071004e067c073856d0aba00fc6168ca918ba0b54196404780ea010c023805d008a076405b80e78cbe339205bcca518b20c841178928804701d40fb804f026e01a40118027004a07640888b63184609740d88ca51b1e19345e48aff016e06ac41480e71aa62cda088c075026e00940cf802304ba01a40ec802704fe363c2b6855d063a0c9c194811118de0cb611388f906ba3432088c11117ed0ca619482ad03561bdc5884329846a23fa193c327046a))) (q (q (ReplayFast.packedGroup 6 0x11c111824b0046002c746804502f6000c01a8005001e001c103814704ce3162007cb8304ce2e02003c7770ed6002c001803502f600140118e8d001e009400382b5024e023410c86030046002c746802519822ad4615802110e218440ee8cef04da078c19190251b9a4aa42a582ea800f1dec0118e8d00820af401b80810432330400d873f02ce22c2002c0231d1a010415e8045006e30bc6728ccd171231a430980210fce1ddc3bd87af0ed621c40ee826d06464aa429e8465097622c48128167056e020439f4003801a25ca000c98901fe01f403c82c70626002c04280891982009c615801d064a08d43b4876d0ede03843a4874f000e2e0c021808b18b218b40b58001056a472c01e803a8003007c00581ab000204c41088003000a081405182a31b75022e16382411e9d001e0708cc1003e081c62c863904820adc12482b9057a02040034027870a0b1c189800b0496009c1f08046811308644c4407d86260b1c0c3897300fa00d2042cb6504ce2d9a03cc2c7062600bc4588973006a01e403ec16b031e0c4203cc2c7062600bc4b98035116205ec0b5818d1712043403c407b8d46084a03ac0ed109101ce0ed90c680d308ac4fc405d881e27fa02dc00b052601f2023c03f00f900c608b88b080530c6c250802900aa01ea016c257079900360cd800c8047065c006c00d020a00c402a802f02720034039804700b6022401189230129008e0118031001a011c02d82810cc20ab40458103005a4394544806d1c9900b6045800d00e60a04018802f008e016c330819f051e0ab427380890046076c35180e90dd601d405e81d7179248bc493839f1371008e018802f00aa00340398069008e016c140819f0cc2139c0448f19055a04e4147805d0116008c11f847d065600b48f28161067a026c0424095805e032c18780db15b10216017813902061c7c1fc8da71c46021449180c0811300341408073033e198478c8bc917ee08d45cb407594fa003202dc4ad17d5011e02a80be80630154017832e801b003423e80231cdd00360458055005e00c405480bd0a42011c4c4803d0132046c356816b0e3600a424884dd099e299c04a8599033e1aa414c8075049a09140dd805b04a62a2408f829b001a040c38f8f9f03923f340448014813301540188521008e00f40178989036a00ec3564095899e16641648ff6806301541428095005e03640da803b0061025602a828513120b84161408b805e01540d6803b180101fe11c812e809f076c062402f805e0bba018ce6f013100be0278031005e015401e807f03f207fc1078303052a03f474b80f10472104c290805501961a440398ee30166304c04a8b12809f0154424403180fe0292017c2f7006201fc01780a48063008c23e81f703aa01b42978eb72376065c225402f805e07fc01882bf009d01fe1e0807480db0a540ea806f00fe01b4045803a8183036c141407f829e01fc08481d503ee0bc416282970a5e07c4778848525621b2c236849f002a46e40d380c901f501b6424807f00e6030421b8315051e01b45dc90d31a76248a060c1d503b6044c03f8073029e0a640cf805d1dd20304367407f80fe0444096847108de00fc0a781d50532067c073804320fe064405484cf09ba16642a685310a6635ec48b80150496386c155815301bd01fe045807f077a04ca03fc12d029e022c0738133200e01fc1f6824b019904ce08d8c00825f076c0de412d829e0c142ac80c103e216343658299033e010c09680c30cae17e40f78184825b053c0f88e6f011605ac14a811b807e00ea088c03f0a420642084c293049d04160ed82da81f30fbc1da405780ae46e207ac3ab053d005e56d8bcb178e005c5e140e7807e00a41f0409981322f8206dc0951099036617e803c81ab033c12380dd059d03460928988819f006412a807c818307540a18b268177076c11440ad898a260204ec975035e262201fc03f0242002c0c891d680f3063c0c6807881332fdc1348bea80f32d9c5128b8280df002c0df40578a5e441a01fc00b03a6015c080803e80af002c03780570aba0272037c00b00ae01bc03c8b3e80df002c02b806f00f304040e9803f839600fa037cb4704d62ce201fc03f0181015e05d800b06260344737805703f6033c00c800b01760c4c32082cf015a02641528079043e023c815806f13ae1adc4ed40d1801602ec07a40c78016074a060cb09130102ee05d80ad019e18ec31b8b4a815b002c05680c10c7618dc66b84fb19ed030605d80ad80ae002c66283131d2a002c0fd80cf003203043bb876b190e33cc11682a50c82191416789a51b7a0934616917300f233d411c804c813f063c5f540578016015c40e8057013e09ac0568da918d102b62ae8056813f015c6d48c5680af002c189809f00ae315a04fc09f00160c4c5ee805718b1027e005831300ae316a04ecb39167a2f7459f40998032323c1358c8280f3002c08981f71cdd015e31e80ba8067023c0b1400b818e01e4084809d0132039402a88b10052475c23b862303b6002c0d481a304ba015c2a480331311002e04c80c7013a0154458801900160424400829b04de02b2005c00b013a026400c803f009a39d421c80d901a23a4434884db011e376c1f4809f1e3644ea068c099013a002c0268e750872006404980eb1d56187c04f8da90331031e00580c70132) (ReplayFast.packedGroup 6 0xbec3ca87590e8626240b6846b03c224d2003c003000223bc5388155131e011c0318947083e16ac0d183ab062a028404c83cf0f4620146c186b106aa3eec21b8286800700040038985000600b44ba804711de263c4c0802f0346106c9268097062a16049678946805b2614003802c8007001c0018985005b00b44ba898f1a6a257a001c00111de106c55f8239030e09e408281bf09ba0254001402f931e25d411d896a805b061c02e4007805a001c20e82e512ea0214017402d800223ba003c00111de00c40d1808f030e35e480d802d214201dc08c92c10972001a018c103000201644774027849601ba000c001007600c41d58027007228044e785af00fd00e61d585a91db61d9c407882b00fe274a018c03b000201340f589f8804f00ec00081a9030e009c368815d016a00c45b84027807e00ec0008027130a013476d81290ece3c7c407882b1389009e1d5803b000201340138edb0ece203c6a64027804e28042d781e713e610a401c905e807f00ec0138001009a1d5c3af8ed3130900ee4ba8001009a0eac01f895f0076261201fc001130a4a342138260807735fc946400b80aa2c4a000c00112ea0eac0268037130201f403c84290ebe1e8c1e78091010a026401f896a800301340c3800b0076000421b843901a2060400b8083162d002e4ba818708ba00ec00583ab009a262410c827b0f721d6c0c98125086e01845f04001813601840004029805222c202cc0532032013a01ec1b700b20b04219841320b60bd40a0808b0292020404392cf06ce00f2033c1e10199015e25b8006803716b402b81a10dfe019c3ae87630ece160c3de880f0a52132c697845d0d62008200ac01b002900660ed80188017002c170409f801602fa04ec1db20a5026e0ed81b281330aec00a4097815e005204ac00b2101024605c8014811b08cc00a408b86620052044c00b1dfd021e0059078810b4b1400a4083a2f60052015c00b005502060058ddc80ff1a5c00a407d8966005203cd103002901de005910c80eb002c87440718016415a037c00b216501a6005907080cf399c00a4065949a0052031c7f500290176722801480b738dc00a405983b6374a02bc0970029015600580ca809b070400a4047839a0052020c1c7002900f635591a6805f0054211843b005e0b2c08182e505ce0eac01e403f84e6018a01ec00b1fae35e480d90a7243e320201dc00b00ed00e652b89ef223a1e8c358867301221d7c8b38a46806f076c0c140358206052a016c02d213d008e0118200805f00bc131402d801605340d64029801602da010c1d50aa5007e2088c60803b002c82b817e803709c406987448033002c0ea852f05a5005e00580de802b002c424401180d6017c00a400b818e07e402a88b10016014c037400b82d2004400580c703b607e410680208023007c01f800b038a074c038801703f2004200bc615094e39fc8dc4011807e01c4014801f05220134442800b043e07a40fb82f300aa00640728981126a37fc2f7810f003a006c0088069046e14fc22c80168053007c005803f052e023c1488f370d22015445881f705e6087c10e802900e207a401a866701d6188401c802d01ed00d601f801f005201c4148804d00b2002c14b808f0d22019407181791bea234a014c00b007e0a5c0478291003e1a4410e80551162074c00c8ef90e3600d472b80710052420c1e54035807e002c10f801f052e023c148869100aa07dc179803902b9007e005801f17d500a608e8ea91df1007e01f801f00e201640148bf900160744180822517a5007e00f84f717c1007e591800b020200fc0388037007600f45eb84a1003e00d402084f518121314574404197ca131456f4035803e00d400581d3038a201c020822d03b607e438d820d237205ba020cad7098a2eb201ec10100160b644c0403b80160b645728bed015a300a01bc00b02020b6401f84ab016100d600c8bb8805b0064095811d1bfd007e005802d170a002c01a801f17d60634653402d803e00d40058037005a329a01bc115007e019402c80550016396c72081f705e61bb402b402d8016027c5b4401f803e00fc005802d00e2031c0ef84af006a00dc02a81f9079a0f2c18a8073086e002c0ed82f303da041c09085f30c3e189c5528c2d02d2002c00c8717028a2fba00fc00b005a3aa40638019190e33cc62d822d03f2002c01f805900e2007c5f5402d843a00fc02a8059005a04fc01a816900162faa01bc03f034e069460f403580aa22c200fc055003e0f32013c40100b9008602a809c803f04fc476401d801600645db8bb509862b6200dcbed17aa130c572400f807e01fc053400d805e22c2003c1db0b3100160fb82fe8007000c01f80868007012c01f80530272076c08982b11a3a016c00180011d36001438d91b90aea14dc02191cb04b50016025803f1a3a014c0ed81130272016c00180ef0872000406e816b212200144b980351c8a0852002c05310fa0b441f48134800700fc06e8243036a030c06780d500e6436c63d8b33042a03d4144400182d6000c45880010626001c07680f3000a0af404182b6800f00040068035087a0c4c005802f107d001600580ed1a4e0af2001c00300020c4c00581870622062406b80431c7e019c15b400380020c4c00580231d1a010415e807502d5000618982c71312000c01a80010046)) (q (ReplayFast.packedGroup 5 0x263c003800500822604004807913121d7c84787a30d01002604f89810962173400d4007820a08e40978003000e00140498041131e00244af8d6720da02640488429006a25aa004c0050126263c00384390136010403689850d6e08ec5fb806512d63d3c0f38946800f005c02080831645001600088b080070034000c001030e001c00482a70016003c0088003002a004c00282b1041200ac0194015800600440078007001601ac0c38ad102ba057c029809d052d004e0fc80008007003c4c280010012000a008c00f130a001c005805f00d6413c0008009054e26240258011002602d400a8b59009a238c63e88f0802b0004004800b000e017c035904f0022004c025800f022d004e208801f0776245c1f681f901750046000800b0096003c003805f0012061c008815d0046104418b834f03f210cc01384528023003c0058001030e0eec025815c801f0a84000400b80020024003818700e2002c00c801d001e0044012804b02b10046003800b0012303c0c8400f8022003c8c2804500e900460ea81f90582013c10984a90d520082007cc0f05dd002e0008009130a002c001c2a9054e000a005c18700e2003c00040098002061c00a800900e20064005800f804a012c0ad400b830e005400380090032003c00082a900621e4c11885f503f210cc0ff80050092022401e802c801300240038015001e1a8c00081870062002c365802f0022004c0a1831700a201a403380338d2200b2008c52f03aa017c035904f002200cc02b85fe8067120c377817d237500be0aa82a8801700c400080090776005400780070f2608c431281f9000a0ac474e808d001500260008015001e00240ea852f000e061c00c806b005e0c140fc8007030e0be41588e550139005600082a1002900c61078000805f12a472581f3009d00b604680b3161d0056000800f00f610bc0048411002a46141d781f903fe3a5c22940158002003c004841100f610bc351818702fe062c0218373144a0dbc00981a502ae4374559802703e603e2004d03d0011003e160800080131b44786841703e600ca003c00103f2003a001c18711de016c55d898e800325d4049800111de000c50f80071302263c00088ef0756011c001895f0d7200240488947079e02ac3d187a512d620143ac8df90cee19d401b81931f320b340b286d91e9a3d3c0e182e3002a26244aa86db0ac601cc105877d0d36122462c40098d720eac0238a950012048c042810b0329001e4c7800111de0eac02380630b56251c003895f00121ae404285811f6d001e00088ef131e011c0318947083e16ac1d5800302aa001c4b5842914ae366435887a10f4a) (ReplayFast.packedGroup 0 0xc4ba8001005223bc0498007131e00144c28f5d101a1d9403c8980800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26043 : (runProg 6 (evenMask 217) (s26043,get4 s26043 0) p26043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h44 h56 h60 h64 h68 h79 h80 h103 h108 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4237 u15 15) u56 56) u79 79) u120 120)
  have u81 := (R (R (R (R Z4238 u15 15) u56 56) u79 79) u120 120)
  have u33 := (R (R (R (R Z4239 u15 15) u56 56) u79 79) u120 120)
  have u97 := (R (R (R (R Z4240 u15 15) u56 56) u79 79) u120 120)
  have u39 := (R (R (R (R (R Z5288 u15 15) u56 56) u79 79) u103 103) u120 120)
  have good : Claims4 f s26043 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,(R (R Z5848 u56 56) u120 120),Z954,Z954⟩,⟨(R u29 Z1503 29),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2522⟩,⟨⟨(R u1 Z195 1),(R (R Z4872 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1121,Z6402,Z1121,Z1121⟩,⟨(R Z1789 u33 33),(R Z7642 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2769⟩,⟨⟨(R u68 Z380 68),Z5086,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1239,Z6987,Z1239,Z1239⟩,⟨Z2030,Z7809,Z2030,Z2030⟩,Z3158⟩,⟨⟨(R Z561 u79 79),(R (R (R (R Z5281 u15 15) u56 56) u79 79) u120 120),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1411,(R (R Z7355 u44 44) u108 108),Z1411,Z1411⟩,(R u45 Z2303 45),Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4744,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u81 81),(R Z6110 u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1535 93),(R Z7511 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2555 113)⟩,⟨⟨Z270,(R (R Z4923 u15 15) u79 79),Z270,Z270⟩,⟨Z1147,Z6502,Z1147,Z1147⟩,⟨(R u68 Z1848 68),(R (R Z7690 u44 44) u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u49 Z2895 49)⟩,⟨⟨Z455,(R (R Z5188 u56 56) u120 120),Z455,Z455⟩,⟨(R Z1304 u81 81),(R Z7074 u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R (R Z2079 u103 103) u120 120),(R u127 Z3245 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5331,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1427,(R Z7411 u80 80),Z1427,Z1427⟩,(R u45 Z2332 45),Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4774 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1021 68),Z6202,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1628 u64 64),(R (R Z7571 u44 44) u108 108),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2613 113)⟩,⟨⟨Z292,(R (R Z4962 u56 56) u120 120),Z292,Z292⟩,⟨Z1186,(R (R Z6630 u44 44) u108 108),Z1186,Z1186⟩,⟨Z1936,(R (R Z7734 u44 44) u108 108),Z1936,Z1936⟩,Z2979⟩,⟨⟨Z492,(R (R Z5215 u15 15) u79 79),Z492,Z492⟩,⟨Z1347,Z7146,Z1347,Z1347⟩,(R Z2157 u44 44),Z3328⟩,⟨⟨Z788,Z5401,Z788,Z788⟩,⟨Z1456,(R (R Z7433 u64 64) u80 80),Z1456,Z1456⟩,(R u109 Z2364 109),Z3680⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4816,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u93 Z1076 93),(R Z6310 u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1735 u33 33),Z7608,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z5058 u15 15) u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1207,(R Z6938 u80 80),Z1207,Z1207⟩,⟨Z1966,Z7774,Z1966,Z1966⟩,(R u60 Z3009 60)⟩,⟨⟨Z510,(R (R Z5245 u15 15) u79 79),Z510,Z510⟩,⟨Z1382,Z7232,Z1382,Z1382⟩,Z2204,Z3454⟩,⟨⟨Z920,(R (R Z5604 u56 56) u120 120),Z920,Z920⟩,⟨(R u29 Z1477 29),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2469,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z962 u17 17),(R Z6042 u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1507 29),(R Z7479 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z4899 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z6418,Z1128,Z1128⟩,⟨(R (R Z1812 u97 97) u103 103),Z7663,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2779⟩,⟨⟨(R u68 Z392 68),Z5117,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1250 u120 120),(R (R Z7009 u44 44) u108 108),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u39 Z2035 39),(R (R Z7818 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z3182 u64 64)⟩,⟨⟨Z566,(R (R (R (R Z5299 u15 15) u56 56) u79 79) u120 120),Z566,Z566⟩,⟨Z1415,(R (R Z7377 u44 44) u108 108),Z1415,Z1415⟩,(R u109 Z2315 109),Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4752,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z993,Z6126,Z993,Z993⟩,⟨(R u29 Z1554 29),Z7522,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2574⟩,⟨⟨Z277,(R (R Z4928 u15 15) u79 79),Z277,Z277⟩,⟨Z1158,Z6534,Z1158,Z1158⟩,⟨(R u68 Z1857 68),Z7706,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u113 Z2933 113)⟩,⟨⟨Z472,(R (R Z5196 u15 15) u79 79),Z472,Z472⟩,⟨Z1327,(R (R Z7081 u64 64) u80 80),Z1327,Z1327⟩,Z2083,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z671,Z5340,Z671,Z671⟩,⟨(R u60 Z1431 60),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2336 45),Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4780 u15 15) u56 56) u79 79) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z6238,Z1026,Z1026⟩,⟨(R Z1632 u64 64),(R Z7577 u64 64),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u113 Z2617 113)⟩,⟨⟨Z296,Z4981,Z296,Z296⟩,⟨Z1193,(R Z6670 u64 64),Z1193,Z1193⟩,⟨Z1945,Z7745,Z1945,Z1945⟩,Z2991⟩,⟨⟨Z498,(R (R Z5220 u15 15) u79 79),Z498,Z498⟩,⟨Z1352,(R (R Z7153 u44 44) u108 108),Z1352,Z1352⟩,Z2171,Z3375⟩,⟨⟨Z792,(R (R Z5439 u56 56) u120 120),Z792,Z792⟩,⟨(R Z1463 u124 124),(R (R (R Z7437 u44 44) u80 80) u108 108),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u45 Z2383 45),Z3710⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4822 u56 56) u120 120),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u93 Z1088 93),(R Z6326 u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1750,(R (R Z7612 u44 44) u108 108),Z1750,Z1750⟩,(R u113 Z2713 113)⟩,⟨⟨Z356,(R (R Z5064 u15 15) u79 79),Z356,Z356⟩,⟨Z1215,(R Z6942 u80 80),Z1215,Z1215⟩,⟨Z1971,(R (R Z7778 u44 44) u108 108),Z1971,Z1971⟩,(R u127 Z3042 127)⟩,⟨⟨Z522,(R (R Z5252 u15 15) u79 79),Z522,Z522⟩,⟨Z1393,(R (R Z7265 u44 44) u108 108),Z1393,Z1393⟩,Z2230,Z3488⟩,⟨⟨Z924,(R (R Z5621 u56 56) u120 120),Z924,Z924⟩,⟨(R u93 Z1486 93),(R (R Z7460 u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2484 u80 80) u108 108),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z6058,Z971,Z971⟩,⟨(R u93 Z1527 93),Z7495,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2531 49)⟩,⟨⟨Z247,Z4907,Z247,Z247⟩,⟨Z1137,Z6450,Z1137,Z1137⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7668 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u1 Z408 1),Z5141,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R (R Z7020 u44 44) u108 108),Z1254,Z1254⟩,⟨Z2043,(R (R Z7825 u44 44) u108 108),Z2043,Z2043⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z588 u44 44),Z5313,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1419,(R Z7399 u80 80),Z1419,Z1419⟩,(R u109 Z2321 109),Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,(R (R Z6142 u44 44) u108 108),Z1000,Z1000⟩,⟨(R u93 Z1581 93),(R (R Z7547 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2588 49)⟩,⟨⟨Z284,(R (R (R (R Z4933 u15 15) u56 56) u79 79) u120 120),Z284,Z284⟩,⟨Z1170,Z6554,Z1170,Z1170⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7712 u44 44) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2946⟩,⟨⟨Z480,(R (R Z5201 u15 15) u79 79),Z480,Z480⟩,⟨Z1331,Z7110,Z1331,Z1331⟩,(R u109 Z2115 109),(R u127 Z3294 127)⟩,⟨⟨Z695,Z5352,Z695,Z695⟩,⟨Z1441,(R (R Z7422 u64 64) u80 80),Z1441,Z1441⟩,(R u109 Z2356 109),Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4790,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u68 Z1031 68),Z6258,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1653 u80 80),Z7583,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u60 Z2648 60)⟩,⟨⟨(R u39 Z304 39),(R (R Z5008 u56 56) u120 120),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1198,Z6893,Z1198,Z1198⟩,⟨Z1953,(R (R Z7750 u44 44) u108 108),Z1953,Z1953⟩,(R Z2995 u124 124)⟩,⟨⟨Z502,(R (R Z5228 u15 15) u79 79),Z502,Z502⟩,⟨Z1356,(R Z7191 u80 80),Z1356,Z1356⟩,Z2182,Z3420⟩,⟨⟨Z796,(R (R Z5495 u56 56) u120 120),Z796,Z796⟩,⟨(R u29 Z1469 29),(R Z7445 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3735⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4836,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1107,Z6354,Z1107,Z1107⟩,⟨Z1756,Z7618,Z1756,Z1756⟩,(R Z2731 u125 125)⟩,⟨⟨Z363,(R (R Z5071 u15 15) u79 79),Z363,Z363⟩,⟨(R Z1227 u56 56),(R (R Z6952 u44 44) u108 108),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1975,(R Z7790 u64 64),Z1975,Z1975⟩,(R Z3049 u124 124)⟩,⟨⟨Z542,(R (R Z5261 u15 15) u79 79),Z542,Z542⟩,⟨Z1401,(R (R Z7275 u44 44) u108 108),Z1401,Z1401⟩,(R Z2237 u108 108),Z3495⟩,⟨⟨(R Z930 u81 81),(R (R Z5659 u56 56) u120 120),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1491 93),(R Z7464 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u81 81),(R (R Z6074 u44 44) u108 108),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1531 93),Z7501,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2551 113)⟩,⟨⟨Z263,(R (R Z4917 u56 56) u120 120),Z263,Z263⟩,⟨Z1143,Z6470,Z1143,Z1143⟩,⟨Z1824,(R Z7677 u64 64),Z1824,Z1824⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5153 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R Z7069 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2067,(R Z3209 u125 125)⟩,⟨⟨Z594,Z5320,Z594,Z594⟩,⟨(R u60 Z1423 60),(R Z7405 u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R u109 Z2328 109) u125 125),Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4770 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1013 u4 4),Z6182,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7556 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2603 113)⟩,⟨⟨Z288,Z4941,Z288,Z288⟩,⟨Z1180,Z6586,Z1180,Z1180⟩,⟨(R (R Z1920 u97 97) u103 103),Z7718,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u60 Z2959 60)⟩,⟨⟨Z486,(R (R Z5208 u15 15) u79 79),Z486,Z486⟩,⟨Z1341,(R (R Z7130 u44 44) u108 108),Z1341,Z1341⟩,(R u109 Z2128 109),Z3317⟩,⟨⟨(R Z719 u80 80),(R (R Z5369 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1447,(R (R (R Z7427 u44 44) u80 80) u108 108),Z1447,Z1447⟩,(R u109 Z2360 109),Z3660⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4800,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1037,(R Z6294 u80 80),Z1037,Z1037⟩,⟨(R Z1657 u80 80),(R (R Z7598 u44 44) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z332,(R (R Z5038 u56 56) u120 120),Z332,Z332⟩,⟨Z1202,(R Z6934 u80 80),Z1202,Z1202⟩,⟨Z1960,Z7770,Z1960,Z1960⟩,Z2999⟩,⟨⟨Z506,(R (R Z5236 u15 15) u79 79),Z506,Z506⟩,⟨Z1360,(R Z7199 u80 80),Z1360,Z1360⟩,(R Z2186 u108 108),Z3434⟩,⟨⟨(R Z905 u17 17),(R (R Z5573 u56 56) u120 120),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1473 29),(R Z7449 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2458 u44 44) u64 64),Z3759⟩⟩,⟨⟨⟨(R u68 Z190 68),Z4854,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1116,(R (R Z6374 u44 44) u108 108),Z1116,Z1116⟩,⟨(R Z1762 u97 97),Z7635,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2754⟩,⟨⟨Z373,Z5076,Z373,Z373⟩,⟨Z1232,(R (R Z6975 u44 44) u108 108),Z1232,Z1232⟩,⟨(R u39 Z1987 39),(R (R Z7800 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u60 Z3067 60)⟩,⟨⟨Z554,(R (R Z5268 u15 15) u79 79),Z554,Z554⟩,⟨Z1407,(R (R (R Z7300 u44 44) u80 80) u108 108),Z1407,Z1407⟩,Z2241,Z3503⟩,⟨⟨(R Z934 u81 81),(R (R Z5734 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z7469 u44 44) u80 80) u108 108),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2511 113),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z958 u17 17),(R (R Z5858 u56 56) u120 120),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u29 Z1504 29),(R Z7474 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z4885 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,Z6406,Z1122,Z1122⟩,⟨Z1799,(R (R Z7645 u44 44) u108 108),Z1799,Z1799⟩,Z2770⟩,⟨⟨(R u68 Z385 68),Z5089,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1241,(R (R Z6994 u44 44) u108 108),Z1241,Z1241⟩,⟨(R u39 Z2031 39),(R Z7811 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z563 u79 79),(R (R Z5283 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1412,(R (R Z7363 u44 44) u108 108),Z1412,Z1412⟩,(R u45 Z2312 45),Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4747 u56 56) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z989,Z6114,Z989,Z989⟩,⟨(R u93 Z1536 93),(R (R Z7515 u44 44) u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2556 113)⟩,⟨⟨Z272,(R (R Z4924 u15 15) u79 79),Z272,Z272⟩,⟨Z1148,(R (R Z6506 u44 44) u108 108),Z1148,Z1148⟩,⟨Z1850,Z7697,Z1850,Z1850⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,(R (R Z5193 u15 15) u79 79),Z459,Z459⟩,⟨Z1307,(R (R (R Z7075 u44 44) u80 80) u108 108),Z1307,Z1307⟩,(R (R Z2080 u103 103) u120 120),(R u127 Z3254 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5333,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1428 60),(R Z7412 u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2333 45),Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4775 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1022,(R (R Z6206 u44 44) u108 108),Z1022,Z1022⟩,⟨(R Z1629 u64 64),Z7572,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2614 113)⟩,⟨⟨Z293,Z4967,Z293,Z293⟩,⟨Z1187,(R (R Z6633 u44 44) u108 108),Z1187,Z1187⟩,⟨Z1937,Z7738,Z1937,Z1937⟩,Z2982⟩,⟨⟨Z495,(R (R Z5216 u15 15) u79 79),Z495,Z495⟩,⟨Z1348,Z7148,Z1348,Z1348⟩,(R Z2159 u44 44),Z3333⟩,⟨⟨Z789,(R (R Z5404 u56 56) u120 120),Z789,Z789⟩,⟨Z1460,(R Z7434 u80 80),Z1460,Z1460⟩,(R u109 Z2365 109),Z3691⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4817,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u93 Z1077 93),(R Z6314 u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1736 u33 33),Z7609,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2681⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5060 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1209,(R (R (R Z6939 u44 44) u80 80) u108 108),Z1209,Z1209⟩,⟨Z1967,(R Z7775 u64 64),Z1967,Z1967⟩,(R Z3025 u63 63)⟩,⟨⟨Z511,(R (R Z5247 u15 15) u79 79),Z511,Z511⟩,⟨Z1383,(R (R Z7241 u44 44) u108 108),Z1383,Z1383⟩,Z2209,Z3455⟩,⟨⟨Z921,Z5606,Z921,Z921⟩,⟨(R u29 Z1483 29),(R Z7455 u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2475,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z6046,Z967,Z967⟩,⟨(R u29 Z1508 29),Z7489,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z233 65),(R (R Z4904 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,(R (R Z6422 u44 44) u108 108),Z1131,Z1131⟩,⟨(R (R Z1813 u97 97) u103 103),Z7664,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2780⟩,⟨⟨Z395,(R (R Z5123 u56 56) u120 120),Z395,Z395⟩,⟨(R Z1251 u120 120),Z7010,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z2037 39),(R (R Z7820 u44 44) u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3183⟩,⟨⟨Z568,(R (R Z5301 u15 15) u79 79),Z568,Z568⟩,⟨Z1416,(R (R (R Z7382 u44 44) u64 64) u108 108),Z1416,Z1416⟩,(R u109 Z2317 109),Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z994,Z6130,Z994,Z994⟩,⟨(R u29 Z1555 29),(R (R Z7532 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2576 49)⟩,⟨⟨Z281,(R (R Z4930 u15 15) u79 79),Z281,Z281⟩,⟨Z1161,Z6538,Z1161,Z1161⟩,⟨(R u68 Z1860 68),Z7707,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u113 Z2934 113)⟩,⟨⟨Z475,(R (R Z5197 u15 15) u79 79),Z475,Z475⟩,⟨Z1328,(R (R Z7088 u44 44) u108 108),Z1328,Z1328⟩,(R u45 Z2084 45),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z682,Z5341,Z682,Z682⟩,⟨(R u60 Z1432 60),(R Z7417 u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2337 45),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4782 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1027 68),Z6242,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1639,Z7580,Z1639,Z1639⟩,Z2626⟩,⟨⟨Z297,Z4991,Z297,Z297⟩,⟨Z1195,Z6677,Z1195,Z1195⟩,⟨Z1946,(R Z7747 u64 64),Z1946,Z1946⟩,Z2992⟩,⟨⟨Z499,(R (R Z5223 u15 15) u79 79),Z499,Z499⟩,⟨Z1353,(R (R Z7154 u44 44) u108 108),Z1353,Z1353⟩,Z2172,Z3397⟩,⟨⟨Z793,(R (R Z5460 u56 56) u120 120),Z793,Z793⟩,⟨(R Z1464 u124 124),(R Z7438 u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 (R u39 Z2384 39) 45),Z3715⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4824,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R Z1091 u81 81),(R Z6334 u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1751,(R (R Z7613 u44 44) u108 108),Z1751,Z1751⟩,(R u113 Z2714 113)⟩,⟨⟨Z357,(R (R Z5066 u15 15) u79 79),Z357,Z357⟩,⟨Z1218,(R (R Z6945 u64 64) u80 80),Z1218,Z1218⟩,⟨Z1972,(R (R Z7779 u44 44) u108 108),Z1972,Z1972⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z534 u15 15),(R (R (R (R Z5254 u15 15) u56 56) u79 79) u120 120),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1394,Z7266,Z1394,Z1394⟩,Z2231,Z3489⟩,⟨⟨Z926,Z5632,Z926,Z926⟩,⟨(R u93 Z1487 93),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2485 u80 80),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z6062,Z979,Z979⟩,⟨(R u93 Z1528 93),Z7496,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2532 49)⟩,⟨⟨Z255,Z4909,Z255,Z255⟩,⟨Z1139,Z6458,Z1139,Z1139⟩,⟨Z1818,(R (R Z7669 u44 44) u108 108),Z1818,Z1818⟩,(R Z2786 u120 120)⟩,⟨⟨(R u1 Z415 1),(R (R Z5144 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,(R (R Z7830 u44 44) u108 108),Z2045,Z2045⟩,(R Z3206 u125 125)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5316,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u60 Z1420 60),(R Z7400 u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2322 109),Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4764 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,Z6146,Z1002,Z1002⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7548 u44 44) u108 108),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2590 49)⟩,⟨⟨Z285,(R (R Z4935 u15 15) u79 79),Z285,Z285⟩,⟨Z1175,Z6570,Z1175,Z1175⟩,⟨(R u109 Z1905 109),(R (R Z7713 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2947 60)⟩,⟨⟨Z482,(R (R Z5202 u15 15) u79 79),Z482,Z482⟩,⟨Z1333,(R (R Z7111 u44 44) u108 108),Z1333,Z1333⟩,(R u109 Z2116 109),(R u127 Z3300 127)⟩,⟨⟨Z696,Z5354,Z696,Z696⟩,⟨Z1442,(R Z7423 u80 80),Z1442,Z1442⟩,(R u109 Z2357 109),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u68 Z1032 68),Z6270,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1654,Z7586,Z1654,Z1654⟩,(R Z2651 u56 56)⟩,⟨⟨(R u39 Z310 39),Z5014,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1199,(R Z6902 u80 80),Z1199,Z1199⟩,⟨Z1954,(R (R Z7751 u44 44) u108 108),Z1954,Z1954⟩,(R Z2996 u124 124)⟩,⟨⟨Z503,(R (R Z5229 u15 15) u79 79),Z503,Z503⟩,⟨Z1357,(R Z7194 u80 80),Z1357,Z1357⟩,(R Z2183 u108 108),Z3424⟩,⟨⟨Z797,(R (R Z5504 u56 56) u120 120),Z797,Z797⟩,⟨(R u29 Z1470 29),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3739⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4838,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1108,Z6358,Z1108,Z1108⟩,⟨(R Z1759 u97 97),Z7620,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2734⟩,⟨⟨Z367,Z5073,Z367,Z367⟩,⟨Z1228,Z6959,Z1228,Z1228⟩,⟨Z1976,(R (R Z7797 u44 44) u108 108),Z1976,Z1976⟩,(R u60 Z3054 60)⟩,⟨⟨Z546,(R (R Z5263 u15 15) u79 79),Z546,Z546⟩,⟨Z1402,(R (R Z7276 u44 44) u108 108),Z1402,Z1402⟩,(R Z2238 u108 108),Z3496⟩,⟨⟨(R Z931 u81 81),(R (R Z5689 u56 56) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1493 93),(R Z7465 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2506 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z984 u81 81),Z6078,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1532 93),(R (R Z7505 u44 44) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2552 113)⟩,⟨⟨Z265,Z4919,Z265,Z265⟩,⟨Z1144,Z6478,Z1144,Z1144⟩,⟨Z1830,(R Z7681 u64 64),Z1830,Z1830⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5174 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R Z7070 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2069,(R u127 Z3242 127)⟩,⟨⟨(R u68 Z599 68),(R (R Z5323 u56 56) u120 120),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1424,(R Z7406 u80 80),Z1424,Z1424⟩,Z2329,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4771 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1015 u4 4),Z6186,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1606,(R Z7560 u64 64),Z1606,Z1606⟩,(R u113 Z2604 113)⟩,⟨⟨Z289,Z4945,Z289,Z289⟩,⟨Z1181,(R (R Z6602 u44 44) u108 108),Z1181,Z1181⟩,⟨Z1924,(R Z7726 u64 64),Z1924,Z1924⟩,(R u60 Z2962 60)⟩,⟨⟨Z488,(R (R Z5210 u15 15) u79 79),Z488,Z488⟩,⟨Z1342,Z7137,Z1342,Z1342⟩,(R Z2133 u97 97),Z3319⟩,⟨⟨(R Z720 u80 80),(R (R Z5378 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1450,(R Z7428 u80 80),Z1450,Z1450⟩,(R u109 Z2361 109),Z3672⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4803,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u29 Z1044 29),(R Z6298 u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1658 u80 80),(R (R Z7605 u44 44) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2677 u120 120)⟩,⟨⟨(R Z347 u79 79),(R (R Z5043 u56 56) u120 120),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1203,(R Z6935 u80 80),Z1203,Z1203⟩,⟨Z1962,Z7771,Z1962,Z1962⟩,(R u60 Z3002 60)⟩,⟨⟨Z507,(R (R Z5238 u15 15) u79 79),Z507,Z507⟩,⟨Z1368,(R (R Z7208 u44 44) u108 108),Z1368,Z1368⟩,Z2187,Z3439⟩,⟨⟨(R Z906 u17 17),(R (R Z5582 u56 56) u120 120),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1474 29),(R Z7450 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2459 u64 64),Z3760⟩⟩,⟨⟨⟨(R u68 Z191 68),(R (R Z4855 u56 56) u120 120),(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1117,Z6378,Z1117,Z1117⟩,⟨(R Z1763 u97 97),(R (R Z7636 u44 44) u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2757 u56 56)⟩,⟨⟨Z377,Z5079,Z377,Z377⟩,⟨Z1233,Z6976,Z1233,Z1233⟩,⟨(R u39 Z1996 39),(R (R Z7801 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z558,(R (R (R (R Z5273 u15 15) u56 56) u79 79) u120 120),Z558,Z558⟩,⟨Z1408,(R (R Z7346 u44 44) u108 108),Z1408,Z1408⟩,(R u45 Z2297 45),Z3505⟩,⟨⟨Z936,Z5736,Z936,Z936⟩,⟨Z1500,(R (R (R Z7470 u44 44) u80 80) u108 108),Z1500,Z1500⟩,(R u113 Z2512 113),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z959 u17 17),Z6030,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1505 29),(R Z7475 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z226 65),Z4887,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1125,Z6410,Z1125,Z1125⟩,⟨Z1800,(R (R Z7653 u44 44) u108 108),Z1800,Z1800⟩,Z2777⟩,⟨⟨(R u68 Z386 68),Z5093,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1244,Z7001,Z1244,Z1244⟩,⟨(R u39 Z2032 39),(R Z7814 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z564 u79 79),(R (R (R (R Z5294 u15 15) u56 56) u79 79) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1413,(R (R Z7370 u44 44) u108 108),Z1413,Z1413⟩,(R u109 Z2313 109),Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4749,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z990,Z6118,Z990,Z990⟩,⟨Z1552,Z7516,Z1552,Z1552⟩,(R u113 Z2557 113)⟩,⟨⟨Z275,(R (R Z4925 u15 15) u79 79),Z275,Z275⟩,⟨Z1154,Z6510,Z1154,Z1154⟩,⟨(R u68 Z1851 68),(R (R Z7698 u44 44) u108 108),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u113 Z2927 113)⟩,⟨⟨Z460,(R (R Z5194 u15 15) u79 79),Z460,Z460⟩,⟨Z1321,(R Z7076 u80 80),Z1321,Z1321⟩,(R (R Z2081 u103 103) u120 120),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5336 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1429 60),(R Z7413 u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2334 45),Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4777 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1023 68),Z6210,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1630 u64 64),Z7573,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u113 Z2615 113)⟩,⟨⟨Z294,Z4979,Z294,Z294⟩,⟨Z1190,(R (R Z6634 u44 44) u108 108),Z1190,Z1190⟩,⟨Z1940,(R (R Z7741 u44 44) u108 108),Z1940,Z1940⟩,Z2989⟩,⟨⟨Z496,(R (R Z5217 u15 15) u79 79),Z496,Z496⟩,⟨Z1349,(R Z7151 u64 64),Z1349,Z1349⟩,(R Z2162 u44 44),Z3337⟩,⟨⟨Z790,(R (R Z5413 u56 56) u120 120),Z790,Z790⟩,⟨(R Z1461 u124 124),(R Z7435 u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,Z2381,Z3706⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4819,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u93 Z1082 93),(R Z6318 u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1737 u33 33),Z7610,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2682 49)⟩,⟨⟨Z353,(R (R Z5061 u15 15) u79 79),Z353,Z353⟩,⟨Z1212,(R Z6940 u80 80),Z1212,Z1212⟩,⟨Z1968,(R (R Z7776 u44 44) u108 108),Z1968,Z1968⟩,(R u127 Z3037 127)⟩,⟨⟨Z512,(R (R Z5249 u15 15) u79 79),Z512,Z512⟩,⟨Z1388,(R (R Z7250 u44 44) u108 108),Z1388,Z1388⟩,(R Z2212 u44 44),Z3456⟩,⟨⟨Z922,Z5610,Z922,Z922⟩,⟨(R u93 Z1484 93),(R Z7456 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2482 u108 108),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z968,Z6050,Z968,Z968⟩,⟨(R u29 Z1509 29),Z7490,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z239 65),Z4905,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1133,Z6426,Z1133,Z1133⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7666 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u68 Z398 68),Z5125,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R Z1252 u120 120),(R (R Z7016 u44 44) u108 108),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 Z2039 39),(R (R Z7821 u44 44) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3195⟩,⟨⟨Z571,(R (R (R (R Z5303 u15 15) u56 56) u79 79) u120 120),Z571,Z571⟩,⟨(R u60 Z1417 60),Z7383,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2318 109),Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,Z6134,Z996,Z996⟩,⟨(R u29 Z1564 29),(R (R Z7539 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2579 49)⟩,⟨⟨Z282,(R (R Z4931 u15 15) u79 79),Z282,Z282⟩,⟨Z1167,(R (R Z6542 u44 44) u108 108),Z1167,Z1167⟩,⟨(R u68 Z1863 68),Z7708,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u113 Z2939 113)⟩,⟨⟨Z476,(R (R Z5198 u15 15) u79 79),Z476,Z476⟩,⟨Z1329,Z7099,Z1329,Z1329⟩,(R Z2107 u33 33),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z693,Z5345,Z693,Z693⟩,⟨(R u60 Z1433 60),(R Z7418 u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 Z2338 45),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4784,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u68 Z1029 68),Z6246,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1643,(R (R Z7581 u44 44) u108 108),Z1643,Z1643⟩,Z2628⟩,⟨⟨Z299,Z4992,Z299,Z299⟩,⟨Z1196,(R Z6886 u80 80),Z1196,Z1196⟩,⟨Z1948,(R (R Z7748 u44 44) u108 108),Z1948,Z1948⟩,(R Z2993 u124 124)⟩,⟨⟨Z500,(R (R Z5224 u15 15) u79 79),Z500,Z500⟩,⟨Z1354,(R Z7188 u80 80),Z1354,Z1354⟩,Z2179,Z3399⟩,⟨⟨Z794,Z5464,Z794,Z794⟩,⟨(R Z1465 u124 124),(R (R Z7443 u64 64) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u45 (R u39 Z2393 39) 45),Z3716⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4831,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1095,(R (R Z6346 u64 64) u80 80),Z1095,Z1095⟩,⟨Z1753,(R (R Z7614 u44 44) u108 108),Z1753,Z1753⟩,(R u113 Z2719 113)⟩,⟨⟨Z361,(R (R Z5068 u15 15) u79 79),Z361,Z361⟩,⟨Z1222,Z6947,Z1222,Z1222⟩,⟨Z1973,(R (R Z7780 u44 44) u108 108),Z1973,Z1973⟩,(R u127 Z3044 127)⟩,⟨⟨Z536,(R (R Z5256 u15 15) u79 79),Z536,Z536⟩,⟨Z1395,(R (R Z7272 u44 44) u108 108),Z1395,Z1395⟩,Z2235,Z3491⟩,⟨⟨Z927,(R (R Z5648 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1489 93),(R Z7462 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2486 u80 80) u108 108),Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4734 u15 15) u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z980,Z6066,Z980,Z980⟩,⟨(R u93 Z1529 93),Z7498,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2549 113)⟩,⟨⟨Z261,Z4911,Z261,Z261⟩,⟨Z1140,Z6462,Z1140,Z1140⟩,⟨Z1819,(R (R Z7671 u44 44) u108 108),Z1819,Z1819⟩,Z2787⟩,⟨⟨(R u65 Z434 65),Z5148,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R Z7035 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,(R Z7845 u64 64),Z2048,Z2048⟩,(R Z3207 u125 125)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5317,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1421,(R Z7401 u80 80),Z1421,Z1421⟩,(R u109 Z2324 109),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4768 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,Z6154,Z1004,Z1004⟩,⟨(R u93 Z1590 93),(R (R Z7550 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2591 49)⟩,⟨⟨Z286,Z4939,Z286,Z286⟩,⟨Z1178,(R (R Z6574 u44 44) u108 108),Z1178,Z1178⟩,⟨(R u109 Z1906 109),(R (R Z7715 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2957 60)⟩,⟨⟨Z483,(R (R (R (R Z5204 u15 15) u56 56) u79 79) u120 120),Z483,Z483⟩,⟨Z1335,Z7112,Z1335,Z1335⟩,(R u109 Z2121 109),Z3306⟩,⟨⟨Z715,(R (R Z5359 u56 56) u120 120),Z715,Z715⟩,⟨Z1444,(R Z7424 u80 80),Z1444,Z1444⟩,(R u109 Z2358 109),Z3641⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4797,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1034 68),Z6278,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z1655 u80 80),Z7588,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2670⟩,⟨⟨(R u39 Z319 39),(R (R Z5017 u56 56) u120 120),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1200,(R Z6932 u80 80),Z1200,Z1200⟩,⟨Z1956,(R Z7762 u64 64),Z1956,Z1956⟩,Z2997⟩,⟨⟨Z504,(R (R (R (R Z5231 u15 15) u56 56) u79 79) u120 120),Z504,Z504⟩,⟨Z1358,(R (R (R Z7195 u44 44) u80 80) u108 108),Z1358,Z1358⟩,(R Z2184 u108 108),Z3427⟩,⟨⟨Z883,(R (R Z5538 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1471 29),(R Z7447 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2435,Z3756⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4849,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1111,Z6362,Z1111,Z1111⟩,⟨(R Z1760 u97 97),(R Z7622 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2743⟩,⟨⟨Z368,Z5074,Z368,Z368⟩,⟨Z1229,Z6971,Z1229,Z1229⟩,⟨(R u39 Z1983 39),(R (R Z7798 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u60 Z3056 60)⟩,⟨⟨Z547,(R (R (R (R Z5264 u15 15) u56 56) u79 79) u120 120),Z547,Z547⟩,⟨Z1404,Z7281,Z1404,Z1404⟩,(R Z2239 u108 108),Z3498⟩,⟨⟨(R Z932 u81 81),(R (R Z5703 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1494 93),(R (R Z7467 u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2507 113),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4740,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z985 u81 81),Z6086,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1533 93),Z7506,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2553 113)⟩,⟨⟨Z267,(R (R Z4921 u15 15) u79 79),Z267,Z267⟩,⟨Z1145,Z6494,Z1145,Z1145⟩,⟨(R (R Z1840 u4 4) u44 44),Z7688,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z447 65),Z5176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R Z7071 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2071,(R u127 Z3243 127)⟩,⟨⟨(R u68 Z605 68),Z5325,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1425,(R Z7408 u80 80),Z1425,Z1425⟩,(R u45 Z2330 45),Z3593⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4772 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1016,Z6194,Z1016,Z1016⟩,⟨Z1623,Z7567,Z1623,Z1623⟩,(R u113 Z2605 113)⟩,⟨⟨Z290,Z4950,Z290,Z290⟩,⟨Z1183,Z6606,Z1183,Z1183⟩,⟨Z1925,(R Z7731 u64 64),Z1925,Z1925⟩,Z2965⟩,⟨⟨Z489,(R (R Z5211 u15 15) u79 79),Z489,Z489⟩,⟨Z1343,(R (R Z7138 u44 44) u108 108),Z1343,Z1343⟩,Z2136,Z3320⟩,⟨⟨(R Z721 u80 80),Z5383,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1451,(R Z7429 u80 80),Z1451,Z1451⟩,(R u109 Z2362 109),Z3675⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4804,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u29 Z1057 29),(R Z6302 u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1712,Z7606,Z1712,Z1712⟩,(R Z2678 u124 124)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z5052 u56 56) u120 120),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1204,(R Z6936 u80 80),Z1204,Z1204⟩,⟨Z1963,Z7772,Z1963,Z1963⟩,(R u60 Z3003 60)⟩,⟨⟨Z508,(R (R Z5240 u15 15) u79 79),Z508,Z508⟩,⟨Z1369,(R (R Z7220 u44 44) u108 108),Z1369,Z1369⟩,(R Z2188 u108 108),Z3451⟩,⟨⟨(R Z907 u17 17),Z5587,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1475 29),(R (R Z7452 u64 64) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2460 u44 44) u64 64),Z3761⟩⟩,⟨⟨⟨(R u68 Z192 68),Z4859,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨Z1118,Z6386,Z1118,Z1118⟩,⟨Z1765,Z7637,Z1765,Z1765⟩,Z2759⟩,⟨⟨(R Z378 u4 4),Z5081,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1235,Z6977,Z1235,Z1235⟩,⟨(R u39 Z1998 39),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z559 u79 79),(R (R Z5278 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1409,Z7350,Z1409,Z1409⟩,(R u45 Z2301 45),Z3506⟩,⟨⟨Z941,(R (R Z5739 u56 56) u120 120),Z941,Z941⟩,⟨(R u29 Z1501 29),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2515 113),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3875,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z960 u17 17),Z6034,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1506 29),(R (R Z7478 u64 64) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4890 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z6414,Z1127,Z1127⟩,⟨Z1811,(R (R Z7660 u44 44) u108 108),Z1811,Z1811⟩,Z2778⟩,⟨⟨(R u68 Z391 68),(R (R Z5098 u56 56) u120 120),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R Z1249 u120 120),(R (R Z7002 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u39 Z2034 39),(R Z7816 u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R Z3181 u64 64)⟩,⟨⟨Z565,(R (R Z5296 u15 15) u79 79),Z565,Z565⟩,⟨Z1414,Z7371,Z1414,Z1414⟩,(R u109 Z2314 109),Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4751 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z991,Z6122,Z991,Z991⟩,⟨Z1553,Z7517,Z1553,Z1553⟩,(R u113 Z2558 113)⟩,⟨⟨Z276,(R (R Z4926 u15 15) u79 79),Z276,Z276⟩,⟨Z1155,Z6518,Z1155,Z1155⟩,⟨(R u68 Z1854 68),(R (R Z7705 u44 44) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u113 Z2928 113)⟩,⟨⟨Z471,(R (R Z5195 u15 15) u79 79),Z471,Z471⟩,⟨Z1322,(R Z7078 u80 80),Z1322,Z1322⟩,(R Z2082 u120 120),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5338,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1430,(R Z7415 u80 80),Z1430,Z1430⟩,(R u45 Z2335 45),Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4779 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1025 68),(R Z6230 u64 64),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1631 u64 64),Z7575,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u113 Z2616 113)⟩,⟨⟨Z295,Z4980,Z295,Z295⟩,⟨Z1192,Z6658,Z1192,Z1192⟩,⟨Z1943,Z7743,Z1943,Z1943⟩,Z2990⟩,⟨⟨Z497,(R (R (R (R Z5218 u15 15) u56 56) u79 79) u120 120),Z497,Z497⟩,⟨Z1350,(R (R Z7152 u44 44) u108 108),Z1350,Z1350⟩,Z2170,Z3339⟩,⟨⟨Z791,(R (R Z5427 u56 56) u120 120),Z791,Z791⟩,⟨(R Z1462 u124 124),(R Z7436 u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2382,Z3708⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4820,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u93 Z1083 93),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,(R Z7611 u64 64),Z1749,Z1749⟩,(R u113 Z2708 113)⟩,⟨⟨Z355,(R (R Z5062 u15 15) u79 79),Z355,Z355⟩,⟨Z1213,(R Z6941 u80 80),Z1213,Z1213⟩,⟨Z1969,(R (R Z7777 u44 44) u108 108),Z1969,Z1969⟩,(R u127 Z3038 127)⟩,⟨⟨Z516,(R (R Z5251 u15 15) u79 79),Z516,Z516⟩,⟨Z1390,(R (R Z7258 u44 44) u108 108),Z1390,Z1390⟩,Z2229,Z3458⟩,⟨⟨Z923,(R (R Z5613 u56 56) u120 120),Z923,Z923⟩,⟨(R u93 Z1485 93),(R Z7457 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2483 u80 80) u108 108),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z6054,Z969,Z969⟩,⟨(R u29 Z1510 29),(R (R Z7494 u44 44) u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2530 49)⟩,⟨⟨Z244,Z4906,Z244,Z244⟩,⟨Z1134,Z6434,Z1134,Z1134⟩,⟨(R Z1815 u97 97),(R (R Z7667 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z403 u80 80),(R (R Z5134 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1253 u120 120),(R (R Z7017 u44 44) u108 108),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2041,(R (R Z7824 u44 44) u108 108),Z2041,Z2041⟩,Z3197⟩,⟨⟨Z577,(R (R (R (R Z5308 u15 15) u56 56) u79 79) u120 120),Z577,Z577⟩,⟨Z1418,(R Z7398 u80 80),Z1418,Z1418⟩,(R u109 Z2319 109),Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,Z6138,Z998,Z998⟩,⟨(R u93 Z1580 93),(R (R Z7546 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2586 49)⟩,⟨⟨Z283,(R (R Z4932 u15 15) u79 79),Z283,Z283⟩,⟨Z1169,Z6546,Z1169,Z1169⟩,⟨(R Z1865 u108 108),(R Z7711 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2942 u125 125)⟩,⟨⟨Z478,(R (R Z5199 u15 15) u79 79),Z478,Z478⟩,⟨Z1330,(R (R Z7100 u44 44) u108 108),Z1330,Z1330⟩,(R u109 Z2110 109),(R u127 Z3293 127)⟩,⟨⟨Z694,Z5350,Z694,Z694⟩,⟨Z1440,(R Z7419 u80 80),Z1440,Z1440⟩,(R u45 Z2339 45),Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4785,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1030,Z6254,Z1030,Z1030⟩,⟨Z1650,Z7582,Z1650,Z1650⟩,(R u60 Z2636 60)⟩,⟨⟨Z300,Z5002,Z300,Z300⟩,⟨Z1197,Z6889,Z1197,Z1197⟩,⟨Z1951,(R (R Z7749 u44 44) u108 108),Z1951,Z1951⟩,(R Z2994 u124 124)⟩,⟨⟨Z501,(R (R Z5226 u15 15) u79 79),Z501,Z501⟩,⟨Z1355,(R Z7190 u80 80),Z1355,Z1355⟩,Z2180,Z3417⟩,⟨⟨Z795,(R (R Z5490 u56 56) u120 120),Z795,Z795⟩,⟨(R u29 Z1468 29),(R Z7444 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2409 109),Z3733⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z4834 u56 56) u120 120),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1102,Z6350,Z1102,Z1102⟩,⟨Z1755,(R (R Z7616 u44 44) u108 108),Z1755,Z1755⟩,(R u113 Z2720 113)⟩,⟨⟨Z362,(R (R (R (R Z5069 u15 15) u56 56) u79 79) u120 120),Z362,Z362⟩,⟨(R Z1224 u56 56),Z6948,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1974,(R (R (R Z7781 u44 44) u64 64) u108 108),Z1974,Z1974⟩,Z3045⟩,⟨⟨Z541,(R (R Z5259 u15 15) u79 79),Z541,Z541⟩,⟨Z1396,(R (R Z7273 u44 44) u108 108),Z1396,Z1396⟩,(R Z2236 u108 108),Z3493⟩,⟨⟨Z928,Z5653,Z928,Z928⟩,⟨(R u93 Z1490 93),(R Z7463 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2487 u80 80) u108 108),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4736,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z981,Z6070,Z981,Z981⟩,⟨(R u93 Z1530 93),(R Z7500 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2550 113)⟩,⟨⟨Z262,Z4912,Z262,Z262⟩,⟨Z1142,(R (R Z6466 u44 44) u108 108),Z1142,Z1142⟩,⟨Z1821,(R (R (R Z7672 u44 44) u64 64) u108 108),Z1821,Z1821⟩,(R u39 Z2806 39)⟩,⟨⟨(R u65 Z440 65),Z5150,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R Z7053 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u56 56),(R Z7847 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u68 Z593 68),Z5318,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u60 Z1422 60),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2326 109),Z3574⟩⟩,⟨⟨⟨Z88,(R (R Z4769 u15 15) u79 79),Z88,Z88⟩,⟨Z1007,Z6178,Z1007,Z1007⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7552,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2602 113)⟩,⟨⟨Z287,Z4940,Z287,Z287⟩,⟨Z1179,Z6578,Z1179,Z1179⟩,⟨(R u109 Z1917 109),(R (R Z7716 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z2958 60)⟩,⟨⟨Z485,(R (R Z5206 u15 15) u79 79),Z485,Z485⟩,⟨Z1337,(R (R Z7121 u44 44) u108 108),Z1337,Z1337⟩,(R u109 Z2122 109),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z718 u80 80),Z5364,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1445,(R Z7426 u80 80),Z1445,Z1445⟩,(R u109 Z2359 109),Z3644⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4799,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1035 68),(R Z6290 u64 64),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z1656 u80 80),(R (R Z7590 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z329,Z5022,Z329,Z329⟩,⟨Z1201,(R Z6933 u80 80),Z1201,Z1201⟩,⟨Z1957,(R (R Z7769 u44 44) u108 108),Z1957,Z1957⟩,(R Z2998 u124 124)⟩,⟨⟨Z505,(R (R Z5235 u15 15) u79 79),Z505,Z505⟩,⟨Z1359,(R Z7196 u80 80),Z1359,Z1359⟩,(R Z2185 u108 108),Z3433⟩,⟨⟨Z894,(R (R Z5568 u56 56) u120 120),Z894,Z894⟩,⟨(R u29 Z1472 29),(R Z7448 u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R Z2456 u44 44) u64 64),Z3758⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4850,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1114,Z6366,Z1114,Z1114⟩,⟨(R Z1761 u97 97),(R Z7626 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2752⟩,⟨⟨Z369,Z5075,Z369,Z369⟩,⟨Z1230,Z6974,Z1230,Z1230⟩,⟨(R u39 Z1984 39),(R (R Z7799 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u60 Z3061 60)⟩,⟨⟨Z548,(R (R Z5266 u15 15) u79 79),Z548,Z548⟩,⟨Z1406,(R Z7299 u80 80),Z1406,Z1406⟩,(R Z2240 u108 108),Z3500⟩,⟨⟨(R Z933 u81 81),(R (R Z5713 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1496 93),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2508 113),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4742,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u81 81),Z6106,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1534 93),Z7507,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2554 113)⟩,⟨⟨Z269,(R (R Z4922 u15 15) u79 79),Z269,Z269⟩,⟨Z1146,Z6498,Z1146,Z1146⟩,⟨Z1845,Z7689,Z1845,Z1845⟩,Z2893⟩,⟨⟨(R u65 Z452 65),(R (R Z5179 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),(R Z7072 u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2074,(R u127 Z3244 127)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5330,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u60 Z1426 60),(R (R Z7410 u64 64) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2331 45),Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4773 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u68 Z1018 68),Z6198,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1627,Z7570,Z1627,Z1627⟩,(R u113 Z2612 113)⟩,⟨⟨Z291,Z4954,Z291,Z291⟩,⟨Z1184,Z6614,Z1184,Z1184⟩,⟨Z1930,Z7733,Z1930,Z1930⟩,Z2978⟩,⟨⟨Z491,(R (R Z5213 u15 15) u79 79),Z491,Z491⟩,⟨Z1344,(R (R Z7145 u44 44) u108 108),Z1344,Z1344⟩,Z2156,Z3325⟩,⟨⟨Z722,(R (R Z5399 u56 56) u120 120),Z722,Z722⟩,⟨Z1453,(R Z7430 u80 80),Z1453,Z1453⟩,(R u109 Z2363 109),Z3677⟩⟩,⟨⟨⟨(R u68 Z177 68),(R (R Z4809 u56 56) u120 120),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u93 Z1070 93),(R Z6306 u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,Z7607,Z1723,Z1723⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5057 u15 15) u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1206,(R Z6937 u80 80),Z1206,Z1206⟩,⟨Z1965,Z7773,Z1965,Z1965⟩,(R u60 Z3008 60)⟩,⟨⟨Z509,(R (R (R (R Z5243 u15 15) u56 56) u79 79) u120 120),Z509,Z509⟩,⟨Z1380,Z7221,Z1380,Z1380⟩,Z2189,Z3452⟩,⟨⟨(R Z908 u17 17),Z5601,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1476 29),(R Z7453 u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R Z2461 u44 44) u64 64),Z3762⟩⟩,⟨⟨⟨(R u68 Z193 68),(R (R Z4864 u56 56) u120 120),(R u68 Z193 68),(R u68 Z193 68)⟩,⟨Z1119,(R Z6399 u64 64),Z1119,Z1119⟩,⟨(R u39 Z1770 39),Z7638,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2768⟩,⟨⟨(R Z379 u4 4),(R (R Z5084 u56 56) u120 120),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1238,(R (R Z6985 u44 44) u108 108),Z1238,Z1238⟩,⟨(R u39 Z2001 39),Z7808,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z560 u79 79),(R (R Z5279 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1410,Z7351,Z1410,Z1410⟩,(R u45 Z2302 45),Z3512⟩,⟨⟨Z953,(R (R Z5748 u56 56) u120 120),Z953,Z953⟩,⟨(R u29 Z1502 29),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26043 ok26043)
