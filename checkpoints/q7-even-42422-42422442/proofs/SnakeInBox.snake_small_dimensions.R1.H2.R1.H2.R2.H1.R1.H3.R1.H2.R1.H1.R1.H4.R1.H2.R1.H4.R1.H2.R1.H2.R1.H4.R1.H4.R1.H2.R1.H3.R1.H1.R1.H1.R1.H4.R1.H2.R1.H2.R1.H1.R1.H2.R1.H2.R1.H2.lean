import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s26208 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568939094044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 927843783054671900) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691405471) (lf 97867541135396) (lf 106115691405471) (lf 106115691405471)) (lf 139104127393965)) (node (node (lf 92919001325701) (lf 1008908582051905594) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350181) (lf 7084387486198430908456) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 765702100633337892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 14020088513050675216444)) (node (node (lf 79724190736521) (lf 6862999522521609830416) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619602099) (lf 7527136375461634375738) (lf 102816619602099) (lf 102816619602099)) (node (lf 581655) (lf 130854634897468) (lf 581655) (lf 581655)) (lf 3391797)) (node (node (lf 2080612379) (lf 8264952076524132401176) (lf 2080612379) (lf 2080612379)) (node (lf 106115288604825) (lf 6493992579054663139336) (lf 106115288604825) (lf 106115288604825)) (lf 1892547) (lf 3277173))) (node (node (node (lf 1089541) (lf 878294296917508126) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 8264898036627138740254) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 12349423658) (lf 565315) (lf 565315)) (lf 202317387923504)) (node (node (lf 13624270987) (lf 6198790635077291409424) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 8264952087519248678956) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 7010528451209908797478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2064576)) (node (node (lf 12013756563) (lf 7527136352371890192400) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299827) (lf 1004396184787566604) (lf 64325524299827) (lf 64325524299827)) (lf 680011) (lf 3506497)) (node (node (lf 10478164998020038557708) (lf 9298023787849274884120) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015911211163) (lf 114358605185036) (lf 105015911211163) (lf 105015911211163)) (lf 16443580645) (lf 3359103))) (node (node (node (lf 11074183301) (lf 927833893154439208) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 6863008537417445982238) (lf 101716705222793) (lf 101716705222793)) (node (lf 15369543813) (lf 11945869362) (lf 15369543813) (lf 15369543813)) (lf 16443662517)) (node (node (lf 918813498284261508) (lf 864770297587531792) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228210703) (lf 9298086849239174463532) (lf 4228210703) (lf 4228210703)) (node (lf 1712209) (lf 101166478753834) (lf 1712209) (lf 1712209)) (lf 3457297)) (node (node (lf 1677910035) (lf 1008889885857382424) (lf 1677910035) (lf 1677910035)) (node (lf 134702322458773) (lf 1004399484933111844) (lf 134702322458773) (lf 134702322458773)) (lf 1810525) (lf 3457359)) (node (node (lf 417827) (lf 774711497837576220) (lf 417827) (lf 417827)) (node (lf 33539064438813) (lf 101164465487884) (lf 33539064438813) (lf 33539064438813)) (lf 16577847527) (lf 878301992559493136))) (node (node (node (lf 7305658333200028598407) (lf 864790095440904244) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837764100167843978) (lf 6715389554328785485864) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 127556637982856) (lf 15838576700) (lf 127556637982856) (lf 127556637982856)) (lf 1024123)) (node (node (lf 113810124955787) (lf 6641584550441164013584) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288670225) (lf 8265060178308352278580) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573265) (lf 1071971072335282224) (lf 123709085573265) (lf 123709085573265)) (lf 3408159)) (node (node (lf 1261021641035644936) (lf 7600815246673852039192) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015642841255) (lf 104459175182396) (lf 105015642841255) (lf 105015642841255)) (lf 1843297) (lf 3162467)) (node (node (lf 99517413499013) (lf 1135001672419213340) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356211743) (lf 90169885884436) (lf 35738356211743) (lf 35738356211743)) (lf 15906726091) (lf 837753097467224088)))) (node (node (node (node (lf 1335429) (lf 98960543219740) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 927847081589604380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105565935550622) (lf 127554355527716) (lf 105565935550622) (lf 105565935550622)) (lf 1135037413930401964)) (node (node (lf 10268844169) (lf 918839888039215168) (lf 10268844169) (lf 10268844169)) (node (lf 59927477755949) (lf 9297996775047603634216) (lf 59927477755949) (lf 59927477755949)) (node (lf 130305886871749) (lf 8560081973902582349860) (lf 130305886871749) (lf 130305886871749)) (lf 16980599021)) (node (node (lf 114910844559503) (lf 8264952072126085890064) (lf 114910844559503) (lf 114910844559503)) (node (lf 133603213615283) (lf 9298167921729048674362) (lf 133603213615283) (lf 133603213615283)) (node (lf 1826967) (lf 130857722282044) (lf 1826967) (lf 1826967)) (lf 3506487)) (node (node (lf 10671579283) (lf 7527091320773662916632) (lf 10671579283) (lf 10671579283)) (node (lf 864792845495894168) (lf 9002758780282980319240) (lf 864792845495894168) (lf 864792845495894168)) (lf 1925283) (lf 3424633))) (node (node (node (lf 4630585349) (lf 878304192522305566) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222823) (lf 6862963501421172195358) (lf 101716705222823) (lf 101716705222823)) (node (lf 1630403) (lf 129753781469226) (lf 1630403) (lf 1630403)) (lf 16846332147)) (node (node (lf 15944059559947) (lf 6862873421732043227152) (lf 15944059559947) (lf 15944059559947)) (node (lf 792728653582860428) (lf 8264961094718503436332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1504246261309063182) (lf 8560081975002093977638) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 3162371)) (node (node (lf 15944596496389) (lf 8265060158517142978576) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299813) (lf 130856850128908) (lf 64325524299813) (lf 64325524299813)) (lf 1007643) (lf 3260741)) (node (node (lf 1288063580369010702) (lf 8265069170114444247064) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1126004372998078634) (lf 6493992581253686394892) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15906676933) (lf 3473791))) (node (node (node (lf 1006706695) (lf 1008913530189774888) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 8264961087021922041886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1892551) (lf 1507388) (lf 1892551) (lf 1892551)) (lf 16443547829)) (node (node (lf 1171471) (lf 1134986279256293392) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 7600878312461798129716) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 1071961176327831594) (lf 6510223439) (lf 6510223439)) (lf 3375385)) (node (node (lf 3691241495) (lf 6641539518842936737816) (lf 3691241495) (lf 3691241495)) (node (lf 1098977826827436180) (lf 130856850325540) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8389369933) (lf 3424599)) (node (node (lf 1466531) (lf 864783491727163420) (lf 1466531) (lf 1466531)) (node (lf 68723839311925) (lf 130851279437836) (lf 68723839311925) (lf 68723839311925)) (lf 15503777959) (lf 878307490117713936))) (node (node (node (lf 22541666230281) (lf 1008905283517022260) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 7600833269868454576168) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 114361960628286) (lf 5302231115) (lf 5302231115)) (lf 1007723)) (node (node (lf 927828394321764490) (lf 7527028265980833103888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106114751766673) (lf 7527109351664846848054) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 855781789896507442) (lf 15101206673) (lf 15101206673)) (lf 3522847)) (node (node (lf 1261056275853246472) (lf 6715389545532692463640) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9076626847213796245654) (lf 76974940848136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 193520556802128) (lf 3391851)) (node (node (lf 8412490009117514285188) (lf 918833285130780700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 12349243412) (lf 4362592287) (lf 4362592287)) (lf 16846250155) (lf 864780748853870616)))) (node (node (node (node (lf 1335431) (lf 107214866432028) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1135030259721961500) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702576) (lf 93469628776486) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040935654)) (node (node (lf 1138699) (lf 1008913531800387648) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 7600977385056530694184) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 855785095276511268) (lf 130306960629957) (lf 130306960629957)) (lf 1139548161054703836)) (node (node (lf 792713258540826760) (lf 7527091316375616405520) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 6863008549520194945170) (lf 9298167931624653324364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 135254830006422) (lf 3522875)) (node (node (lf 12550627467) (lf 7084387477402337886232) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399019) (lf 666609714691473420) (lf 34638710399019) (lf 34638710399019)) (lf 7852597349) (lf 3219847))) (node (node (node (lf 4630814725) (lf 1008895937332641822) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 9297933719155262193694) (lf 128105521160359) (lf 128105521160359)) (node (lf 1459221259480481796) (lf 11811651632) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1126035163149394098)) (node (node (lf 95117487743115) (lf 8264825971336519286800) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062946280693858444) (lf 8264979109117012951084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858300559) (lf 7010564480006927826982) (lf 114912858300559) (lf 114912858300559)) (lf 3326211)) (node (node (lf 10268876947) (lf 711652306021744664) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740181) (lf 14966669354) (lf 101716973740181) (lf 101716973740181)) (lf 2056413) (lf 3342663)) (node (node (lf 999886538786652302) (lf 810734797835190300) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227823600260169882) (lf 828755799320117260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15369543845) (lf 89619861569552))) (node (node (node (lf 4765048839) (lf 918828892922937388) (lf 4765048839) (lf 4765048839)) (node (lf 8560118009301034107016) (lf 7527136360068471586846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15637995717) (lf 15570763880) (lf 15637995717) (lf 15637995717)) (lf 135805928259766)) (node (node (lf 5301739535) (lf 6715326490739862650896) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 7527109350565335220276) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395921) (lf 130854233178160) (lf 53331750395921) (lf 53331750395921)) (lf 3490073)) (node (node (lf 12282175639) (lf 7526983234382605828120) (lf 12282175639) (lf 12282175639)) (node (lf 1396149973036711974) (lf 122606955495466) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 15101305037) (lf 3318163)) (node (node (lf 88255274414894044227608610) (lf 1134999473395925020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723570810909) (lf 12349194254) (lf 68723570810909) (lf 68723570810909)) (lf 860201) (lf 107212584484888))) (node (node (node (lf 92918464454791) (lf 918841538581725238) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131661) (lf 6862999535715749363752) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 129756331606096) (lf 15772262603) (lf 15772262603)) (lf 16980599019)) (node (node (lf 9346855575561) (lf 6641602564839673528336) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995944592) (lf 7527136373262611120182) (lf 105564995944592) (lf 105564995944592)) (node (lf 16376365252) (lf 129754720993340) (lf 16376365252) (lf 16376365252)) (lf 3326245)) (node (node (lf 101715094446217) (lf 7600833261072361553944) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974313) (lf 96766150443016) (lf 101717107974313) (lf 101717107974313)) (lf 106994141370981130044981282) (lf 3375473)) (node (node (lf 3691323431) (lf 837769590141796380) (lf 3691323431) (lf 3691323431)) (node (lf 4228341791) (lf 738671706776043540) (lf 4228341791) (lf 4228341791)) (lf 8389501005) (lf 1134990677302861848)))) (node (node (node (node (lf 1597579) (lf 123158389325852) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 6862945487022662680606) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575601) (lf 104464745218086) (lf 12953575601) (lf 12953575601)) (lf 7315726385)) (node (node (lf 11476770955) (lf 1135020368882270286) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 9298167911833444024360) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 855774093315112996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3129406)) (node (node (lf 3422724115) (lf 7527109330774125920272) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1004399483054063624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 761939) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 9297996766251510611992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558541550600218) (lf 96766418878476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852564549) (lf 3441021))) (node (node (node (lf 13221568645) (lf 810740302842593320) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 7527082316872943042590) (lf 128104984289445) (lf 128104984289445)) (node (lf 1876165) (lf 127555160834096) (lf 1876165) (lf 1876165)) (lf 8389566517)) (node (node (lf 112709673787525) (lf 774698303697944592) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259879) (lf 9298023798844391161900) (lf 4228259879) (lf 4228259879)) (node (lf 8781650092566125297862) (lf 1098969576328626214) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3211529)) (node (node (lf 12147957909) (lf 819738698689249304) (lf 12147957909) (lf 12147957909)) (node (lf 134702322573461) (lf 14966833214) (lf 134702322573461) (lf 134702322573461)) (lf 2056395) (lf 3490125)) (node (node (lf 8191210140077751713934) (lf 918821190502694940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311931) (lf 7674638245168773726220) (lf 68723839311931) (lf 68723839311931)) (lf 16040927463) (lf 878288798419763216))) (node (node (node (lf 11208351879) (lf 819754092724666420) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 9298077834343338311710) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14027366537) (lf 12751192124) (lf 14027366537) (lf 14027366537)) (lf 206715971502168)) (node (node (lf 113809185431691) (lf 7600770206279531741200) (lf 113809185431691) (lf 113809185431691)) (node (lf 401425) (lf 7527136372163099492404) (lf 401425) (lf 401425)) (node (lf 123709085573325) (lf 1062946276330930224) (lf 123709085573325) (lf 123709085573325)) (lf 3473693)) (node (node (lf 12282224791) (lf 6641584554839210524696) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 1062972119417978928) (lf 101717107957927) (lf 101717107957927)) (lf 16980353229) (lf 3473761)) (node (node (lf 95119098552453) (lf 864785690750451740) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 1071953477867274254) (lf 1564735) (lf 1564735)) (lf 7315742763) (lf 878300893584719896))) (node (node (node (lf 11342520455) (lf 864793393975787578) (lf 11342520455) (lf 11342520455)) (node (lf 59926403964965) (lf 7527091329569755938856) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 828753601907441700) (lf 15772246155) (lf 15772246155)) (lf 2072701)) (node (node (lf 44533509398537) (lf 7600833256674315042832) (lf 44533509398537) (lf 44533509398537)) (node (lf 32439284441139) (lf 9298077847537477845046) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184144532) (lf 130854635896894) (lf 134155184144532) (lf 134155184144532)) (lf 3391789)) (node (node (lf 828746454143238280) (lf 6862999526919656341528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 114358336749576) (lf 101717107875993) (lf 101717107875993)) (lf 1876163) (lf 3482023)) (node (node (lf 100616656707719) (lf 1008906378532012060) (lf 100616656707719) (lf 100616656707719)) (node (lf 516151) (lf 1062930883168141332) (lf 516151) (lf 516151)) (lf 139104127639757) (lf 107212987154460))))) (node (node (node (node (node (lf 1106053) (lf 107213926793244) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999074) (lf 1008908577555300380) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691372703) (lf 12349374500) (lf 106115691372703) (lf 106115691372703)) (lf 1135037413930598604)) (node (node (lf 10268778629) (lf 1008913531397734458) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 7527109343968265453608) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 8707628904894762926116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 14020088513050138345532)) (node (node (lf 97316511015053) (lf 7084360451406527102992) (lf 97316511015053) (lf 97316511015053)) (node (lf 100617462112403) (lf 7600923351756606799930) (lf 100617462112403) (lf 100617462112403)) (node (lf 1540279456575832086) (lf 130855037599804) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 3359031)) (node (node (lf 1946378251) (lf 9297969744653746339864) (lf 1946378251) (lf 1946378251)) (node (lf 864792845495992488) (lf 8560027915313891016712) (lf 864792845495992488) (lf 864792845495992488)) (lf 1892515) (lf 3252619))) (node (node (node (lf 872488965) (lf 810734797835231262) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 9297915704756752678942) (lf 101716168335525) (lf 101716168335525)) (node (lf 581699) (lf 11408998442) (lf 581699) (lf 581699)) (lf 202317119488048)) (node (node (lf 11476885643) (lf 6346364587667236257808) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 6863008545114027376684) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 828759099599880230) (lf 1695823) (lf 1695823)) (lf 16913268928)) (node (node (lf 801725406134829203) (lf 7600923328666862616592) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 64324987412517) (lf 1004399483322499084) (lf 64324987412517) (lf 64324987412517)) (lf 1007699) (lf 3522881)) (node (node (lf 1302559) (lf 7600977376260437671960) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 129751768203276) (lf 138001528610987) (lf 138001528610987)) (lf 15638241477) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1008898681950502947) (lf 13221666949) (lf 13221666949)) (node (lf 128105521225897) (lf 7084369466302363254814) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 104465550524466) (lf 1630279) (lf 1630279)) (lf 16980549861)) (node (node (lf 918828891648401546) (lf 918813493921284112) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228177935) (lf 6863008549512073887796) (lf 4228177935) (lf 4228177935)) (node (lf 53331750412365) (lf 1062950678538584106) (lf 53331750412365) (lf 53331750412365)) (lf 3522833)) (node (node (lf 2080579607) (lf 1134990677302804504) (lf 2080579607) (lf 2080579607)) (node (lf 828761849185206420) (lf 122607895871524) (lf 828761849185206420) (lf 828761849185206420)) (lf 6510321741) (lf 3490127)) (node (node (lf 1351843) (lf 810740295393411100) (lf 1351843) (lf 1351843)) (node (lf 68723570860061) (lf 1062950676525318156) (lf 68723570860061) (lf 68723570860061)) (lf 16040911047) (lf 837759150552727568))) (node (node (node (lf 1122313) (lf 878307492533633076) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204834) (lf 6862963506918730334248) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 127557309087880) (lf 1949756) (lf 127557309087880) (lf 127557309087880)) (lf 8389615723)) (node (node (lf 113810124955783) (lf 6715371526736136437776) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477585) (lf 8265069185507607035956) (lf 4362477585) (lf 4362477585)) (node (lf 15101206733) (lf 101167015624754) (lf 15101206733) (lf 15101206733)) (lf 3440927)) (node (node (lf 1261056275853262868) (lf 8264898033328603856920) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 7010591510958326464662) (lf 129757338239036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401323098192) (lf 3260771)) (node (node (lf 125906229502117) (lf 819754091852234780) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 91269397528596) (lf 4362592311) (lf 4362592311)) (lf 15906726059) (lf 837759151089598488)))) (node (node (node (node (lf 1597573) (lf 107214463729692) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1135012667535654940) (lf 1384489) (lf 1384489)) (node (lf 105015844192414) (lf 129753378816036) (lf 105015844192414) (lf 105015844192414)) (lf 9298226494919463764140)) (node (node (lf 11342585993) (lf 918841539252813888) (lf 11342585993) (lf 11342585993)) (node (lf 59926672416781) (lf 7527136365566029725736) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 8707655926492527198244) (lf 130305886871693) (lf 130305886871693)) (lf 16980549869)) (node (node (lf 97316510998665) (lf 9297969740255699828752) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816619585683) (lf 7600977398250670227520) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023623) (lf 1071971073274806334) (lf 2023623) (lf 2023623)) (lf 3522871)) (node (node (lf 10671579275) (lf 7600878297068635340824) (lf 10671579275) (lf 10671579275)) (node (lf 864792845361676440) (lf 8560081958509419560968) (lf 864792845361676440) (lf 864792845361676440)) (lf 1990851) (lf 3449251))) (node (node (node (lf 2483134469) (lf 878307491057238046) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 7084324430306089467934) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 15973302314) (lf 1663171) (lf 1663171)) (lf 16443662515)) (node (node (lf 24740957921293) (lf 7084234350616960499728) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693907620) (lf 9297978762848117375020) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1504246261309030414) (lf 9002803832771928522790) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 3252619)) (node (node (lf 29139004497941) (lf 9298077826646756917264) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299797) (lf 122607895691278) (lf 64325524299797) (lf 64325524299797)) (lf 12765696388744587329562) (lf 3342661)) (node (node (lf 1288063580368977934) (lf 9298167903037351002136) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1126004372998078618) (lf 738667308729532428) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906676901) (lf 3506559))) (node (node (node (lf 2617319431) (lf 837764099630121004) (lf 2617319431) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 9297978755151535980574) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630343) (lf 12752191550) (lf 1630343) (lf 1630343)) (lf 1135041812513980596)) (node (node (lf 1140973579) (lf 6198817656675055681552) (lf 1140973579) (lf 1140973579)) (node (lf 3288703017) (lf 8264961099116549947444) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412305) (lf 801737494722134064) (lf 53331750412305) (lf 53331750412305)) (lf 3408153)) (node (node (lf 10268893331) (lf 6715326495137909162008) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296204436) (lf 1004399485067329574) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6241755165) (lf 3490135)) (node (node (lf 1351717) (lf 918826688060915740) (lf 1351717) (lf 1351717)) (node (lf 68723839311901) (lf 1098955282677465100) (lf 68723839311901) (lf 68723839311901)) (lf 1908841) (lf 927848735286345744))) (node (node (node (lf 9740061023700435124228) (lf 1008905279020490804) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 127556100358206) (lf 7181279307) (lf 7181279307)) (lf 1007675)) (node (node (lf 927828394321764486) (lf 7600815242275805528080) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751733905) (lf 7600896327959819272246) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229322190992) (lf 104465953177660) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227941)) (node (node (lf 84122774184073) (lf 6862963498122637312024) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 78074452492296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 193520556769360) (lf 3178861)) (node (node (lf 8412526037914533249156) (lf 927840484519739420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341815) (lf 9932603412) (lf 4228341815) (lf 4228341815)) (lf 15772246187) (lf 927848735823216664)))) (node (node (node (node (lf 1597575) (lf 107215269134364) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 6346436652957855711262) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223028272) (lf 96768163708966) (lf 175926223028272) (lf 175926223028272)) (lf 16040935630)) (node (node (lf 2885787659) (lf 1135014321366990912) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 8265060171711282511912) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886822541) (lf 1044936279626416164) (lf 130305886822541) (lf 130305886822541)) (lf 3129466)) (node (node (lf 936845489248256136) (lf 8264961079325340647440) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8929061901273753084066) (lf 9298167932724164952142) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 794713) (lf 3178813)) (node (node (lf 837756402512576650) (lf 7527109335172172431384) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064487979) (lf 90169349013516) (lf 33539064487979) (lf 33539064487979)) (lf 7047258181) (lf 3375485))) (node (node (node (lf 9463472261) (lf 1008913529518686238) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 6715425577628246376478) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940561512599404548) (lf 104465416306736) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2007157)) (node (node (lf 112709673787531) (lf 9297843639466133225488) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288686631) (lf 7527136367765052981292) (lf 3288686631) (lf 3288686631)) (node (lf 131405666967695) (lf 855785095410728998) (lf 131405666967695) (lf 131405666967695)) (lf 3350935)) (node (node (lf 12147925139) (lf 756688302966538264) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025331) (lf 14966718512) (lf 134702591025331) (lf 134702591025331)) (lf 1810587) (lf 3375437)) (node (node (lf 999903581552459926) (lf 819741997224149020) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026805) (lf 765688906493804556) (lf 35738222026805) (lf 35738222026805)) (lf 7047274567) (lf 107212047613968))) (node (node (node (lf 9597689991) (lf 918841537910636588) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 7600923336363444011038) (lf 1400875) (lf 1400875)) (node (lf 14027382921) (lf 15839199340) (lf 14027382921) (lf 14027382921)) (lf 206715971502168)) (node (node (lf 43432789794827) (lf 6862900443329807499280) (lf 43432789794827) (lf 43432789794827)) (node (lf 401449) (lf 7600896326860307644468) (lf 401449) (lf 401449)) (node (lf 5436448785) (lf 855780690384879664) (lf 5436448785) (lf 5436448785)) (lf 3375389)) (node (node (lf 10671546515) (lf 8264852997332330070040) (lf 10671546515) (lf 10671546515)) (node (lf 1396149973036711958) (lf 130856850374698) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 16980386013) (lf 3375457)) (node (node (lf 88255274378863047984037892) (lf 810742494416699420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 104463134605326) (lf 68723570745373) (lf 68723570745373)) (lf 15638257833) (lf 878288798956634136))) (node (node (node (lf 9731907719) (lf 927848737836482614) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416811) (lf 8264952085320225423400) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 15973810280) (lf 13758980235) (lf 13758980235)) (lf 16980598971)) (node (node (lf 26939175854093) (lf 6862963493724590800912) (lf 26939175854093) (lf 26939175854093)) (node (lf 105564995911824) (lf 7600923349557583544374) (lf 105564995911824) (lf 105564995911824)) (node (lf 14765555860) (lf 15973417020) (lf 14765555860) (lf 14765555860)) (lf 3162407)) (node (node (lf 828746454143238280) (lf 8264916047727113371672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 12349145096) (lf 101717107974297) (lf 101717107974297)) (lf 1892581) (lf 3408241)) (node (node (lf 3691307015) (lf 864791188308672540) (lf 3691307015) (lf 3691307015)) (node (lf 516155) (lf 792714902304587796) (lf 516155) (lf 516155)) (lf 8389500973) (lf 1134990677303123992)))) (node (node (node (node (lf 1335443) (lf 138551552344092) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 7084306415907579953182) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953526449) (lf 15973269542) (lf 12953526449) (lf 12953526449)) (lf 7047094321)) (node (node (lf 13624254603) (lf 1135030264486920288) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577771) (lf 6862999537914772619308) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 1062939679261163556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 25636585534)) (node (node (lf 10403094675) (lf 7600896307069098344464) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 122607895642120) (lf 1482805) (lf 1482805)) (lf 761931) (lf 3375425)) (node (node (lf 10478164998020038606868) (lf 7527136356769936703512) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124557991190806554) (lf 12349177868) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7852564517) (lf 3473789))) (node (node (node (lf 10000375941) (lf 878301994170105896) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 7600869293167915466782) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613957) (lf 129754184122416) (lf 1613957) (lf 1613957)) (lf 13724936101522781798452)) (node (node (lf 112711552868493) (lf 810727101253779472) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288653839) (lf 7600977387255553949740) (lf 3288653839) (lf 3288653839)) (node (lf 8191291231262545068174) (lf 1071961176059396134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3293449)) (node (node (lf 12147925125) (lf 837753097467166744) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 15839518828) (lf 101716973625493) (lf 101716973625493)) (lf 1663131) (lf 3359055)) (node (node (lf 303139) (lf 927828389891653660) (lf 303139) (lf 303139)) (node (lf 33539064504365) (lf 8707655913298387664908) (lf 33539064504365) (lf 33539064504365)) (lf 16577798375) (lf 810737552788455440))) (node (node (node (lf 13355835527) (lf 878301994975412276) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 9298086841542593069086) (lf 102815948431499) (lf 102815948431499)) (node (lf 15638077577) (lf 13153894460) (lf 15638077577) (lf 15638077577)) (lf 25233784920)) (node (node (lf 87420906365063) (lf 8264852992934283558928) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288703017) (lf 7600923348458071916596) (lf 3288703017) (lf 3288703017)) (node (lf 114912858316945) (lf 130853695356976) (lf 114912858316945) (lf 114912858316945)) (lf 3490077)) (node (node (lf 12282159239) (lf 6715371531134182948888) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957911) (lf 130856850423856) (lf 101717107957911) (lf 101717107957911)) (lf 1843423) (lf 3490145)) (node (node (lf 125905692598437) (lf 918828887084204060) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 1044913185855340558) (lf 4362592315) (lf 4362592315)) (lf 13355992207901063725098) (lf 819738698689306648))) (node (node (node (lf 84122371432581) (lf 878307492936286266) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898317) (lf 7600878305864728363048) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 8560036937906308562980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727329366077)) (node (node (lf 10035389090457605750796) (lf 8264916043329066860560) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 32439284424723) (lf 8265069186607118663734) (lf 32439284424723) (lf 32439284424723)) (node (lf 729159) (lf 130855843856464) (lf 729159) (lf 729159)) (lf 3457327)) (node (node (lf 101165338640520) (lf 7084360455804573614104) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703145) (lf 127552476479496) (lf 106115288703145) (lf 106115288703145)) (lf 1876131) (lf 3506545)) (node (node (lf 127005875314855) (lf 1135007169977434140) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309023) (lf 91270471270436) (lf 4228309023) (lf 4228309023)) (lf 139104127639725) (lf 92361661374492))))) (node (node (node (node (node (lf 1138821) (lf 98959536447516) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 1135009369000722460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 105015911309471) (lf 11006345252) (lf 105015911309471) (lf 105015911309471)) (lf 1135037413930598572)) (node (node (lf 11342520453) (lf 1135009371618508858) (lf 11342520453) (lf 11342520453)) (node (lf 59926672416805) (lf 7600896320263237877800) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 828759099465662500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 14020088509751603462204)) (node (node (lf 114908697059469) (lf 7527082309176361648144) (lf 114908697059469) (lf 114908697059469)) (node (lf 133602945179827) (lf 9298023806540972556346) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827015) (lf 130855843004476) (lf 1827015) (lf 1827015)) (lf 3408183)) (node (node (lf 3959660571) (lf 6863008534118911098904) (lf 3959660571) (lf 3959660571)) (node (lf 864792845495992472) (lf 6494001586253917896712) (lf 864792845495992472) (lf 864792845495992472)) (lf 1990891) (lf 3375481))) (node (node (node (lf 1409359877) (lf 810734798842003486) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 6641602572536254922782) (lf 92919941079177) (lf 92919941079177)) (node (lf 614467) (lf 104465013653546) (lf 614467) (lf 614467)) (lf 1990771)) (node (node (lf 13624500363) (lf 6641512492847125954576) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 7084369473998944649260) (lf 130304007577765) (lf 130304007577765)) (node (lf 1504246261309063238) (lf 792724797909237798) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 1835200)) (node (node (lf 1220629) (lf 8265006115321614434320) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 122604942229516) (lf 64324987412501) (lf 64324987412501)) (lf 1007691) (lf 3547567)) (node (node (lf 1288046537603203086) (lf 8265060162915189489688) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 102816351084699) (lf 15973056524) (lf 102816351084699) (lf 102816351084699)) (lf 15638241445) (lf 3408255))) (node (node (node (lf 13221798021) (lf 1008898686447255592) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160329) (lf 7527091324072197799966) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736546106338197510) (lf 15973367858) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104664461493)) (node (node (lf 918828891447050372) (lf 927820693310242832) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1360121175547920398) (lf 7084369478396991160372) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 5436465229) (lf 1062942977796046890) (lf 5436465229) (lf 5436465229)) (lf 3178773)) (node (node (lf 1677910023) (lf 6198817661073102192664) (lf 1677910023) (lf 1677910023)) (node (lf 1098979476296319140) (lf 122606552842276) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8389402717) (lf 3539279)) (node (node (lf 1368227) (lf 819747494782369820) (lf 1368227) (lf 1368227)) (node (lf 35738221977645) (lf 882782497342455820) (lf 35738221977645) (lf 35738221977645)) (lf 16040911015) (lf 878304191582781456))) (node (node (node (lf 13745036271623) (lf 927848737702264884) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053936882281627786) (lf 7084324435803647606824) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 127557309071496) (lf 16375513148) (lf 127557309071496) (lf 127557309071496)) (lf 8389615675)) (node (node (lf 711647915559436422) (lf 6862945479326081286160) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751766697) (lf 9298167918430513791028) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027432081) (lf 130854233194546) (lf 14027432081) (lf 14027432081)) (lf 3473695)) (node (node (lf 10330573011789929414664) (lf 9297915701458217795608) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 15973736508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401323098192) (lf 3309923)) (node (node (lf 6641602578041397330052) (lf 837768490630152220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 93468420816916) (lf 4362592287) (lf 4362592287)) (lf 16846282987) (lf 837753098071392280)))) (node (node (node (node (lf 1138823) (lf 107214597963804) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 1008918473160097820) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 15973253156) (lf 1581121) (lf 1581121)) (lf 1135037413527748780)) (node (node (lf 11342651529) (lf 927847087293972544) (lf 11342651529) (lf 11342651529)) (node (lf 33538124849165) (lf 7600923341861002149928) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 828760198977306660) (lf 114912724033677) (lf 114912724033677)) (lf 16980549853)) (node (node (lf 114908697043081) (lf 6863008529720864587792) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213631667) (lf 9298077853035035983936) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 1071984267414536254) (lf 1630359) (lf 1630359)) (lf 3359035)) (node (node (lf 12550660251) (lf 8264961083723387158552) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 855785093397463048) (lf 1531963) (lf 1531963)) (lf 1990819) (lf 3506553))) (node (node (node (lf 4630618117) (lf 918841536971112478) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 7527046288075924013086) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 134151828045866) (lf 1613893) (lf 1613893)) (lf 16577880243)) (node (node (lf 42333143965709) (lf 7526956208386795044880) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693907596) (lf 7084387488397454164012) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1504245711217672206) (lf 828760199111524390) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 3285391)) (node (node (lf 10182836931262867980292) (lf 9298086833846011674640) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11363716799950764785684) (lf 130856850145294) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1827037) (lf 3162439)) (node (node (lf 10551816850382935736334) (lf 756691601501437980) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1126004372998013082) (lf 8707601870102859120652) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16443547845) (lf 3539327))) (node (node (node (lf 4764803079) (lf 864785697394393132) (lf 4764803079) (lf 4764803079)) (node (lf 8560118005452542083208) (lf 8264979101420431556638) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503843527) (lf 13154844740) (lf 15503843527) (lf 15503843527)) (lf 16577880247)) (node (node (lf 2080514063) (lf 6346391609265000529936) (lf 2080514063) (lf 2080514063)) (node (lf 401453) (lf 9297978767246163886132) (lf 401453) (lf 401453)) (node (lf 5436465169) (lf 101166881407024) (lf 5436465169) (lf 5436465169)) (lf 3424537)) (node (node (lf 10671562903) (lf 6862900447727854010392) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 122607895887910) (lf 1499191) (lf 1499191)) (lf 8389369885) (lf 3359067)) (node (node (lf 29140078370853) (lf 927833887449874460) (lf 29140078370853) (lf 29140078370853)) (node (lf 33538661785629) (lf 93468018163726) (lf 33538661785629) (lf 33538661785629)) (lf 860263) (lf 1008895936393117712))) (node (node (node (lf 9740061028098481635332) (lf 1008913530995081268) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055131685) (lf 9297933724652820332584) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214667) (lf 15973466174) (lf 5302214667) (lf 5302214667)) (lf 8255266875)) (node (node (lf 927828394254614662) (lf 8264898028930557345808) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105564995944616) (lf 8264979114614571089974) (lf 105564995944616) (lf 105564995944616)) (node (lf 679955) (lf 114361557975100) (lf 679955) (lf 679955)) (lf 3260709)) (node (node (lf 101715094462613) (lf 7084324427007554584600) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 90169080578056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305041) (lf 3244397)) (node (node (lf 8412526040113556504708) (lf 1008905279020367900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148511) (lf 129752305074196) (lf 34638576148511) (lf 34638576148511)) (lf 1941613) (lf 1008895936929988632)))) (node (node (node (node (lf 1204363) (lf 112163272884252) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 6641584558137745408030) (lf 57727649128487) (lf 57727649128487)) (node (lf 175926223011888) (lf 12349390886) (lf 175926223011888) (lf 175926223011888)) (lf 16040902862)) (node (node (lf 9597722763) (lf 1008918479804039244) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 8265069178910537269288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629901) (lf 130854233079844) (lf 130306960629901) (lf 130306960629901)) (lf 25636585534)) (node (node (lf 936845489248239752) (lf 9297978747454954586128) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8929043885775664726162) (lf 1004392885984198664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510288921) (lf 3244349)) (node (node (lf 33537050976269) (lf 7600896311467144855576) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576115755) (lf 91268860657676) (lf 34638576115755) (lf 34638576115755)) (lf 7047258149) (lf 3391869))) (node (node (node (lf 10000343173) (lf 1135014319085289502) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222821) (lf 6862999530218191224862) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679557) (lf 107763951239216) (lf 1679557) (lf 1679557)) (lf 8389566579)) (node (node (lf 112711552835723) (lf 711647907975233552) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259883) (lf 7600923344060025405484) (lf 4228259883) (lf 4228259883)) (node (lf 113813078204559) (lf 1044936279760633894) (lf 113813078204559) (lf 113813078204559)) (lf 3514795)) (node (node (lf 99516071190661) (lf 774702701744455704) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 1826876) (lf 99517816152213) (lf 99517816152213)) (lf 2056415) (lf 3391821)) (node (node (lf 999903581552459918) (lf 837756396002066460) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738222026797) (lf 8707628891700623392780) (lf 35738222026797) (lf 35738222026797)) (lf 7047274535) (lf 711647908310794256))) (node (node (node (lf 11208302727) (lf 1008913530458210348) (lf 11208302727) (lf 11208302727)) (node (lf 3959791659) (lf 9298023791147809767454) (lf 3959791659) (lf 3959791659)) (node (lf 15637995657) (lf 1949880) (lf 15637995657) (lf 15637995657)) (lf 25233883240)) (node (node (lf 5301854223) (lf 7084261372214724771856) (lf 5301854223) (lf 5301854223)) (node (lf 4362477585) (lf 8264979113515059462196) (lf 4362477585) (lf 4362477585)) (node (lf 6510223377) (lf 882802288551755824) (lf 6510223377) (lf 6510223377)) (lf 3391773)) (node (node (lf 12282159251) (lf 9297870665461944008728) (lf 12282159251) (lf 12282159251)) (node (lf 1396146124410372118) (lf 122607895969840) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1810637) (lf 3408225)) (node (node (lf 88255274414891845003001860) (lf 819749693805658140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95507501207548606221221916) (lf 15973072910) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 15638241449) (lf 774708756306296856))) (node (node (node (lf 92919001325703) (lf 1008906383028650038) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898341) (lf 9297969753449839362088) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 15973843052) (lf 15772278987) (lf 15772278987)) (lf 16846315707)) (node (node (lf 26939175854089) (lf 7084324422609508073488) (lf 26939175854089) (lf 26939175854089)) (node (lf 864788446778294416) (lf 8265006136212335362102) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16376365204) (lf 134152767569980) (lf 16376365204) (lf 16376365204)) (lf 3227943)) (node (node (lf 84122707067016) (lf 9297933715856727310360) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288719529) (lf 9127297032) (lf 106115288719529) (lf 106115288719529)) (lf 1925349) (lf 3441009)) (node (node (lf 6912663591) (lf 918834384642424860) (lf 6912663591) (lf 6912663591)) (node (lf 4228341791) (lf 101165002358804) (lf 4228341791) (lf 4228341791)) (lf 7315497005) (lf 1135014318682636312)))) (node (node (node (node (lf 1597587) (lf 756691601501478942) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 7527028273677414498334) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115624272048) (lf 96768432144426) (lf 106115624272048) (lf 106115624272048)) (lf 202317388120144)) (node (node (lf 10403045515) (lf 684626310076760080) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 7084360466799689891884) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 130852890050596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980385985)) (node (node (lf 12013707411) (lf 8264979093723850162192) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834789) (lf 14966423564) (lf 33538661834789) (lf 33538661834789)) (lf 1007709) (lf 3408193)) (node (node (lf 10478164998020038606860) (lf 7600923333064909127704) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105015911276715) (lf 9395732492) (lf 105015911276715) (lf 105015911276715)) (lf 6778560549) (lf 3506557))) (node (node (node (lf 11074117765) (lf 878304193193394216) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 8264952079822667284510) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369609413) (lf 15973351472) (lf 15369609413) (lf 15369609413)) (lf 16980549875)) (node (node (lf 112711552835717) (lf 819734300642738192) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210727) (lf 9298077842039919706156) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125265038) (lf 792726996932493354) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3326217)) (node (node (lf 810731505810817156) (lf 918817891967795224) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 1949919) (lf 134702591025317) (lf 134702591025317)) (lf 2056347) (lf 3408207)) (node (node (lf 319523) (lf 1008893184392282140) (lf 319523) (lf 319523)) (node (lf 33539064504349) (lf 1071953477733056524) (lf 33539064504349) (lf 33539064504349)) (lf 15638257863) (lf 878300893047848976))) (node (node (node (lf 11208417415) (lf 837768490630152227) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 9298167906335885885470) (lf 129205167038635) (lf 129205167038635)) (node (lf 127557309087940) (lf 13959299132) (lf 127557309087940) (lf 127557309087940)) (lf 206715971502168)) (node (node (lf 113809185431687) (lf 9297870661063897497616) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702993) (lf 8265006135112823734324) (lf 3288702993) (lf 3288702993)) (node (lf 15101206735) (lf 8560145030894435418160) (lf 15101206735) (lf 15101206735)) (lf 3522845)) (node (node (lf 1253401) (lf 6862945483724127797272) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 14966784060) (lf 135802102669491) (lf 135802102669491)) (lf 1827023) (lf 3514795)) (node (node (lf 99517145063557) (lf 927836086473162780) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356244511) (lf 130851413655566) (lf 35738356244511) (lf 35738356244511)) (lf 16040960235) (lf 819738699561877528))) (node (node (node (lf 92918464454789) (lf 918841538850160698) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723179) (lf 8264961092519480180776) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 9002758795676143108132) (lf 1679437) (lf 1679437)) (lf 14020088513050675347548)) (node (node (lf 10035389090457605750792) (lf 9297933711458680799248) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 63225878470707) (lf 9298086854736732602422) (lf 63225878470707) (lf 63225878470707)) (node (lf 729111) (lf 130857722904684) (lf 729111) (lf 729111)) (lf 3162419)) (node (node (lf 101165338624136) (lf 7527082313574408159256) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288703129) (lf 15973023752) (lf 106115288703129) (lf 106115288703129)) (lf 1925351) (lf 3178869)) (node (node (lf 127004935774343) (lf 864793387331960860) (lf 127004935774343) (lf 127004935774343)) (node (lf 516127) (lf 93469494558756) (lf 516127) (lf 516127)) (lf 139104127590605) (lf 92369915805724))))) (node (node (node (node (node (lf 1204357) (lf 98966985670684) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 918839882200645660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105565935583414) (lf 104464611000356) (lf 105565935583414) (lf 105565935583414)) (lf 1067481769849749676)) (node (node (lf 92919001391241) (lf 1135014320964337722) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538393350157) (lf 8264979106917989695528) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 792723698397610020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16980599029)) (node (node (lf 114908697059465) (lf 7600869285471334072336) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816485367955) (lf 8265060181606887161914) (lf 102816485367955) (lf 102816485367955)) (node (lf 2023647) (lf 130857453813820) (lf 2023647) (lf 2023647)) (lf 3424567)) (node (node (lf 3959676955) (lf 7084369463003828371480) (lf 3959676955) (lf 3959676955)) (node (lf 833265998702641304) (lf 8560036922513145774088) (lf 833265998702641304) (lf 833265998702641304)) (lf 1925315) (lf 3408249))) (node (node (node (lf 2483101701) (lf 878301993499017246) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 6715389548831227346974) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 107763548586026) (lf 1614019) (lf 1614019)) (lf 7852679219)) (node (node (lf 1155085) (lf 6715299469142098378768) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7527091331768779194412) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322785372643846045710) (lf 7010555472807673069606) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 16913268928)) (node (node (lf 15944596496403) (lf 9298023783451228373008) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538661720085) (lf 130851279626252) (lf 33538661720085) (lf 33538661720085)) (lf 614427) (lf 3178821)) (node (node (lf 1288063580369010710) (lf 9298077831044803428376) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 855786745484361882) (lf 6272631652368769122316) (lf 855786745484361882) (lf 855786745484361882)) (lf 16443613413) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 1008898681950724136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6789194545579406164104) (lf 7600878300367170224158) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695943) (lf 134152364916786) (lf 1695943) (lf 1695943)) (lf 16980549813)) (node (node (lf 918828891648401540) (lf 1008885487810871312) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1360121175547887630) (lf 7527091336166825705524) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 44535523155985) (lf 130853292703786) (lf 44535523155985) (lf 44535523155985)) (lf 3277077)) (node (node (lf 3691192343) (lf 6346391613663047041048) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 1062972118612672548) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 6510321693) (lf 3359063)) (node (node (lf 1400995) (lf 837761893560287260) (lf 1400995) (lf 1400995)) (node (lf 35738221977629) (lf 1062926485121630220) (lf 35738221977629) (lf 35738221977629)) (lf 16577781927) (lf 864780748316999696))) (node (node (node (lf 13745036271621) (lf 1008905279020367907) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913990596238000266) (lf 7527046293573482151976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 107764890763326) (lf 1663051) (lf 1663051)) (lf 1007731)) (node (node (lf 927820697673220230) (lf 7084306408210998558736) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318390276241) (lf 7084387493895012302902) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085556881) (lf 1098979476094484530) (lf 123709085556881) (lf 123709085556881)) (lf 3490079)) (node (node (lf 1261056275853262856) (lf 6641602569237720039448) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9076653869361651925142) (lf 130856850538558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556802136) (lf 3342691)) (node (node (lf 8412526040113757855906) (lf 864790088797028380) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532543) (lf 96766955749396) (lf 532543) (lf 532543)) (lf 16040943787) (lf 878304192119652376)))) (node (node (node (node (lf 1204359) (lf 102265520603164) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1135019264605519900) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028284) (lf 134151425392676) (lf 175926223028284) (lf 175926223028284)) (lf 131407344877774)) (node (node (lf 6198790635083801870468) (lf 927848738507571264) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477723173) (lf 8265006128515753967656) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323533) (lf 101166076100644) (lf 130306155323533) (lf 130306155323533)) (lf 16980484317)) (node (node (lf 114910844559501) (lf 7084369458605781860368) (lf 114910844559501) (lf 114910844559501)) (node (lf 133602945163411) (lf 9298167925027583557696) (lf 133602945163411) (lf 133602945163411)) (lf 2023575) (lf 3391803)) (node (node (lf 12550627475) (lf 9297978751853001097240) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399027) (lf 78074720927756) (lf 34638710399027) (lf 34638710399027)) (lf 8929278100447367282850) (lf 3187075))) (node (node (node (lf 4630683653) (lf 927848736225869854) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 8264916051025648255006) (lf 101716168335497) (lf 101716168335497)) (node (lf 1459208065340948484) (lf 12349472816) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 16846315699)) (node (node (lf 42334217805837) (lf 7600743184681767469072) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 7527109346167288709164) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967755) (lf 801731997163995174) (lf 131405666967755) (lf 131405666967755)) (lf 3293443)) (node (node (lf 99516071190675) (lf 9298167898639304491024) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 14966620196) (lf 101716973740197) (lf 101716973740197)) (lf 1810635) (lf 3293511)) (node (node (lf 105014032031887) (lf 774706000279355420) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126002723126591642) (lf 6494019602851450667020) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16443547813) (lf 107214463729699))) (node (node (node (lf 4764852231) (lf 878307491996762156) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123400) (lf 9297996769550045495326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893165191) (lf 13960151120) (lf 13893165191) (lf 13893165191)) (lf 16577781943)) (node (node (lf 43432789811215) (lf 6641539514444890226704) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477609) (lf 7084387492795500675124) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 1044936280431722544) (lf 6510223437) (lf 6510223437)) (lf 3473689)) (node (node (lf 10268893319) (lf 7084261376612771282968) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 1004399485335765034) (lf 34638307680295) (lf 34638307680295)) (lf 1843421) (lf 3391835)) (node (node (lf 88253503491431971867082756) (lf 1008898681950502940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 96766553096206) (lf 68723570810925) (lf 68723570810925)) (lf 860261) (lf 1008913528579162128))) (node (node (node (lf 84122371432583) (lf 864791194952532022) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350187) (lf 6715425583125804515368) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893214411) (lf 134153170223166) (lf 13893214411) (lf 13893214411)) (lf 16980599027)) (node (node (lf 1187857) (lf 9297915697060171284496) (lf 1187857) (lf 1187857)) (node (lf 97318323159184) (lf 9297996782744185028662) (lf 97318323159184) (lf 97318323159184)) (node (lf 16443285653) (lf 127555697705020) (lf 16443285653) (lf 16443285653)) (lf 3309861)) (node (node (lf 101715094462601) (lf 7527046284777389129752) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 93467615510536) (lf 106115288719541) (lf 106115288719541)) (lf 123709958095056) (lf 3285391)) (node (node (lf 1368103) (lf 1135006070465789980) (lf 1368103) (lf 1368103)) (node (lf 4228341815) (lf 15973122068) (lf 4228341815) (lf 4228341815)) (lf 7315742797) (lf 1008913529116033048)))) (node (node (node (node (lf 1335435) (lf 113262784528412) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 6715371534432717832222) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575609) (lf 11140562982) (lf 12953575609) (lf 12953575609)) (lf 7315726417)) (node (node (lf 10403029131) (lf 1008919579315667022) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 9298086847040151207976) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1098979475154960420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 25636585534)) (node (node (lf 1812111379) (lf 7084387473004291375120) (lf 1812111379) (lf 1812111379)) (node (lf 8929061900174174208146) (lf 1004393985495842824) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 729113) (lf 3277117)) (node (node (lf 10478020865789331144716) (lf 8264979098121896673304) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550665754) (lf 93467883945996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7315693637) (lf 3416479))) (node (node (node (lf 11074084997) (lf 774711505823563816) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 7084360459103108497438) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758931077) (lf 114361021104176) (lf 13758931077) (lf 13758931077)) (lf 8389566565)) (node (node (lf 95117487743109) (lf 756683904920027152) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288686607) (lf 8265006130714777223212) (lf 3288686607) (lf 3288686607)) (node (lf 131405532717199) (lf 855775192826740774) (lf 131405532717199) (lf 131405532717199)) (lf 3178761)) (node (node (lf 10268876933) (lf 810731499300290584) (lf 10268876933) (lf 10268876933)) (node (lf 134702322573477) (lf 12751364158) (lf 134702322573477) (lf 134702322573477)) (lf 1826971) (lf 3457357)) (node (node (lf 999903581552427150) (lf 864777994168942620) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738222026781) (lf 792710504258076684) (lf 35738222026781) (lf 35738222026781)) (lf 6912794663) (lf 711647910458277904))) (node (node (node (lf 10134610055) (lf 819754091852234787) (lf 10134610055) (lf 10134610055)) (node (lf 7181131819) (lf 8265060166213724373022) (lf 7181131819) (lf 7181131819)) (node (lf 15638077637) (lf 16376070260) (lf 15638077637) (lf 15638077637)) (lf 25233883224)) (node (node (lf 87420906365067) (lf 7526983229984559317008) (lf 87420906365067) (lf 87420906365067)) (node (lf 532529) (lf 9297996781644673400884) (lf 532529) (lf 532529)) (node (lf 14027448525) (lf 1044931877553012784) (lf 14027448525) (lf 14027448525)) (lf 3440925)) (node (node (lf 10671546503) (lf 6346436649659320827928) (lf 10671546503) (lf 10671546503)) (node (lf 1396149973036613654) (lf 122607358148656) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 2072797) (lf 3440993)) (node (node (lf 99517413531813) (lf 837764092583575580) (lf 99517413531813) (lf 99517413531813)) (node (lf 95509714830349899919687724) (lf 747675607495917582) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 128108541542568) (lf 810737553325326360))) (node (node (node (lf 10268778631) (lf 1008913531129298998) (lf 10268778631) (lf 10268778631)) (node (lf 24741897609229) (lf 6863008542915004121128) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 6494001601647080685604) (lf 13893197963) (lf 13893197963)) (lf 16846250171)) (node (node (lf 26939175837705) (lf 7527046280379342618640) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 8265060179407863906358) (lf 1466419) (lf 1466419)) (node (lf 16376168596) (lf 1044939579503476798) (lf 16376168596) (lf 16376168596)) (lf 3162411)) (node (node (lf 101165338640532) (lf 6715425574329711493144) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719513) (lf 104462731952136) (lf 106115288719513) (lf 106115288719513)) (lf 1990885) (lf 3457393)) (node (node (lf 88859811120682653817520134) (lf 927841584031383580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 936830091722719252) (lf 4228309023) (lf 4228309023)) (lf 110016824868412175078228012) (lf 89620801110044)))) (node (node (node (node (lf 7158066364012550996100) (lf 756691603313459230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 7600815249972386922526) (lf 57727649128457) (lf 57727649128457)) (node (lf 1597507) (lf 97867943788586) (lf 1597507) (lf 1597507)) (lf 202317388120112)) (node (node (lf 11476787339) (lf 5829855753602429288464) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 7527082324569524437036) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1071961175925178404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2064608)) (node (node (lf 12013723795) (lf 9297996761853464100880) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834773) (lf 1004392886252634124) (lf 33538661834773) (lf 33538661834773)) (lf 761883) (lf 3440961)) (node (node (lf 85837127663780156267462668) (lf 8265006119719660945432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911276699) (lf 104463000387596) (lf 105015911276699) (lf 105015911276699)) (lf 15906709733) (lf 3539325))) (node (node (node (lf 13221601413) (lf 918826693899681832) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 9297969747952281223198) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758931077) (lf 12349489202) (lf 13758931077) (lf 13758931077)) (lf 139104664576181)) (node (node (lf 774698310208405636) (lf 837748699420655632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2886000655) (lf 8265069181109560524844) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092016033906830) (lf 8707655929791062081578) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3375377)) (node (node (lf 1237015) (lf 927825091356753944) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 1004393987374891044) (lf 134702591025301) (lf 134702591025301)) (lf 1126021967398912154) (lf 3440975)) (node (node (lf 352291) (lf 1134993975837704220) (lf 352291) (lf 352291)) (node (lf 68723570860085) (lf 801717703512834060) (lf 68723570860085) (lf 68723570860085)) (lf 15638257831) (lf 819744752043212816))) (node (node (node (lf 13356032135) (lf 837768491234181172) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 6641602578033813061672) (lf 129205167022219) (lf 129205167022219)) (node (lf 114362498449544) (lf 15570108476) (lf 114362498449544) (lf 114362498449544)) (lf 2056315)) (node (node (lf 113810124972175) (lf 6346436645261274316816) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477609) (lf 9298023803242437673012) (lf 4362477609) (lf 4362477609)) (node (lf 14027448465) (lf 1071961176730484784) (lf 14027448465) (lf 14027448465)) (lf 3359007)) (node (node (lf 13745439023113) (lf 7527028270378879615000) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 127558315606120) (lf 135802505339063) (lf 135802505339063)) (lf 1826975) (lf 3539297)) (node (node (lf 125906229469349) (lf 1008900880973791260) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 1071961174448783374) (lf 4362592315) (lf 4362592315)) (lf 16846266603) (lf 878301993096364056))) (node (node (node (lf 9731907717) (lf 927848738104918074) (lf 9731907717) (lf 9731907717)) (node (lf 59926403964941) (lf 9297978760649094119464) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 6494019616045590200356) (lf 59928551661581) (lf 59928551661581)) (lf 14020088513050675347516)) (node (node (lf 10035389090457605734408) (lf 6715425569931664982032) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 92487031319405306755432466) (lf 9298167919530025418806) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 680007) (lf 1044939574134423612) (lf 680007) (lf 680007)) (lf 3277107)) (node (node (lf 1269787) (lf 7600869289869380583448) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 6125057697579801018376) (lf 101716973658265) (lf 101716973658265)) (lf 1990887) (lf 3195253)) (node (node (lf 127005875298439) (lf 918836583665713180) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691405495) (lf 96768029491236) (lf 106115691405495) (lf 106115691405495)) (lf 139104127590573) (lf 107213658325020))))))
set_option maxRecDepth 524288 in
private def p26208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a740cdf90f091d1e3d187470a0539fe2948df09cfb18cc32b4e7b863a300a391c7250e4539e63d487418ef21d02738cd1d090e149c33d819c94c30b8c20a46e78a2e1e243668e7085ab298416a8a13138206043738a651cf229ac34e8a6d1c9f0fec7274e79938239de0c085130a8e159c73ac7530f461b7c739c3f71a3d34860568ba294cf18e432b46e79a420f8436f86e70f461d7438d87ab14cd372e1e58dca9cdb144c6fac5470acd299e7368df5082629ac3308a6d1cca0b8c46f43e38cd60fbc70242d59382298416a83e314d61a747318a6d11be198453387a30f4238f2533c69d14da153436987931ce6298c0c283c3033a066c34080ad024a18cc5334e738d921e142af8e4d080236fc09f89570a2e39c669181631cb318cc72c43e38a26151c2b387530f461c0c3d083f90d2a197c3358a63031a3934200813f07560bdc1a942d594c229941f18e6d14d6398c46f82d51cdf104c724871a9cdb0f8c735c5130a8e392c2b34e6985f234b2733c13909e939962a98d5a9cc7153c6ad4e6187fa1a5a72fc0df1a7939763098b3c9cb719846f84e59824a365272bc12b07a2066a72ac5a503cd39362af8e4c9ca7157c2018e5300a606da729c55f080638246dd8e518312007a727c6611c5f38bc68f4e4d8802349a725c7531c931e8c3d086989c8f151c6f64e458cd60f7c7014e439bda050c3af81a70dd31c943744e418aa2139c2b74e3f880a349a71ec3f90d2938ee37183531c731e2c3834e378a8e14546f68e3582c638ce3ab8e318f161b32717cd2f1be1299e7128a669c5b147c2b34e2b86421e8c38183529bd30f8c6f48df49b8f371c3d04e0b9c161b7a714c03b027a00540624e2781be12ea712c55509e9388e21a84f09c43136c23784989c3f167c3024e1d85da30ba70dc0c9033a029c0884e198eba1d6a70bc11d062138566e886ca9b8706040a18dc3034d34d669a81629c27112c2884e11819a06aa707c301074d383618083aa9c171e8c3a94e098abe100c703c159036538162b38e038ea638063d187a10d2937fe3ce875d0db6066a6fec18b01ae06c2385c7250e1537ee3a98df98f461e826fbc3cb1b8937d61f186949be706342af8d270756054c0ac83149be30fec34a4def880a05646934de18336378436d4ded8a2a159a6f5c6951bd31e843d1871b081d379e332814905f20fb41cb870f0f2e1b840d34de5888e118a6f1c7970f2937863ae879d0d01377e0568ddd8be22e8a6edc6611b8a1a546ecc7951baf1e5c3d24dd58d02159c6a3cd470f29374e3ae86e69ba31e5c36a4dcf8cae37363ad875d0f19372e1f08d21081e372636f8dc78f461c6a6e2c6610d01370e0cd8dc18dbe1e8c3694dbf829a349a23cc19108f214fa306c55b0c1936f62ab8a6d079627026ddc18b0365074e01881d29b73155421a84f29b6f145c0b34db588ee34ea6d9c5c90b8e14426d8c5e70c2136be01d80c49b5b1e346d5c75d0da136a604c80be9b4f167c2eb4da58b42175a6d1c59f0c0d36862f180990542099a6bfc5bf1afd367e2e28610818f028c29f40c3818600140634d9d8bc6098a6cbc1c91b2d366e2d6864a9b33177415747178ede1c5a6cbc11d067235926cac54f09e9364e04f82649b2316f422f4d8f83920ccc31583149b1b167c37a4d8b8aee1614303448b8916125429f4d89807604f26c3c5bb0b1d3616225801e8b3715fc2bb85d68863108421841d18376166c19481d09b0717743024d818322063c00f4d7f80b208226bec5850c211aa635480009af7063c1d54d798b561812248c5e90a7d122624884890a7d1bf63c786fc9aef14e424e476b8ae21dac3c787609aeb017c2884d73884210cc31d87290f031dbc3c04d7180b208126b7c201040600342be82688627070c18946f38f1e1bca3b3c1c3008a16c40f546f58b72175a355c6ab0de91ace2b886b30ecd178630185df8bbe178429f4d6d8b1e007c0ff858f003e193c0ad836a9ad718ac32544a18442070c6b581e90ae615d42504d6b80060014102857d04c91bfe2f182648d5b1ab437f46f78f1e1bda6b4c5e30c0d359e2aa849689430814006826489371284297849a9acb18ac18b4783838601142d881e88dd71e0c3754d638bd602941334d618bce0992189c3110626001c2bb81ec8c1b153c2b746098c1215d43064d5f8d7e03ae3d186de81d303a400680ea9abb027c2f182688e3f196c20987890f161c7a6adc55b09d215ba6acc55b0a212e0e10a820d170512f62ae84bc9aaf026414c80be88a311442884d558bd209926a9c3af1aa319dc33a858e9a9f34ac0dc8d4d8316007a6a5c547033215946a4c6d51a8f1e5c3aa4d458be22bfa6a1c469090535063d584a50d6b1ad43a14d3f8b72184269ec55d088e11bc26b84ba897b111c25e4d3b888e156c26e84ba9a7319cc34846158bce09a2309c6150afa184a69bc1671a6b1b7c3d186c89a67061c33581a91a631a54697c6e70eba1eaa696c185077a0e5a1d4c5eb0a7d0e9e1d4853d074d34ae0a98189037117f60ed85d5049117e62fc85fd0b1d34a605680fa9a43060469045fb8bf617fc2c74d27831a06ca692c2f906a5348e28b86569a430f8468fc149034d34762a184d10905346e26a8d198a2a15aa68bc54309a2158e28a85629a2b025c04d853e9a27047418a4d118376074a687c03b0181) (q (ReplayFast.packedGroup 6 0xe2427e86df0f46104a1c4c17307d20b7c1c447078dc61e2c3838e969d7b1b443ae878d0cb52ee637f86be94d30b3c35285531ab623d40b982f505c23af46ad88f50302388c75f8ab301861b4c05684d30f4629a45dc4ebd82e6154c6ad88f50ba218cc32a87850f463af2760c4c10c193afe27a81251c46356c55988f514db152c53647758f121e2c3ba4ebd8c1a29a626084dd14d22ad224dc68b09353aee26784c9156634f455a4eb9864a0c840cd46af80021d443574eb78a8e06047214b8d8c8e2e326b0c1c71ac13ad60a181629d67155c27a473b8256058a38fc19108e614fa381c06902cd1b3628b83e70e3d0b3e36682cf02e628ac16f85531ab60bd4466855b0ade138c51680c3015a2e62361c7250d851bfe3d1873a859f1bfc16787029d5b19cc70643898ba21c7a167c3dd07120b3a70ec033017d0b3e0b982cf1c391bfe38185530ab605cc6df856f07b213041678eac82d3071c37f416182d213f40b047038e0605ca693c3f91d2d1c0e3818eb312da145c2ad8e950f1a1d743688e93027e349a381ceb312da145c1ec8405154a051c0f883570e061e8c3648e929d67154c2ad8dbf0ade3ac61ec84c11d5f0b4c756c5d11d57188c34c8df90ee13aa6294851d03353a9e27e83569d4b02b426380fa9d4700fc05f47778ef21dda750c12b1d3f051c71b4e9d8a2639b43adc75b0eba1e3474a4e9b887213c274ac5d10cb53a4e0b18c91824a04ac54e871b8aae191c27a44138e36104a5c6c5571ccd1d0e0a6855f036205ec0bb80d7025e3a2a390c7090e0e1d743c587430f4e12a4292869a8d9b05cc3668e95171a0f9c5178e6d0eb61d743908e92971b19cc0c683ab03920bdc1ee83e702e63a641c48b8d155225cc28b814706a61c0c3d1871b0f0a1b24209865b043e059a5c6c5131cda1d6c3ae87210f1a104c32d821f042a086c5c68cb31922015410380370ae607a274cc55f1b7d3a5e0f883569d2b0f640b98e490e363a4e16784129d231ea437dc7790df51b363398ab71456144c0c68e9312da391c3a9875b0eae3a443d1875d0f160eac381878d0d9a0bdc32d8e9507ba2a9274ac14706aa085c0b34e938abe151c28985671b7e3a463a987a30f420f6434c4e8d87ea29aa373c5170dcd38fe3d187a11c7d395e3308e569d0b04ec099801e9cd7157c0ac818d0371395e1e886391ba938fe1f986949bdf06141de812b03353786286850b06cd36b62ab869094db02b40cc4a698f421cec531c0cf14bf1a4c29284a8942711bc29f49c18c7a163a4abc6570656058a207c3c7081d237e2a286611c091b7e36f87a1034e1e5629486948dcf058c6d68656882b1b4c0ce43658d020b563ca87971d0905ce4e0836514c610540b982d50d3a29b41e183f318b10b561b28a63082a05cc16a83d90806284c69980cd01aa237c53484e10c190d960b982d507fe10542a78d5b0dce0bbc20e436386c6143c1b246e7882a05cc16a83dd142637844ab81431bde29b42a6818106de1b9c52f878b0dae395a6f0cdef14da153416a83dd142606040b9815106ee05dc09286610272297c1e886391bc1386e36d875d0f3937be0b9869d0829372633286391b8f0efc3404a6b9a62069a20ac9c114d610546db8a629b7b05440bb4db78a26151c2b38a658ea629863d187a1106f19ac34946d58a6214cc1d5441585aa0f7450983fd1cd629aa1eec55f1bdd0f6e1ef8dea82e7299420a895702e627041ee8a130302050c1ed88df07d20b8c322c1a71b92104a1eeca6502e6156c4e082d502b20f7220ac64502e6156c20a856f14ca356c46f82f505c6237c50980cd179e30f425980e88c8b05cc2ad82d502a2270453283dd9c7e298c1db83dd11be10461ef866b05c61a541f2cdc708210f760b983db882a356a0b9c9c114ca29ac73687530eb61e8c3ae86df0e4205cc4ab83db142606040a183e5034d0f6e16a855f02b238fc53183b707b505ce4e08a6b14ca39b43ad875d0e421d543cb86d50ea61e8c36f854705aa20dc0a88db71426060470d8dbd11be3a3453081731d22297c749819d0c8a298c1ee81a901e61042749c2d5106e0edc53186458c8a0c0401b83429d230f1c6244a619cda1d6c3ae872105aa0dcc52f83c714c13a3673687550f2e1b542a3812503360f1c09c8a5e9c3727045328a6d079629ac6db8a131d2639b26dec18114ca36f470d464586020d1c32283429c3739b474982d502a220dc1db83c714c6297c1b9830102e60d1c1a1807b0c8b19140f44dbd94ca151c0928e909b6f2704532855f05aa054471f8a63076e39b43ad875d0e42157c16a81511c7e298c1edc3db081d10562a789c114ca150416a8a6b1cda1d543ad87570f2e1d743c586d50e421b3470d88df1d2a255c7468db71b7a105420780f707b2067429681811425386e4e08a6b14ca39b43ab878b0d9a1d6c3ae87210eaa1e5c36a87530f461b7c2a082d51d2a255c7468db700c636f420a840f05920f642968a130302381e70d81a48a5b14cc2968e069d1b04fc0a18e8d14253a562ab89c114ca29b41e58a6b1cda0b540a88e8d14263a4e3ad875d0e420f942074e9185aa054473687550f2e1b540cd83c714be0dcc747c08902f53a3629682d51c7e39145314e8b80f601bc00f4dd58a2615146ea47058e0a3a263cb870e9d0f1e8c3814e858f0e195a741c157012a) (ReplayFast.packedGroup 6 0x12a42808f358a4e0692799c44709d53cc66fc8e8c9d3317743034aad82b63b3434c8aad07b20fec74c8a2a9e5f10b431984f082b7276435286a10aa6056c47a8eeb1566030c2b780ad1e5b1374795c61317493c460568f109e53033c3a84f2787ea0bd2792c14702c93c8e3178d129e43129473c86929e3f14e424f4f1d819206e278dc4851e331cdc36c4f17801e04f278ac7410dc93c4e02b8e129d47125c04a8ea29e23152c6e887190332149c2414f0f807602fa770c5f91d8711c424b43058c9a0c143184ebd81d63aee6fc8e7f9cfe39ca3d0c5170f4119de0c683011cd60eac1d386771b253a4e3a084a89d1b19843494d31819a0ff469881aa9be337c47408d229c6b3af40af4df7831a06e26b7c0150279346604f8d60909f19ac34b46cd8c661b32239c4730931057e0a3816682b7213c760815e82ab056c0aa449b9c4610d424d4b7987fa3ada55bc143030206924b6c0eb0ea6159a427c96d156e14540af8ebb1d860324515814313b221362a3856703021d4c07581a48f1f06646e081a48ef712ac3b7ce790d2d057e0af84e916f1158e35a877a82bf25b455b8d190ea637e40af814702862a9451583dd106e2ab20afc15f12da2adc68c85151c69057e5bc876f12da2134427815f00c601c403e81071bee2adc28a878e82bf1dbc4b689d902562a742b1815f028e35bc5b94563956e25b44ec85630d4d394e0a9801e9ca3198434a4df7827e050c5158dfd1ca206c26cec1b1031a101a6b9cea90d0132462f8862096f31834648876f01162de2648c96d00c62adc3538c9113b135be1b88aa48ac7158c3ab8e310a2e3a4a357c6af0e91353e17a8d339ba61eac34c4c918ac61d5c71887350ea61bfc28b8c9102c6140432b865b0c66172c7118f0515661e2c55a4b838e6a1e8e28b865a8f2f153433283c30d011e463308ee08f1f1e3c0b345b1808a16c40f6478f9c621d5c2b5478b88d212922b1c5470ac51e2618083628eff0fe434c47798cc239823b7cedd13b100e601a803909e51da6319812509ed1d9602084f682ab055400f476382b2394a2ccc5991ae51d862af8d4e8ebb144c1f1475187ea34ca0e9c59d03a51d3e2a68df68e4b071c6b7442f838e367217fc213170509660e082fe837f06fc12c4421884210ba219c421086507560dd81d4839f06ec0e747118e4a1c42396c75d0e591b6e3ae86da8e9b1e443bf47378ef21cda360c7790d81140e3c585028e6b1e2c3c445db8f2e176a398c7970e611c663cb87348e031e5c38046f98f2e1be2295c7a30a551c363d1870c8d631c64358472b8e321caa397c7510e5d1aee3a886ba8d8f1dbc363474b8f1e1d2a222c78f08891aa63c786a88bb71da42ed45718ec615c23a5c7610ae11d263b285708a571d3429547318e9e14aa281c7490a051cb63a58502888b1cb4222472f8e5e1112358c73108890006358800086b719ac0c38e8c83ef16d40de81f6823f0ccc315811f06b60c52711c5551c453c360a681b29d37155c74d4e418ab639026ddc55f1b75385e0e48e169aff07146bf4d93838e364a6b8c1c51ae135760e38d5c9acb07246b24d55838e355230ac1c70c2907b60e181ec83d7070c0f541e78386079a0f4c1c303d107960e181e4840f07141034209838a0822130c1c704c115be2ad856e840b07141024203838a080a100c1c5040111ee215847a9e17025c68744bb8aba12ea134c1c704d1098e0e3826284cf071c1334265838e099225cc55d097112fe2ae84be862f072418b431983920c6218ac1c906290c460e483109a27072468941b78abe06da0d8c55f036106ce2af81b2836b157c0da4e6b880a39aa6d0c1c71b41358e0e38d6289430a5c2504d2b8abe34aa784c14b02e906e62af81b8889311242884f078a4e129a782c4471e07137c2314ec389923b0c75d4f018a2a059c71985629dff11bc24e4efd9d02195a1b2c5450cc20d9277dc14706ad3a6e3218e9a9bfb157c6fe4ef9880a05641b34ef788ce029c24e4eeb8ab63baa77ac2e10c453bce2a681850786066a778c1811c9d3bbe3ce87398eba1ce2776c0d701b6007a775c55109c615ba774c46508be16842de85d69dcf06047394ee58a1a118a1b2c51306c93b8e1e186651ba93b861fe8a6a9dbf3af40b34edd859e1a8272ac55109b2125a6dfc55b1b7d1e86330854d07a218e41b243db86e604e46de42f58286069a16fc1c31ca90b3e3d082cf02e60bd41ed82de8d9b049427a42df92d60b7c2e886cc85eb1e841ed8ed70f420b3c0b98ab105be154c6ad82f5171a2a6c1e38c309db719c4337858e9db3136c24b4ed79d3a05ca76ac5330a7a1a42769ce3302c11b7639286dc8da31d74368816087b719ac1db83da9da319ac1ed4e018cb638043c24ecf9b9a196a766c66b07de1a526ebce69106e1c3e6eb870e9d97151c335818507ea381670284fd14d539a633583ef1cd12e860568ba09d93145c763c5d114d138fe1698cce94d319ac32d8e3f0f091e861678aad030a05cc5348a2b0ba219ac1fa86950f421e8c3c28a6b09fa196a762c5130cd60fd47024e278abe111c26f8e269d87037c55a4ebf85a207c46094a698abe0b3c556817314d2154c2e8856f0982356c47a82e1106e1e843d187710c4529a66db8ab68dbf02e400f4413815a06721c4c4f11c4610e430342cf859e29a40b983e905be))) (q (q (ReplayFast.packedGroup 6 0xaec6368bd3035612cc3728ae30e823de42348eec8c4b105c010837506f62b2c43688690e9228f41fb873306f60e044c083751596051c28b862502c61b240758e8703560aec1ab462586f60e044c083751596145c175873313da2cdc077814710da21a41058181024e04a468f86e31c6238e4281816706ae0d4c221804d00c60acc0358113022a31b461284630d6e025430a85e7153a1bf41c6862504b11cce17587330e7f022c08a473380420dd41bd8acb10da21a439983d907ee0fac51e8ad51ff23934741872e8e670bac20b8c32804301f401082eb06f60e044c083751596082c39f803d016e00fc55082cd17fe30d42ce84310e66075280ac2bb18351cfe00280030222045439f84df01d91cfe08880c9022a051c28b80df15c63de42348eed0e7e1cd47188163024a10ec7e0ce7d09ed3de62728ae09e4700ec01f84f29ddb13042544749a0061d226a6c3ad1e460e9a3a4ceed0e5f400c0db81b502ae3532363c07d00e2007a331c03d1f8113b604a80e6822f00946f187190a8a17c42678f790a42120421887270e521d2c36386630d06065409684ed022e1cc2290c52108d211ac3a38749009a1cba7bcc485090e11ac7bc8430a027133c26a84c912fa229472f897ea02319ac701500f8a72125a806c18d03693736286846093d7348c6e68e46889f113c06e84ba8e4319cc0c68401036a0eac06480df05ee1c844f5500b9472130c51d472187f213243908352a01314743494fa79d9a1c2c7d350078c721514802cdcf0acd255e2b387570e6a38c44ab50038312054c0d9500186420d4a7ffc7330865379e0c383bf1bcd3ff63848dd303593fee20081b49ff3054c7264ff782863e0a7fac4b309d53fce23484a89fbb18cc3734fd99fb23f7479c4ff18ce60eaa7f7c18f06293fb60a38143146538ae71586c88c5f18bc18a4e5382ae394a7f5c18105e93fa62f886829fcf17c433286829fcb19847f1c6571fc31e147efcdf90d253f660a48fd89fbb374c3844dd58c7219941df8dd49fb30fb46924d35829234d468f42d58c720b527e9cfd31fb63f6465e828d175d3f6e136828305022eca7ecc27504ee2eda7e9cfd3190e2ea413d8c7e9fa73f4c5d3828719013f5e1368285050233127eac27504f233627e9c27104de2eaa7e8c0411f9f16bc0f64fcd87f20ff41f98a409f97050c69a82f49d033a0432d4fa39f46196a7e4ce390f4e3b327e3c51d0acd3f1634c8dfb0ac93f0e2de85bb0a213ed638c8484981f3ecc6074e039c0615927d9cfb306423ed27e0c5ab054e07b27dfc55f0815311e0a38162981f31946078c469f7b105c62c4df18cc218e46f84efd8c72198477e86949f77195c7dccdcd0ac935561d58d55074d3ede0028264981f0c746074fb5865230027d9cc41064630127d8c2a102d13ebe28f851d14d53eb617282b09f5709742c7470b8e161eb27d4c1470dcd3e9e1f78d249f4b348c7d1ce811d990b5616a8dc88e0b051c17c83ef1cd21c141a94fa19dfa3b325c7c1850a9a0f0c0ce4b6b971e2dac07b8bce9f3f13542b44f9d8a26352a7cdc5471f33144c7af4f97811a0de47ab4f9587fe0c0436a4f939d8a25aa7c8c06902c13e3e26880ad1a953cfe79f84aa9f1b16fc1044791828606043c84d4f87fa353a7c5c7971bc61b827c4c0cd0ea13e1e7738dd30f560fec34c4f859bc61a027c1c12b1c6d3e0639580009eff00f405f4f7d85b2188a7bdc09f003d1ace3598065000119de20186769ef31d2c3934d798bc635e27bbcd491c8d3dd63198f738e6a348a7b8c09904c93dbe75e87529edb3a1c3644f6b885614fa7b4c75f1ecf1b0c07e4e1187fa38427b1c1430cc234c279ac2d9019a03f2793c6611c793ab61fb8e109cff0fb40c3875301d6347a6e3c5eb04c9350e2f580a504c935061f881a895731c2471c8dd3156b1e9c73f4ab3831a3ab2556c5ab154b00f40f64a9d8ba617542c74a2b8cca371a4ecc0cf1e6a12a247ac7571c621d4c743814702c6059c0928063068e093c17b81ef06a91e3e0c38f268e671cac37842cf831603840d8415b82b61a9454e89d9059e3d8c559860d0982137455a84690e660de447a8aa509f63504556473382b61ccc4ec8a9d059e02347b18ab30a960494352854f0f1e28aa47acf631566056c4ec86a50a9e356c47a80ad0c1a137455a8a9d059e152c2608379154a2ab43d287a70e321cd46a18f2f0cad2a760ad873313b204e454e8ab907a23d8c55985f10c1231827b2c3d9036d3b760c081a68e67056c352854f1dba3d8c4ec82cf1566152c279842d0c1a13046ad84dd08b223d455a817d015a350c1bc8733154a37e45564edd8d4a3d8c76e89d9153a2ae41e88ab30a9e356c47a80c30c1202b42f88bc68f1f06040ad86a50ade02346ad84dd02f623d455a813f015a033c3c747398e721eaa76ec15b13b23b741bf808d02f93d8e77586a49e771b4c07586ff1e7606927b0c57f0c951c461cb87110f3d3d7e6a485669ebb025405f4f5b98ae0ca46014f59888e12e27abc15102f519762e8865c9ae737446f18d729eab14942424f538e6a194a7a8ce190ad13d3e28781769e9b037400f4f4b81be044a7a4ce0b0ac93d1e043817c8ed71dac2fb4f45810e05ea7a1c30d0c613d06287817a9e7f1d043ac4a2b94563cf60a6817a9e7714042534f3987da061c68f4f378956) (ReplayFast.packedGroup 6 0x18cc70c8090822f155c801818d0ce60eac1d68e4d036a363c04f815709ea13c4021801e81c3144c2b340918122150c711897c8123404c2b240658952146c2b24025890e109c070842100021454069837b06ea00944d888071012201445d89e3028e14643a987550eae070421d8e870e6a38c436689e91a46196c0af81630a66155c033806513de18d408b835506ae04641ec812d200606d40d986c500ae1aa4048801e890f038421080010a2a0dec1ba89e3028e14643ab87351c62348c3b48162856b150c2b2424b8d0e14fa0a0c543099e1592070c42100020dec1ba8025028223fc0a389eb1c6e18cc09284f708420004012837b06ea050447f81471c6e04944f58e470eae18cc06988cf1c4a1b34299843b1c8e1d5c718851502be018c39a865b0b961ef43dd841720061cbc0d9850d02ae118c00f80e109d5060e07180e1003d050621080010282051c71b812501a60dec4f586330496060c27b424b93d6391c0a38e37024a1d5438c8dd103821adc51c855709a21ae451f4183884200040a089eb0c66051c71b81250a2a391c3ab8e3102ce0dec71281830156065405680f7153e0b946184183884200040a089eb0c66051c71b8125090e13d42998e2502a6055c28a8e470eae38c40b384270e6a196c2e58063004a105c20d81b50496060c5cf8b990876007c04f82b5172d060e01f8182890f10840008141028e27ac3198e37024a13d429984170365060e04a80c082c3106c61841418842000472387570e6a1d5438c8dd10a8e14541bd837510ae216426a8161158e02b40a08125030610b468e84870a4e104c32b86330cf63acc56641838a8e391c3aa875710ae21640b08ac70282049472387570e6a14547e04141815a37440a08f1082c3391c3ab87350a2a195c0a2c6331c450506718872d03322e0c0b08141028a060c2c980670b651c8604c80c08d7302b42a3863309ee10b473841178b2216d408b46b7828e07043668a390eae345a2d9cf810861146628a8e470ace150c0e089e8849707140e1824a88db010427c44458082011427944239d9e15920dec57b0012163409e864b09e9009621080010a2a034c1bd8375004a28cc4f18e470ea61d5c6fc87350cae18cc0de813f1c6e049427a85571d1a2b320dece4d009b20dc5614025828e1084000851501a60dec10581bd004a057c71887571c8e01320dec1470a2a1cb471b8e31009b06f44d84025828e03bc28a8025136206f439a865b004a145402685190ace1d4c6fc8ac8837b1e9c3ab8ecd0ace27942a2872113dd01364028809028e145439a85030cae16cc2c881c10d9a27a42a085570ace27bc3a987550c6a045a012c025028e14542a389eb1c8e049c3a987550eae3a1c6fc8735037a196c2c88ac90a06108c2d9804d00d61adc35c84450d521d340c1846d0e623a34333863a9593148c71e496d8292144c1fd8faf034f3dbc2b340d386ea0dec0d18381034e25dc7f6841b08420004289820b15922b1c2a1896d01a52b266dc81251c6e278a069c1a31fda144c2a184cf0ace3c043ab8e310e5a00940d18fed13c6060409381a5019a0124064806310b2215c47f806b0226137c35b8ac901a61aa2366c7351c621b320e0ce231b7218cc0928fa8837b06f40e08354966f1ddc31041a78836105c210800107ee05242898c33166e069c28f85671d761d4a59bc5130dc603ac39a87530cb6186c2b5486b9f6a1d52433c3d303391cb628b816288430dd41bd83810d3a1cb4210860d09ba153c77589ef1e4e1e9c39a8e3110d6219c4bf486b8a9e3c9c3d38e310e6a1ac44be8867828e1b3628b86cd1a451ac62a486b08e5b2b3439c8ac90e5a1524378473989ba1832210c60d0d3a0dec1ba8421159a153439684dd15911cb635886f19dd62b1a210c54f0d3a0dec21086f11ab6242a378c37b0c1a1084378872c8e671364483472d9dd613a448246f18c1a153435884dd0de11b3636681628de30dec2a784211ab6241a358c6610be2153c30684c108d23a343d287191bc61204797867c8b5b11a424287390d2507d62a780790c56344c0fa44218836105c16c83f9186508be2d3864a8453153c027c4f1009e13d20fac64b0b5a13ca03cc4f509e20474027c0430279008629885330759000620b804f06f60084484838113020dd4565851710da21a400080790e5e2f4c0db843b010a37345bb824301ea30ca03cc37b070226041ba8acb0a2e00840278001200621b443481f516ee0904117808500f230cc60c801f0566027c61241f5809e0dec010890903ea306411486b083eb0dec1c0898100422424032806706ea2b2c28b804f0002400c59b814710d607d4378847d1b7210d4092813d18ce058c001800508421b2407387270e8e128c22246f193da242457080ad173e030c17286b185b230ca000cb371212051c4358867147a03347568bd30dc603a47188e390a06128c0b1816706ae0d4c02881250232019c0fa8db9088a1ac43628001025a024405480e5173e189600180c0846336cc10441d59b7213aa027c37b06ea0fe4565402186ea0dec565886d10d2008420b804f07ee1d2451e404f882e189401082eb06f60e044c083751596051c28b886b10da21a4105874918662cdc51e873306ae30643848223046208bc6e9872d180e31ac5bb81ab009e009c2ca81d50b66035435886f08e67)) (q (ReplayFast.packedGroup 6 0x429e0a186e6a14b033c25350a3a13208ba850c053011d427e2d782a31dbd427648482e114e5420e124908304a1426e16c88b0a10f18ac84350998aee1614301509785b230ba252c4690986129434c46d18da21e327a6c5ab03d9037606e811281b303647a6469587fa1a5284ac25b07593dce1fe8efc8f3316bc0f545b79b563ad22b8cf730f3109661a9835704b216dc2b84ab58dc62ad2849c7351c72348c1a9863305ee0d1a848c6e31c62414a847c55d088e1442846c40b0839422e1f98e02a1130fd442750058a264012799c4611e66119223bc44708ed421e2d7864aa10b111c25f508380aa0822840c001049d059e28b81670cb6018c2e5824ea0ff09541cc507d87121a4234acb470d2941ee6898f270aee16143038690a0f338cc6f65077807205d2768c3b31da139be0a1835a85af0b5c1f38e6e9bcb13746f24f558d0614747aa50758c9e11346ac467f8c7217c433f50738d2e14a417a479581d637e43ca81a89633145c58c5071989631241c88c20a0df322c7ea8cbea0db099c2ba81eca0d710a428850698bea1882833c0b1016e007a784c1311e1141966d3859f1695418e18390618296048a030c14f00c1417e2258060a07b0224821903c870705d40bb808d07051ab63d28e89072d158e7f985630c4515c635685709cf31a6473c8ff2a0bb0544043837902f5416e0a7807702e941663358f208e8f13742b745239bf21d1c2918696a0af13842b74fb9838a3ee25afc1c516bd41562a381a69fcf15247f344138a96104a39dc1470e75414e28b87028cbb145c32e4e358a2e38d281ac5e3206940ce1bd90329f470e047d14fd584da3f520afc51702bd2e1604c8b849567027c13041d3880a2aca0ddc1bb03a541460a68e4c9fa30d047e8504f8cd60f7c34b503b86ee36f2817c3971d121e9481d41df8602077c0ee902ea09b06342af86730ab214fa825c18d03613a2e0a6817b1bfa3a2a824c4df1911411e7ef8752a08b09941d650438b0215e42eb45ad898a16b2820c7a51bc6371272ac4270856395281fc54f09e131ee21384290b0215e4274845d08be022c2eb4b9f884e162c2bc84f309e204e4325416b82d614425c5c08d20792e1e30884be8a33150c5cf424b884e10ac2ab824b09e10bfe28c8b8b05fe31ec10c8b86a07b109c2148460a0770fd434a503983961d341478c66a06f0e8429f4e719ce20aaa654c6730a7d322621384290112117a5c5c519171632241078ca8a03308e480c50358536181a819c1d705ca094264acce5192a0c74679503183da0b940f5502f86c607e40fd8d811aa20eaa816c1d7068911de06c8477097532462698c90a057153c2795029815602b45164685800604f233fc67f0a3a1a12810c0d5019a23e280fc55d0ab6157c51780d5157d3e8e2848f449c87391c702cdfb1d992d6e0c08e0496b315a470581a8968f14742948e429683145c7d14b2d965a2d6a599d02116660a041478b5896672d041448b46963b2ccc59a8287163903fe03180fe9693000c00280ec96532ca41468b48967709841318005203d2cbe59a8b3b051e2cba813c265075d3ec604c8fb0a04b2ccc59a8281165d408e00480c4a0432d8c5ab8285168922b601e88aca03f15d40f44b31965e2ccc1368b30a033169476fc03d03d12d562df8202967f189c12c4b1f967e2c8c5928281163d2cfe59f8b41050e2d125a6c00d04c92cfe141828d16ad1bbe0c382f4846708cc59f46bb8d761bba5a5c57d0c0d2d0e5aa8b4d041a2d0a59fc5bf00aa081a58cc1431dbd2c5e2e28202962b0164100421384262d2c58c820f1681084e58b820d04262c5258bcb1704322cfa706c5370a6a38325afc5bf1f712c6e5af8b4316aa082c1068219169a406458d501d80aa081280dc0550401406602a85bf0409405e06a8a94a0270dec20e4fed8abe3f061fe83f9142d3ee610280130b1d3ed602a85c5040939762ae8e5c96a7156c3524b2d96a60adc5964faf813e18527d4c1810a8e06627c0c5130ad53de62ae8612839f17146b8402b8056073a7bbc55d0abe027c02c80ec96bf2d7c5aa821b168538fe2e88e3e9edf0fcc1fe8a289e93178c14d8d929e5f13242544f278c560c52776c11b013a007a75dc159080606da252c7a90f561d0470c84a51d5b13ec2b2407b80f604dc0ba4e83976e321c1488cd89ce3098c1348099056138f62f185ab053e181a68ecc75187a18646394b85853a00f40624b8183e20fe46594b7f8a3a3f8a59bc5130ad62cdc3ac45198a32086c10a821f16fd146628c821d04222e1228cc519170131de00a831486330d2c08e83188e9b31dc3a68bb304f22eaa3a6c27f0e9931de5e38c9b04ee3312633cc6704f60a346414c67976a09d45d64b9f8a26133c7dd4ac98032002c0624ac783e205ca456c5ab03d12026361875e8cb3144c7dc8658900b174453747d9815a03fa3ebc5af03cd1da65cb827517251d361488c808d8b00f40f246b980020e1a35bcf4903491aa668a8f0e8b7735240ce45b38bce098a28cc21718ed121e28985d11d9e159a210cf771bdd0d560f88c14848b345479180be834316ac0f341978a9602bc0cf412d832e147c0d041178b761942069c6391331024626a84cf1159009622e824508bd000620b842100020dec1c080250a26034c4a4837512ee1f643eb869f022e25e47668fa10f56) (ReplayFast.packedGroup 6 0x37e452f4e838da61e4c7798e590f2d324e0f882c6990b0cf43cc4215990a324c10a8c78975b2eb4741828105062f1a741cbad17760a347414bad851e0a441428bb697532eb48c68ba905263a0a8c6c28923192eb66458bad050e326a8d0c5e904c53a962a184d10ad10f9682783b707c92ee623484c701a212a45dc8ea4a33f046c09e519d87ce1a626cec14d1b3a3d4282bc08d1bc91ae635c83848a1b037c82b852f0a6612ec28681b0895b0ddc74741ab835606a428085270a521dbc256474588d2131c0c087449ea305340db4cbb87f207c465d4e8b9ea21dfa3a1c74303123a2a8cdc5e31b25466679c8e0b22351d762a3875ca32f05ec20e8055045608128cac15106ee05ec0418762a173030c6904f078dfe03ac4ec40658dca01943a084fb095515ae2658f070ea615aa7f9c4c51fe541860c790608bd717ac85c49578a2a255a5bfc51316fd077e0e181de837b006c0de4df395a637ca8c9c7950ea5463e6fc9088a14b0ff47254f158b8a36c22b5c0cf0996463c2b5851f0a3613ec0d48f152149464604f911e8e8b033c3a284a8a31f132c2b48f070ea542b615690ad055146361458baa96cb1d4c2b44b2996522d928c5cfd11e9a1a4221ecfcf087a07b28c4c42b084e127a8c3c6610d050bd63648e3101d61d5c17a518587fa38b25a3ce191ba60bd66f6851f05e929ae28a814307f6069c5a3851f14d5460e2f986829ea33d443d54f078dfe03ac06781ab035214047834fc78a263f1a716cb470286144c71d8e2ca3031704328447789be11da8bfc2d101f945f626a856a81ff029c07f5061861641828bdcb8d124d05e603b8178a2f3180434843658a26151431c895706c9284e2ae8a12887f10fc279492d81aa24b28bbc46f115d45d66dc8e23024a3f728b9c96d114d11c6238826493b3033c4ec517183b20ac28b7c2dd20d127664ec8501095535060c38d40a2db11bc26b8f5880cb1b9407587410ea601926a0c0cd1a8116de28985b6a2b70c2c0914e759cea15927d4d15b0f493d7e2a38f5f1f5111362268510a2d73f0c2eb51698086117a252c5430949459e56d83bd16054596053812ca277180405d913a8013002400d813ca2c706046a74ab58d9a2ad28b0cd150189457e092871aa2bb37446f74ee181160b9c88b4a9d8ab213940458e23086a18f423285d31dc22a728adce89073145663508e650d49455e13c8c22a2ab102462c507b823a41ea7e3c7851f8e1e328a9c96d127141e67e58eb50a3e41e28a8c5610d49448e2ac80bb0c02448a8a7c04103c9418e2fc86909bd737e41f48698825f04bc831471d826e011a1e3c3c7081e37ac38e914d9ba23aa28a5c18102563f2a7a1c63d1e853f1e6fc8e191f8d45261738112a28f032469e4ad38392071c1d34ad195a234f4569511789ca445a8a2c6471b59450e2898e752225113e2278d80a2830ff40d4467fa20e1e1c6f1867ea27f029c0cf513d9e12007a74bc14907ee3a5a2d3c5a90b4e13c2703c1810f0a1e1c0758dd11c0d1c1e0a483f70e0e39ca3a2c7450dd2069289dc1d705ce0ac21aad0c506a944e66dc833f1c4544de70d8682a26b44d43c64f539ea61e9a89ace19223544ce3b3849e9a6f050c69b81a4a26307346474f859cb63e143d2512f8c820c12896c2eb083944ae174841ca253050c0a4898e9f8f3f1c34b5063831e418a893c5d114fd19161288247029e3e321f0c3e1029219126afcd5f035140be0c3902ea24b15e400f443d887a13e2891c46f09b61272890c0ab0339447e02c80e4a23b3c8c0604047887600e47918445008d3d562f8854d015a134c0ce86d90dba1cdc3cf8f5489073c642414e2d8ea638b4535511b8a26444a88cce23086a02242728ee8a22f02ec08a51158aa213642b751138a8a159a888c5451f77144c7dd510f878e2812886c4fd0cad366e2798d9b09e93cee06784691e76067278dc0ad1e36104a224c64f0891442e39a8ab48f2b03341fe8794a21300e40bc437982a202341bc8178858b3a4416251078ba21952882c5eb08f536162148d84a2071afc07e5101824a40aa87fc5290d2543f62e5824c9abf357c07d44ff89fe1cc2839c0c91a7501c61b881d705ce01c22ffc6430bfe1a4271dc0eb1bf241ca69ac1431a6a347c18f8e3aa1f7137c25e50f984a60aa287bc4c501aa06b478a8ff28eeb19543ba861c8a5711a437f852b21eb13fc3c550f3822a12cc08850f1807a1e627b0c5731ec128ae3888a2aa1df15e42c5864a840f36cc10350ed8a22426432890a98ae642a2875c5810b1619448354d7f848e35fc12850e98b0208125c3c5810852161c2158b86a1cf15ec2c185d6a1cb014c07250e386d60d8c3268316a1c3174433583f51c01437e71a8aeca1bb01040f54ab995720fec1a94b1980d22c6286dc08b049d3d360208f4ca1b3075c1a5431986320d1286bc09501c943562e88c50a1a7047418b50d19cde2602867c64f0c9a17ea866ce810d2d432e2bd85890c0d43267e18da69d03174474050c7828634c2862c2012187080c02e8db2a18319cc20b83aaa17f0ff473c50bd8f0a42ee6fc877ea1730294134407180e207e412350b787ea0fec57650b58832312a71ac0690ba238d2859c1d71f5916de2e8865b0b6e1e32858c11d06620c52857c11d075512c6258853ea15b16ac0f550ab8bc6180a854c57d0c05)))) (q (q (ReplayFast.packedGroup 6 0xd9c32791969713145c7004b679bb23f9a59ccfdf0f252cb66a382b48e9b16e43a686108d5b19ac1f782f90d5a3b32589ceeb0d3d2b8e0c283c120fd291e33283c3030a0e5a51dd0bb0ea5237e28988de94570f2c3308de893ef27dc7a84a0d9d521a4a02fc05f040927de83b81b28e231994388868090d7199417c83bf1455210652f8752907f053c03b817a816b02d405e801e894331242508c2f04de0a24143883e89431284601828f04ea0a3441fcc5318423ec45cd44a1907e2e6c13d82931842314c7a48bd1094242d241fc03d107e07a411082eb182a3d746ab8bd1057e308241fc5750b56314c13e829318423dc45cd44a185820b0c61084a1182920e62b985750c2120566248be90656315a3bac26b0c0d1d6e2df8da48e9b15d42eb4395967214421c7c6d918b20e3c1ca8c2285db09ac17646d9871e0e4c61241bf8bb206fa35acc3d202a2f5233fc67f17ce2f841068be28cff19fc6028195172519fe33f8195173208345ca467f9862083460b408f801a001404746598e9a319c149827d174d15ee6c2801f00ee117a286c40302b23c341bb907689c3138428644738112155421a8db909ca1c7422f81311b0a02cc239450982fa116430644fb8672344a261c00f002a039a125c0050495129e2628e7888c3046c0c94439a152369a125c09f2159044e72582b4820b288c2f88a1c81bb158434f406181120ba403081131cc603740824113838607141c08246820b070c0e285830af621142eb82fe81bb01840e181c50b0615ec0e4808905d2445c06e837d0702175c78282ff108220e441f84c50a863ecc7dd40dd838607142c1857b039205ec0be82470272175c6e682ff09de303c41c40619cc6022478482e9222e0184644903d209213047d1838102f605f479e813f024a1a7c21380190aae107427883d904961a2c0bf819307420ab405380dd1f3a225444b90f7106503763fc881521ee205a030c0891e120ba428480b70162419c6c2905b029e04e4747838106ee11840308e9b0aae468c27781130542041402c80dc820b053c74783770702416c09c80891e12417c864810508c6369c6c6857f1f860c5429b8fed21823efc5b3411385561a4469c867104d103768628b171659018604482e91e121424833814f1d1e0e0482d8139024a029c731911700c2044c21c877505d2022488b8f090a12029c833905b024a04e40a78e8f07020ddc06e8061022610e473181810cb213ec26186d90cfe1ad41e88ae314e6129c57046b581120ba488b8e631e121424053906720b6049409c814f1d1e0e041bb80dd00c2044c21c81810986196427d8b1315322c44253c4691d2e035438486b5094d1b662a5854d162119fe04482e9222e398c28480a71e12419c82d81250272053c747837701ba044c1c0806108720604261819f0da603ac743867e89872bfc5658af70a9a130c1e88a0c8cff05241fb81ad1d2e405a32cc2e90112445c28480a71e12419c82d81250272053c74780610702044c21c814f1d1e0ddc82d81391cc6022417491170cb22bdc5708b11029218e41e8854d1c0e195a32cc18101120ba406e814f1d1e0ddc82d8125014e398c2a581990da61b6407587371ce6130e57d84691a8a121221cc513222206046a5411380c202241748f090a12419c06e905b027202dc0588d85029e3a3c1c0846106ee04940538e63222e1304089846308be032402c85cb087219642898f5f0cfe196c3c28e870eb6130c74b89ca8eb73a5c4e6467f93ee130c4fa46598cb22bfc54c8a1107ee3a5c0a481811ff9196632c8a7d14e6273c0a483f7030215341e881ad1b82067a32cc21322d5018604482e91e12142483380dd20b604e405b80b11b0a053c747838108c20ddc0538e63222e018432c84c10226117c02c84ef0cfe292451e8a5d144207c431c8cab18fa08645c4467fa01619fc31c886b09862874522875b137121ae4dd8a47143e1d6e1e881f1197119fe52d84c314b11966044865901bb137c06e46598cb2295c4de8a3d14ba28841e8867e8cb319642a185470a8a283a32cc75b1472287432c8a588eb71d6c43584691476287c32cc6390ba219623adc5130eb6288a506cf19033d01862af80db218a0182230c76703d61694230467f8c7219fa3baca1113da28343ba89cea223144c8888a0f13a21d6e3ad82b4a223144c2a291110aca18e43ab89c3217f1cd474a47758c7217c42e887748d6f060428985470d6d1426284808905d20454274869e9abb18e488844238a26108a5acc18116b1142604482e9022a137c27484c10222445c74d85570e3a35740bd817d1e7a1074284814f02a203b477680a11952102a6aecb8d01923c241c0837703d60ac41548d5d013e414400f814f00b2432485f91a514422a4c54a83fb1cf146968d28a1d143e0fe473c51a58a260fec82a89cd1cf2272a85fca7914f642fc50b50c98426432417f51a38112117c23081050bae16fc030486b8be221ac2b4518d9d4a449640480faa0ef05ec0bb8053006a3bb2686c1c3224a07aa67ac3c31fcd339e30883f31a192eb609b907697530d0486e40498092008c078806a81ef03dc5ba4641975a2ea20efc3ff03be0c041d3836306860d140fd81f91d0a1924320825f0b1d077e1ff81de8bd317a41334c9799ce33d418e8c96995b07c417c8cac9c8b39147c04a5f8dfe) (q (ReplayFast.packedGroup 6 0x35e25589d70ce60634200900d075a032406f80d71b8e2774253904d13b512ae41b87a90f561d0470c880113aa3aec6a280c913ba132479784ab0a363ab2400c8f7126a05346fe807b11ee24d441b87a71c7220044018e531556274c17c8e8f07022b1c1a84aab86fa3a3a47bc8370f4e38e439a88f7028e349c0b980010f46172c1ab8aa783de32c254fc3ef11ef23dc76644a587f21292387c4d30e1d28c66fc919c945b140439643058c7e0c124f0c66b205d25be6978f0891fb0fcc63648f78e16051c69248cd819e1a7a34dc69b1d49214e09c84f690a30ddc7ab476b86022e543c446cd82921b323a2c14315691b36066884c8c2f130479a45ad8c42199c334876a819f1b34775896f0d3a398c30480cf13b6278445c85f109a631c42b685ac819f23dc7758e6301861a740678a2d029a414430b874510a6214455e8aaf232a2a9c79883ef0da60ec47798a9f024a0df40bb4745894602b479546179dd61a743048617015a2e8c3a284dd0be223323a2c5f11581185e77587391575033e7758e6301861a743a2837702a23e5c0bd817300c6033c39c88fc819f033c17084cd0c2d23f63048a3115751d167758ddd15562af446681490e8a3b4a466c8fd119a2af2518ca3115812ce62f886611672461a47cc4ff0d2523de39c869d1dd6398c47b88fd0d6223e24bac7931fcd13fe82c84ff0f491b36366896f85ae056a466c4d317411b9600081728d9b2334372869d0d9a25bc4ba8d5b09d213842998ac11c121314555861307f233ec20b8d0a92eb1a7477580c311fa02b42698f2d174125be46686cd0d3a3bac3048e630be23bac0618d210a9e1ac43a388f88d9b23343728eeb12de3bac34e8abd1d1a1a747758abd0f4e37e42a78e830d9a2aba466ceeb13b61a744f0854f0b5b17c433085490e8e15bc6ad89dd098222e474684690b5a2f843d480f31d251b9646689af1dd6276c3728e6311711b96775869d13c2182426985f118e213744ee80cf1d1a1b943d487411e6d233634e8eeb119a25d44b78e631942228a466cf0722c6398c4664f078d3a3bac7838a2c9bbb06047278aa719431824518c5f1194128b607780c3146240a451686091bb93c1e077854f0e8e184c81080e917a91b36726813f0d993b4e26e8ac09cd311147e74d49838a070c1244ca181de42e2387c181019a328234dcd4908250ec63358e690e1e1a6a1d4c3a9076113ee31584fa9cf7051c6934e7596e6406c60a4d5f987e39ec62443178afe193c18b8366996b151c0c08e7499630bac86d4ca185b202b46af4c5b996a086c6514c2d89ca12721c9c1f107d632841c98cb68e5307c43944c278a2a1cea5f2c5150e07051c381478184062c54100858100061cba394c3eb19611bf61fe81188c2f3c1c881448d8fae01140f242798a963b4a08cc1811f9500be01786fd04f100be37e8119189a1bf40178273185e09ac13f8617189e12345cd461784d61e0c11c861718a11236087848c8dfb0464017827304fa42542f6826b215a316c61882350f05123624680c2823300bc139827d212a17b48568c31023208d462441198bda42548568b97007a00bc13e82731862165c13581e5213e0c6c632872917d631241978c41185a1c9c37e825502311ca613e826b007a079419d8c48805f42542f6826b17fa1e046138c21172e308c01e8289183a08d401781e506762f92017c02f0e5130b601784308f03308484a8bfd04d61e0c11a904a8e531e0c6138597007a427c0f28c2d063610c43948781184619ec31d862718420cbc60f504b983a0a246114b3f821e0bc208cc119167d09e6601827918412e5e8258b9d172e09f45d150ad97fa302c13e8c04a0ff41fc84ac28f22ad41fe614827518c109061208171071509de13b8bfd051a308a13bc27b04ee301282dc33d046a0682825d04b185209ec630504b852609fc611500b9ffa402c80b8287209309c46115017973a09bc5cb501584d61822805cffd183a2e6413d8c309ffb09ac0614599805e189c19285989cc309fc60e437f829a0dfa531c1470d9916ee2a38185078202ac2dd85688dcb1ba43d686e50e82298a359cf091a5e3982033c0670d6511b60929164808b01142364fed9ca6144279ac7950d7e3cd2337c0130032039a182c66f06093f7e53280e09fab0fa475b4e4b9c96391a777ceef0d053ece09d80469f4700340604f53885a3c427a4c53d03613cee2ab853e9e3310343524f09819a4502571c66b106e0fcc3d28e8915c53bd689285689da7060405684c71e75219e05588669d530fcc77e44b38966184a6f2cde50c25381e1f983fd143135ae2d783a7066e35aa4fbc14d13ed2ea62d78ba888ab144422a817a9bd307240e283629bb3271c1fe83f9135a0f744e24dcd8b3e180a6e0c555086a125a1bfc37f1b4f02340bd4d859da6159a6abcd630bc6031c1334d4b8ba23bd26a3ce2309d50f860c083e09a13025c0604d078142039a65ecb9901e22dc2258c1af09612c662e88b189937341468386171a1132066408fd71faa32f2640cc87193609cc6404d4581be3aea671c08d1e7932367a9908886530ca46464cb98642325a655cc8f0646338a16fc23905bd322608e8d1307fe0c5a03bc077010631f600f8d812129319e2668f06984b15643008d3897c705348254be18cc232447ef8770974f15341e99182972b) (ReplayFast.packedGroup 6 0x3f921afc497081e0d7c1ef852b10ee1524083866f092d152644d881914562242295c3dd092d0d7e24b818d0032004c63d835f092e063440d86a086bf039c7fd433fa0560cfc81f4107892e041c0a6855f07ba43aa083c49707be075444181d50a5621ec08385530aa2152443e410783aa161c2c0860f029a157c835858b0ca2109c2b781070cfa40aa083c14d0abe41ac00c8013036606c41af80e7020e3cf233ecd5b1dd61f1478587eb17490f7e24b855f03aa0f1c2c585810a2619f44169051029a41ac40885470ca2100c1ef81b70f8a032426588410ac90d06278834109e520b6416866f881e20d4200818d084e161c00e801907ba4034337887310fe13cc01086d504ca363c895487f86720cfc8958d5490e7109c2c3801909ee13c401086d504ca0cc48954835884e002c00e813d21de13da416c1d50fce104444388111c8e1a8e79887528cfb125c35181d510f619f440846a38ac2103c351467d9cda28c43a944978ff2125c33e869e8f730e047a2467d88220f1c24b88330992151c21185cb0ba22e2c4104497892e0b5c4154497905a1fe42a685870b02183c3dc8427207e18cc2a7842b0cc23a343d28de30cfa17b42718496905b1a7441a47b9905a1fe4005801918f61ee406080ad1749219606a8bd49037156c215855319511fd60178c3a8fd72044056887c8a93221c408854907962ce2340ca5f16c912660c68ffa83ab0f1c0ea84c914c211763a98f8085c7109c214845d08be023482141d583aa0b8c29584990a2e109c81f86330cd63f8a295c69d1bf9126621387d1205640fc4478185024a18cc3fa87970a9a0f0c6ff41d59032126444d83c30a9a19940ea8185078e219444a84c50a5625d224cc1d51032109c33586930f4e2e342ab873509e221b43198dd7220e21dc7cb884883ab10441e387eb1032109c215889b0aaa206c340879d0db62e3c77980a7024a075424c468190320f0c2a686650d0221cc3198d469037109c21585870af2139424b8499017618123f5c819030a22543e5c469098a152c33588f88823155c213800b003a21fc27943e58cd6422a1efd05d20790b8e3f588990f96109c17188190f6640fc20883b30772202c323881a85c71f2c17186a7084e162c2bc902b207e192c19f889685c71f2c213855709e2191c1ef8ed107ca0b8c3de48998f960f1c2648e4490ff21fc2784897876e3122447c42700160074815903f10ff191c09e48738a9a1994213842b0d0617b46b348658aaa2e7a431c66b0a26422a417c14d21d5205e8158fd1207d1f2e3e587c90fd731ec35247cb878e133433586930f5638643e58f8111211f2e1e3866b0d261e942c385810c1e03bc0058019102606143e5888b018211a4056854b164e1cc23e5c427001610ac00c855109c61a8424c84970c0202fa391c3bd10c51b6607381b08cb303448bf43e998b21b6462143e1a0721962194cc97065232aa1e3c3e107d21e141e387eb084e145c32b8633207d0fa61f087231132154c690888f1bf20fa44178deb0e9f19cc69443e981d60f1c3f58d21111e050c1f48edd102d1c8e21383e1207e18cc1e387eb1a42223c40b85710e9d0f86690888f07c222641e387eb112e145488987531bf219841f3869687c30f1c3f58d21111e225c40b8e471faa1d4c4178df907c221fc207c6730aae34a21f0cd21209e223a1e3c817078e21cc207882f1a42223c8ac83e105c61f2a1e3c817078e0f6c43243c79a42223c207882f07d2371c44b842722020f1a207ce8f10e6348444783dd10fe413c3d6872307be0f6c40b840f10c93a3e6e388970ab605341a690ea9b8f348444788171cda1d4c6fc8dc71bd7413c43f4dc7902e39b43ab87350a26109c6f5889914ce21946e386569bd7348444788171cda1d4c33985571a5237ac4174d298abe06347b54d219a4222642ab8d211132109c34e88970a26205c6fa87570e6a39f42784d219a421d5c71887351d1e18cc31c8865084e214c3f58d2909ee13c40928f950e5a051c4394d21902e348473688969d1f348444b85130cad348640b8e8f0fd634a4690887307ba1e444174d219d1e1fac6908427028e3f7481f4e8f8cf237f62a78b9e9bbb0df455ec14d157934a643f8d29112e36dc40b4dc78c66214a694c8171a52219443f8427207e18cc32388990f2e29843c94d2990fe162c2bc831b1a52192c6e3869d112d371e2c58579063634a43258557084e13cc40b8125077a06142a38f99033534a62138ba1084e40fc44b8dd51131349683f90ac9a43109c8804cfb817201fc08a4ca1a24a1592638c3c122412f860bf8f1c9743155c2784b959dca05ea5b4c08b22912b1e1c08da69583032469445bb89aa16ea312c54f14c503ce0798b6889db025431284ec957b04e40bb4ab58cd61a5c6fd80e087633554132858506290e4e1c98173069a07c41d8878107f230623eac5d115690ec60b983b108021f544b58abb828e349c71c884b8f4e1dfa3eac17303e20f6476687298f4e38e475390be87270ec40b987d5028e07c41c983d908020d5c7e4884a872705cc0e381c503922b4c42583930e512ad626484229557053474743b1829a414406780d702e62aac1fc83b111ef144c401d0bd1d2920061238f8d04a1146e175901287632ac41d88aa081af033c46682d702b6277c06b84ab87f227541ee83f313ad))) (q (q (ReplayFast.packedGroup 6 0x3ac6fc8ab711961dfc5964b678a8e145417482e50aca1d4c0758b6711960ff47f54b678a2a151c2b287531bf20ba41728e8b165b20dc47183dd11c929be2678dfb0569207e18f8a6f103e20540038f2694df0c7c64484fb0aee437438848e98cc205246984433863e10cc3888d97064d10ce219831f989230fc6af831f06422fa45d48c5682ff10640bf481f902a1e6419346ef8afe35f20bfc41b05ca1bbc0bf881f142a0f7453783f91895207e172817f05d2238440f89c290d71dc4310481f946229d434e8a73103b464c736462f8c721984349854d20810c7647485f111dd0a8e1d3862f075905fe377841b05ca05fc80183dd063a0a5c1d38f2705450c76377817f07ba2b4c1728781031a400c1c6841b05d2312c38883271e4e353436a83ab05360a6429c8b9b09de376424f881d17f6312418e8c3e903b238c0568a7882ff0b9420d817f18960ba440e82991736207c1fe88cb015a26b240fcc4b07fa287240ec41b05ca312c61082bd18aa30540e782c117a10c9e6248c03064e2fa2151c711052e1d9c01084f082ff1bbc20d82e502fe1c4415182a5052e1d9c40f80211e3e0eb2388cf5b18910e462ac917882ff106c172817f18961bbc1c6881c82ff1c443778391074a05fc1c6841b05ca1a74345881f18960abc6ec877b014e151c7cd8199033a0c9c601481f8a7614cc151913287231bbc40f841b18960e341728dd907221e6c3468a130c26315240fc41b18961bbc1c682e50d0e20766ec83910f370ff4511477b87fa28823b6c4d5099e23a2388c6ef05ca106c1d382970532312c7e08363192a1c362e2876c88671c3440a8d65000e10ca386c04121a60fa62bb81ea87230f44624438f87d20e3c62d8391183d1ace33586b28ddf0b9420d86ef0b6a1abc70346ef8836312a0d4c0cd030e06a47058f808dc3061438846afa00605640db840f062e35c22ecca2307ba2a222dac3f307f229da1f6c3f912b505e60a7817885f703443bd41299d9a0f0c5b341058c720fac435409385f6288450c89ad078615143328a170cf2024c4a28d1122363b8c3aa86330272378c71281050d05024e0a383c3030a1514332881d103e446c77187530eaa1d5c31a86371c6e3a1c3868dd11bc61cd4718812702522e3c34187a302be0fac1cc8357012617642da42fb965a0bec54389c70302450a17dcb2d0cf2068c69089cf1a22372c54783c30a9a0fb417d8dc312c604e43cd86331e72351c37082f71d12291a17dc8471086372c54783c30a9a0fb40c38665029204943cd86330c6a18dc37787850d921b4c3c986831e721b843718e891c72291c1cc82f705f617646a3896302be1e8c0948b8f06ae024c2dac04b0b6a1aba377c0eb0e1a1bbc523896305ee351e1be83469a434664596c9c514fa29dc1e18ee30c66144c5968e2314f134466888a7514de285453881871c9d34466888d2114ee28644e383d10a9a18e43308f849a4334844e28a170a9a37248c787929a43379c6eb89ac9a232a245118fd914fd121626985f1090933ee2378ed8980338c443f812512e92e1e5c38a7284c709946a18263032214fa5fdcbfb180e0d3c6004cf99a2a36ba2cbc54d1ae510ce19b8798805b165c016843299b3027c07345958b2a08746884ccf899e25025a5c573169532fe2a987468b4b36040aa915a8a4f169411c85d6890b149c2948eef090932e61e181851ea91b762a686dd1bdd325e58b8cf898f70af460b4c798836312262dc38f1881311e0018f16988702ec24e4b2d899e2cb47f34bd583f60daa5ddc0051add1e7e6d9836c8dbb1b743cf8dc8975f0fdc4864ba58a26401a5c5c3751265168e6ea89f88b43168c2d084f08843151c21044ad82a212b25c3ca7d05f22a1a5b2c12b17d52d663b384f08463016411843cb870a31221d9c3b3221d0ee61e583b913c90f560ca83d4967309241068172964f09bc5e34ab9957239845d7827d176d2ae65dd8cbf04f63362533c26b05e128c60c08a2b8cc21aca4ecc0130032039225ac55d096a14fa194c3291956325a496c00f002a0392194ccb906511db63088db11b311aae355876c87470e8c81b424b8c9a361a0eac0cd125906ee16e81d4812b02541254031806206ea4bac517188d23e62728cfa915b0a7c6bc47e78cea1f9a44ccb8701d9225e1519018854f0a9c45640a5814a4412290ce5501d909662808258884b1094290487f828e424a43ecde91ad921ce2ab907c90cf145c7e54865899a27622b1c4c50ac510f62aa843c9083134c8b7482d8a2e299a40dc51520f11fae0a48ab88fcf19347a1479b9f163ce2104cfbf041201746ba473789a2463233ec54b0cfa149c2929137082519f62a580ad090a3c6c39b85290f361a0a337c18110cd01ee0a6807b0e9116760198f5c837716747ff81ba887f010419d81e4842b155421f420d8cde083410a466f98b631e2106c20d0422333a307c55f0a7d152604888b109a62692295c1c7000a006404f872e892f079c0f28575000a099a0c5cab3031506d64c4893d1bae264a0c5c1b50316098221bc437093d103e0ac90e287bf306c1598c2a878f151c5ac435f8802037c806410786ee05447a240ed8b0e1604307810703460f1c00c801301da21920eac0ab01f5041e08381d506be0f7c441888f06be075444381d506be041c1ef88830fce145c213903f0c66) (ReplayFast.packedGroup 6 0x184c61e4dc7a1d6007a6e1c3011c1e0d8c12e8db31f7124a605789289b5f0a445ce4d99a18a328a6cbc9091226375c48e4d8fa18a2e02536c52914d9361e82a8ac280df053c037817a9b0b1564710486b899a39244354d7d9de2232a02fc5111b66017a30acdd715c906be0d785de814718547d780a29af30aac87882ac81fb034426682c701fa188c0f7806321f9024e0498a228c4f03447974523859e038c00f42599c8e1d5c71887350ea637e4743851707f2051c4f58c270f4625d434b83530a46189c2c881270cd20962398c469098a152c0c288370cd61cc26bac1f11d4e3a526b9c18112df0ff44b74d7185b22ee2506c6c90d9637e46e88a0c89ff19ac27f44a9899a034431084a901f617b477b4a3b8a2628ec0a04d6f87fa3aba6b6c08d10011c8639082aa9acf053c0bd4d65a3263a926afc5130281355628b90cc8007000c7d1470f87fa1c3a398c7a50f521cc43a090f48e6f02b439b44eba10a13aa381ce310e0519f62f884d30cf9351e29c853b075534fe3818f6d1cf5299653281409a670ba46904a61882629843694d319f9239ea3b5c37d07fe1daa4b7c96f0d31304660883469a43100c1b7841c9a230ddc2018de92329341e62c8cc5883230c264ac41918b1322e7de8c48991339fc8be431f823a0c7a641c5471f3d1d8e01a876298e30614638432b8656195a640c4bf01d931fe330904722351e4e798879298f7172c8194c75947639b262dc4c914bd315e1fe8e490ea637d427e8d331db91b7e05986de82cf051c0b34c3f89aa3a2a615c0ab025930a65328d1a833b02ac1e6819c983f0ff47244c11824a44fc1564bfd81123c125fdc4fd1ba638425f6c2b10552169c8554bcd8c261ad21d1c0a507452b7e20187488d5f0f74357453f814a14fa4f7c66b0a9613fe41b846909fd12d628b8a688793016c29f84b51a0d0ee61db8ade87670f241d943b7877227bc1db8ad695bf2b3c56f83c313cd2ed628a8d84976703b42ae8f6a971f3c8c8b04b6f87023d1a5b3cb1520360442331c2a706f6198a5a8c003001a03125a7c673075d2c9e5938275969e09d41408c1c969f2ffc1378bfc964f3014592cc2304da30c225cc429085612e40764b2399022c8c592826f0512320a592cc8b04fa31fa591cc811fae0a3c8374b21860e35ea55ccab9077a0eec4ef4ab995620f345014aa58ce64682133c09904cd2a6e28b914a952f2ad44a64a799c5213d200bc017204520ee1f9883a8c6318c45ab8b2304f62d3a318c63116a20a1c590463184e209bc5924273957209cc3188271164d18c61398cc5050e2ed2139c289051609cc5d9458d802a001c062430f8b1a193400f830f0c6120f655089d315363b2c512483b87fa29323b6c02f18a51cbe6f48d4501da1d2238bd0e306d604747a745bb9d9616ec4674713805e30a2386c1850ded09861308ab30147028c0d846f78cd609541f98fa9106d1bb62ab85b11cd22e8227cc55709f119ee7368aec8bcb39a427845d99c5a24da25bc5dd1a7d12761f983f915850fc600a8007017d0fb67658a14871f155c0234339a31e1b4a18ec5af15490b066b180c704c10af60e68a20853700ac20e4211867a1f5a0e7c7771a9506fe8728b66835313541f881a882ff30546288211180502a60348e7480570b9420c8a97053600ac61180a91f8216d48068b1518f502a60bf829b0056308c54b841905ca383c7038159036e0af463181cf182d00ae17283ed02ba0c742ec8a9707e62a5c172833907da057418e8dd9032a02a414d826b081a19e40bf831b07ae1c4c37b83390e2a1bac015867b0d3a0fb40ae831d037e18042f241bf853609ac206867902fe0c6c1eb87130dee0ce438a86eb005619ec309869d0582029c17283ed02ba0c7420c82c9055e0e3c0df8bcd096e12cc2ab849d0bc90e3e1c7833517d919ee1358c2b181a06fc1528c7487ab13547b48d1a85830ce41728a9705360fb40ae831d01e20b0c1608c1118563ed45b7433985ca2a5c14d83ed02ba0c7420c817f08360ce46f483d50bb2032444c82c30582304461585c510723b6c1028a7900061cbc70343d585920f542ec869d0ed90f5626a91251a350ce620c85b514f219cc2ec429b952e31e41f98299052e0a6c54b841902fe0c6c20d82e504d610346298c03173600ac376871707ae0f5433d8be918ae0ce441d83630e1a315241dcc57067230fc0e38fc10b6a20f4726852b182a055c1a7883b1d0920f63c08fc08bb3176434f43ed883205fc20d82e5152e0fb46f48b8f0ed6381c8ca83f310791dae0a8876a971f0fcc1fe895d07ba25121f6c3ed1f8241442da438f874e0e3c5488a8682fb04e40be4b2d9b66407254bc41b216917960bf841b0bca42d41728a9708360ba42e28b2c96cf0b0c5e84b2d989e30541618ff517a12a5e26a84d31525179630885e50bba451434f4a9189aa2cda53cc3a7075a0c040c68fc090cb06341d6476d8ef60fcc1ee8a868bb30b2420c869d0eda3a343bf8699106e29fc1fe85d88edb183434e854f0f4e1ea43d58a630e821ddc6e98eeb0eda324426e8a9701a23fca3b6ca7909ba184c5488c6d10ca0fcc50e83dd15050c7617482e5059222843b688ed0c1a1a7426088ef1d1a1ea43bb86211dd60c72475cc010f4d1db617482e5116e145417482e50a8e2d9c3b684c911d634f406485670ea6)) (q (ReplayFast.packedGroup 6 0x293441d866b106e1e943d38e890e6a34b417b8e9b0e3a3e5c51081eb1956441a03bc37702a220cc33983ff190201dc0bd44af94920fe43bf87a70e6a38e46ba8a2100c20b941c088db05b23332251c403083a0b943574323829a4144191840306ee0c5e8018317232e103a191d051064611ee55881851d490c8e0a6905106462b5424e8acb106e1e9c39a8e391aea2b1c5394323829a155c5d6905108f619ac6eb88371d3601841f987a50f4e365c744873505b234b456382f714fa07ac88383231956106c643447b829a414457683f90efe1e9c39a8e391aea2b1c543440781a601443524385898e034473c42fb81a601444a9897305f619f44cb855705ae267c20181590abe1fb43f783f3106e1e9c39a8d010c2620e437784491a8a17ec76d909b0d22334c319910700550bee16b899f058f1004339818d0756155c7048ff91e4e01e2028c0510709067e65f8af28143375c487405180a20b5c34e80a1197e294a050ce6311aa128c06880e90c262f72028c0a10aa61a740cf85530ade130434e867905ae014416383f31d5e32fc7cb8a8c858f32fc58140518ade13046ad834d05ae101c0c2866b07e620dc39887a50f523a2437d87770cda0144775892080a33abc16c80d105f63df443582c700a2173c2fb86ab03ed101e48b82d901a23bac7cb8b01150217442b1419f829a2eb42b7855b05ae367420390eb033e032425990030a4611ec56d8af31bae2c0a23dc2d711fa2b9c1fc8eeb094e2c02050cdbf0aa615bc5f183dd031a19cc694814d0ab62eb479d84b101421944271847a870b0b5c1c2869d129d0e1634e82d7070a264433583f3197e398c775899d1156266c068876e870b063433982d70ab63cec1ee838519e6184c25784e108de33b445584d31335034e06988cc8c5f220443a8dd710d1067e16b887910de375c43040d381a6067c34f4615973e41da0cfc615033e18bc35086bb146a28fc1f98e688c5f1a8435d862f149e0fcc30684c11d5e3e5c51146bb9bfa34420cfc61505ae067c4bd894912f2260c70483f30a6606243788dda833f185435d819f1c1205642018533031206dc31789990cd60fcc34b87a70e6a398c306804f116618cc259910705b200ac66f46f18c66013a35dc2d7132225f44d0461585ae18541ee86bb147e28dc1ff8377083a00ac17488cf1d1a17443d487770c1a13047be46bb8d760ffc1bb841d05ca00ac2e88cf30e9a33ba35dc2d707ba18bc52a46158c2a0f744a4461587ba067e317895481a7034c0cf861515fe2b2c4be8aec8c2b185435d854d15aa20dc3d28de31b8a18cc67a8e2315c11b861f586390dc119f66fd898c833f067c069867d20a228f452e86bb149119f64c689ab0d7626020cfc0d305ae2c3c57a82d70d762b72069c67d0d42034c0cf8fcd1cd2292c3788a3e9cd33bac74046f19bae04a4527419f833e39a45668ac3106e1e946f18cf50de139a60a6862f15de0fcc731860d0982245416c8eab158e449a0cfc14d1dc612740cf8ad71d9a1ea43bb8e630c1a242c2608d4b158e29d20cfc14d0a9a19846ed8e510c661e946e88e891bc618346ca903f0d06130409285ed1cd206141cc819f04a6029c15682e50ece0aba734ceaf14e20e047344ee39bae398c30684c10d76247c16c83f91dbb3abc0158cc519a5034e33e80d3130a25dc4c7897d87e604a631c8dda81a7034c4bc898302523bac4be40d39bae034c4cc83f91bb53a062a686611ca2376c3d286391bc63fa451c4ddb8a9a376a3b7c76f1fe519f673186a10cfa3a04525862f14653a0674083f918b13b6616c816118913a0620b8c488cfb10040c69051093239348018c5902ae0a8c66c911507f2229c4c7867d13112f560568a8a8d77153431c83f91bb518fe3278bd48b2b055484743098c7e0c22036ce810d31009e013806d0d7616521a8d02d04920bdc0f783509da707bc1244ead8c2a2bfa753c0ed01be2262752caa915421ab45584aad84d609b41388c05155a2e72494c0ab12513a4e061855504893a3e7e185d78b42175a336c66d04ae0e6273fc70d132d0c26184902c9cd3369c5384e618a7219c422486111eb132f62cd81168f1739545ce46518afa16242c286510a22016c229913c8e7b3b6c71245939f560eb2234d0cf0d210ede23484c5141a1cb4280878b1e42453439e43b387660eda218c593086116560138594805b11fc016459d8202167219bc337210d2dae152905a80ef2b4c03b41df86e2077a258c55d0961128613584a08f0307143c0466f8a9a19ba07ac1b71b76039a079cb6b197a03d40794e598a9e0ac415580992239395668a911c8f3f145c39a8e310cae39647c843a9831a153c2ad830102b2101456983a90d0b19d489744c39776130c34280e687530ea4327879e9c9f15346e24e49886a0092722c5b1102d24162f88904842b04ec10a446d89c611b22bdc54f0ab610d438e84e3093634542bd446d9b7211b424d4c8182624182226c55d0c9e1132215c2b3182d10a6214842b190138de32390d89c4b17ec8a24e219bae29ca370c54d0dc10ea66a883a90b1d384609b82149c170e9c7f783ac9c0f3bc45654d2b89a63c42261c4c31a55185630a8b089bff10ec27b4485815a12147aa4dfb932e375c4c04def8b4e17826f5caf703e22a4a3b2c5b10ec9376656181f114e1372e2ef86049b93) (ReplayFast.packedGroup 6 0xf2c096444f89b611bc2278a128af70bc435244c38abe3a4c7ae8f4885e3006c178869d0985140e2f980af178d130e775826b1cc6030c3048503098624ac290c0af0bea2f1a281c0ab173913fe749864089871984257c793174d128e0ac8ab3036d12160618b9c8907060475e819f0da614740ce407d8c7201f4337446d8be617d4586445f830a1ab2178c2f10035110e3098bc885e3398c775826b018639142a782f1082719047e985a71ad1101e2ef8606876f154c2ad83f11d261a1c02742458f72021c175864480a3155c1358b9d18ca2cd434382448037006c8b18050867304ac28b86fc80a3014419c801a872f135c22f433987fa322a13cce0715c907ae3bf870b1d2d014602886a481ef0c941a940518036014434e80f6833f0fec71740f7819e03dc16b819f03d609e419c915912050ce619c818105ae456448b8921211219ac1fa854b0f4a3a241cb90890f4e1cd43d28dd103020d6c75c910c867305442ad82d71c82180429087c7076d09e6203815104f20ce483a82d71d36137484782e30c9a1c3c4448b010b1e1d4423a9072880f104c88a82d71606463c203441398ce101e369846c8673060416b8b0306722c2a13cc2d704f23ca458041eb819e101c20981510aa62eb416b86730ab645643e387c91caa1f9c0a88e9b1f2e11242c781eb0bf6097415744138ce60b5c72086010a421f1c1c544078aa6156c2038cbf02a20b5c7cb84490bae317c2e88a8b04f22a32203d115080d067e16b819f22b222aa0cfc2d7033e26447948cbf1339067e30680ef0aa6156c16b867309c6110c4cd40f785ae067c07b83fb034645520cfc2d71dd63e1c5788279033d0ce619c8412876f3a6c1db838a888702b43c5438b8af604c46dc405180361a84221801b1cc618342608051119a0e2c241844d123e0fd47578f9711dd120e1c5885100c6185c306444d87fe0ff462c438b9cc60e2c08f89148717183426082d907fa3b7208fc3fb1915014600d80cf1cc611341c5848300a2047c480448386ee1834260847b1ade00aa1c5c44d207604942a681810716066a23dc3ff083911363068e63146219842a68181089a05241fd8e5b0f4a1eac6f18dd30d0606b4094890501aa1cca226c05111fd110e22189830302398c51588a48887110c73180511165110e5188eeb0e1e269a1e5c1251b710e2e3ca86d2823f463c74140f7a2b2243a03ece1b1c9d01461fe812880370144242801b0d3a01f451e8aa101ee047c1ee8ad50a2e0e2a1dbc4491db50e2e0008ec714e5047e25180f79596051c0ae86b90b2e2b540c2866b07de3b3467587a50f4e33147448e3907320acc1ab407d80a2121400d869d00fa03dc6248375083628842e882d319b61d3466b40f7949204ac62484171db2236c28b814707f21dfc5b087a71a021cd471885030c26196c79284430b96018c781407d80a2121400d869d00fa047c201812b01ee33ac1ee83f31561047e028848500361a7403e815d08f6100408f84010ce606341d585570049047e2578aa881ef0f7407b407d80fa04ac1ee84a301ef0dd4201841b200603dc201811f1a8a184c6808cdb07e60b4c543411f923a3b24476407d823e18bc095815d18920e1c20b841b200603dc6cb8ea709861d2468080b700fa43cc30940f782ba2fac618813d007600d407b8b9c823f155c0ae8673080206341d58c49004b39347fc811f009d006e242805105ae056c00d8add146e154c6ad82d71206154c0128acf030a034c562838b14c22b621c5c1590ab605742248650804b154c16b83dd05f62b1200dc051090a1a9400d812b05ae183427184dd14a20edc529401b8aa6356c62482d702b605741e583dd111e05642ad82d71d361124328802512421f1c48b854b0a2e3b6c00d86330cae45743c3402582b2156c2248e9b0a2e00940c2866b0716137473084828717145c0ae888f02560b5c27f40259d3605642ad844902ba0e2c447812b05ae21e42268b011db6137422384d3003600942778bf68ca33a6c44785530c0236e4711865100122702328c43509c63b0a27fc4ff076e104c44686d71db61cd473e801a89ff145c0ae888f05ae222476d8483803618cc7f1444d85ae2c0c1db8b008037156c0ae8553009e062479d8467111e003c00a8d95207e010c187801b02b204ac3288483089a11d474d858e8907061481f842d05ae120c4918e230f962482262c4c509fd120e0c282d70cda120c7118b0a8cfb11bc6e044838a9602b420984d3090519b62668a0d145a4162328c2d71d361124711858f160211d41db8b02879705741e545f78e1639ea2c9cd510b25165e20084ae8ac71e9c270ce391a4d130e1f983f915d912be1fc8cea890b0144350869f095e130c51f854d1cc6233c2428a391c4636e431981250b2e1e9474644c3895e04ac191854f1dd61d1c52c83b714b512be0ae84af0986057435c8c48895f057419184af0987100c29687471ab605646dd81b70ab6039c2618e130c9a366a257ceeb025605742a78e630c1a1d1c26084af09c2061454f8af913de2bf2270c51702562bbc506873a898f100489544b1922a375c48f44af880212642618bea880f184c631430d8c9a0c3477c43238c7204ac2cb87871a45034e0698ecc85f7298c42540d394c61e9a03bc2d319250146069805105f6101c1918a2f0aae12bc1bb8a3d00ee))))) (q (q (q (ReplayFast.packedGroup 6 0x169e3d38e8c8b2b2dc461c821d17fd163631c85171fc915ee1f790cc8a4311dc2ca450987f63bf226dc1430a2a2132218c5dd1b3d00a601484308987178c217867304c5081e5568c2282df09dc5ce405580aa05bc1bb820689232c5458b82b7856e336a102c5730aea2d34102443d84d609921f8c03d07e204f421e429d81320a747bf41f78de607da244c0370f31120e13580be8047012c011445f9a86184c6d88d1908bd11ce0f381e50aea3eda238c5311aed117e2e184ba818f02941d180c6889f3ebc08841b98abe3fb2035ce530371008e011806a856f331c15b8bdc889b30141428c60876f2acc6c9911f031a12421adc5e705330a647b842c780664282122c0d11411042e1f3810a8413082406680d51245082646a80d114a507363358b888237178c2f580c7818e09a2085c3f313f901f62f5849080a31424815401b829a05da004c5e500a2057400d800900fa3994085868b0d1e09ac226826b05ae2b7408d8f4d0d1e065c57080af048a106c5e041978d16388a08dc68b0d1e13d2085c2d715ba05742ab811b177608240cb815d04d638a401d919f17760b5c56e8fd109de0734175810f02163ba2104c26b05e2106c175914f058e2f0208dc55704d6046c6dc8ae10bea13d45b185570d0e2e3a0cbcd3909b5046e6dc852115c101f600485e500a2057400d826b023624240558b9d018601f46dc411b82ba0b5c34e8903015609ac1db8b9c8013006c02885e5023639940cb800902ba155c135835b0d160824226ca7909262e82104c197003609ac08d80510bca3994004835b1e9a05745dd8208882b04f48cf90ae86b71794028815d0aae2eec00d826b05e238a401d919f039a462c339906d063f00bc63041cd84d62ccc5918471039a3cea004c6a504d6106c175914f00120c9413cc68b0e21002613582eb083605740048c47020638a444c831f0dbd065e00d80510bca046c732812b0aae09e45f9819704d60a141458bf1172216c418e84f884f309e435242918522327208dc01b00a205742f2826b0aae2d945dd8f0f02360bc47a6820885070a0c60242f184d609cc320918b039b19cc2f4411b803601442f2811b02ba04ac63c81cc832f2fe434584f4823704ac0ae826b1c8a0edc0cb811b05e21902192cc611b5e301208dc5530ab61a2434585a7207e013c08d8489080d0bc634e8a66858f323c1488cf0832f3654345819684f3106c5fa420982d23f4a0e6c26b05ae24940558beb00fa2e720cbcbf117f20a445c8407d97763c3a03dc7a111b9014600d82f100f6136c028857b05e201ec4c084ad05e201ec2bd898120a228f400d8acb00fa0734539407d85e201ec028857b1302414403e8673147a2b2c1fd818110d221b400d8b6f010e0bac0928699059a1e9466d8dd10c26065c8798ae10076156422741cd87f60b6c6834129882e334a03ec07b05e209e451e407b80a215ec16384ad058e01f4028857b05e2006c135862f02520e0419281cd0826105c03d8c99216e0d6a094c26b082a0bac20e83d902523ab437682eb083a021c7a082470412094220ac26b064a073464784138fae1d940f2435b9492375c526407b8abe0534875807a841316fc1044325950e117c53e42c780fa0bc473f801a857b100c20e411f9636017a03ec0510af60bc400d85e500fa12b42f282f10af6014400d807d07ba11344a9407d84d601f437685570ce609ac163811f08360914564801716a216345c78f23003e0264598424584d6104a08fd0510ce609142ab826b023e0ff45ae8b8f05790b1e163841715a611ca163c24522310af62618bc0823f44c4510407d931a0b1c08f895280a30af42bd82f100360c94028844d09b501462f28557003609ac242807d003615ec2f2832506b60ddc02886330e210d6e03e83250af60af42f282f1003624a42ac837704d612141fe84c2864b0af40c082f100360c944848acb0156067c75e851d08290c9615e85e50af60bc400d85f30bae365c85b848315da463c1ad89e10f0a1b4c27e812d064a195a2ebc6730be6175c13582dd0c0e0ff464a460796ae3a4c5db45f38156175e08f8912898733ac647828319890af603e857b05e2006c13584c3018624a415e837717810af6178801b098624a413580c30bca01f42bd85d7147a2f042ab848507020af45d545d785e2006c03e857b20a2136c178801b125209ac06182f10af601f482885e5003609ac2ab84850c0e375c5e083810c122a1a261c07d0af60bc426185d70f9a1f3c8ca88da8baf15ec03e84c30bca0bc400d826b01560c5c2eb867306ee17ca2ebc70d14990c5e0a8837720a2100c18b44c380fa15ec17884c311b641446cb44c380fa15ec178801b0bae006c178857b00fa1794055855904d6130c5248dd7149a19cc24285f3070228840e68b451d262eaa2f9cb5d1d262f02261c5e50ab201f42bd82f1003609ac0a690510c0e375c2f983811c22121454384c30c1307345d54607a0a21c3457645f3829a09ac70884c317811796178869e8baf28f482884db8e1a2b52242c5b10bc901f6178801b04d622c4055848505e226042bd801b09b622c4055855500fa26ac73f88b104d619cc59a8b9d1a2a1aa47bf82dd02c20c9a26dc2f112a60bc445884db135615642bd801b1cfe165e33984011ff237cc31e804e89b7006c05582f1130218e4727879d0db6) (q (ReplayFast.packedGroup 6 0xa8e12d82a2865720dc480419d879a30aa0cdc50f08ee066c200819d031a19cc1d6871d0abe19e42a38c8309aa1d4c3ab87591bf21cd43bb85130a563cec6a1826b1d161f743ed8693079614a4056869b06563e72295ce8b12ed143e23b819b031a067433980390abe151c45385131e7615841fc8fc50a9213248bb447787ba066a1d8ce6d0eb21ddc3af86c30ea637e426a82d903761cdc1e5419d88ee0ec472b819c88ef11dc0cd8e6d0eb21ddc3a98df9007239ac06485130fe61fc4459870f09aa1cdc37883ca88ef395c1d8c71d13061a8c736419d80721b6a0cdcdb70336261401c88a90a8e30fa0cdc3b10072395c73687590eee1d7c36187570e6a1d546e887531bf2144c0ac84030fc21f94454854709aa067487f819b06563e3c1e5cf7d05b2173c2e685ad0d25066e73687551ba2151c34d819b0796264a0cec19d17c206ea1d8c71d1b6e25e20d8c1d9100101361de8b048073454438e80dd0d0200e40d883b101be391c3a98df9009a3e0c34c813f1ec90ec63098e470eae1cd43aa8dd10ea637e428a8547009a04ac5f78e170cae1a4c62285291d7100e638e80dd0d0200e40d8c55f031a1004339835f1ff20a8c6f983ab0a5618ac1d88c25014a3cea01ccea70d06037c713844708ee43ec297853b08ea06c4308850f0b0616e40dc80391e091a0e38e86810a8e1d843418dd70e66262a340c3dd1d76351406486810c26391c3a98df90a8e316c41b848718aa0dd454246819a8a184c75d80c91a8a0f7438e85470ec21b5c1de868113291b5e6a28ebb07ba100c36b876511fa25aa3b2c3dd08060ba415e8d0119b60dd41f982d312b91b5e1668ae3132a336c08486d68d031324340476192f225fc399c4c910c5013672387531bf21dfc026472f92f20f0c4c143b187620a8a392c72512d60f344bc4725877a0f044b3471d80da4542386c42f22891c2e0f883f9194d1bfe5448aef1a7e247a379cd17101213443ec44918e4a124234bc6650d2e1e946e88e891bc60e6235dc13b0695189e243895c8bf31d5c39a87a30b9623d22faca770b17457c4ba406d8ac201b202ac38100a90b1e32186ba820304041634525971a1bb2254c2d909510966721825881530d3405445058636207a160d1a105810c3e2c5830e879314141e4443388061cba183c31b086502462a78d9a80db1a7c0368091060d046e85982a90d12046a183ce470eb21ddc3af86c30ea637e441b877f0d261a64292865f07b217d42fc837b0c4e0b940eb86230f8224343df818d060d189e2af8627031a1c72313ce470eb21ddc3a986ff0a2a243455182d90c4e1bc44208aeb019234f457445f99c8e1d4c6fc86930cbe151c243877f0e16238a2face470ea637e434c83d90d2620dc3ac87770ebe1b0c0e9830506de05646f4870d0c7e17d417281d70bf21f14311c4d50c4517e632f8e248beb0dbc72387531bf21a641ec8de90d26197c41b85f5059a0b6447945f58de60c142fa87c50992133c48d89190ab217e4369470d9c8e1d4c6fc86930cbe151c243883711ca1c2e16c86f389aa17d659b85ed228911be1698c3c8123391c3a985470121073e20d8c38812337e441b877f0d32121c1ec851b039e16d41af900d012229ea0e7c1d31d7635140648c5b150902460648c5a80db1a7c2fa86f30a8e01b46db8513039e0dec0eb809105b231d4453409185ca02442b28fc50ebe1d641fc86c30eee03fc45340918abe132426a8091115e22a42ac846f031a32a2036c54700da0b4c385868306be100428d895b12c2144c1fc84c91f891c2e41b87ab1c32144c431814109821324385406d85d2151c036868306be3722036c3f3106e1eac70c851310c6050426084c900da1c2e385913b1346037c5b4470b92be448c4b046f38bea1a7c699836f03a636dc45484d519061d7c3ac86c30eee352c4ae82e503ae188e16c80fe8beb1a7c2fa82c9059a1c3469086f28beb1a7c31185470de61c2c2af87330be9073e2a3876109aa320c7458759039e256a3b0c8a710062282379c5470ec21a0c571896910c61bcc1c984c10992022c7a589708ec3157c399c401031a19cc38ec3ad0dbf350c79d4683930a144c1fc8fc50992133c4ca8e5f1325188e0e985470c4617d4451865112d517d62a38ae30dbe02ac26a8b371dea17d406480d1132634f44ca462388060dbc75382bd1d76351408486130d062b8c1f989710992342a183c62307560eb4183825b0e3a00d400f805300d51c761bd8e368e1f0b64459470d85b2228a1ccc661030a0f0c1cc8a468de70ba41758392873337148c3839905ee18cc2f682531821188e20081d705ca20046bf86f281ff188c31085cb0bda094407f82b08e17228c61f896880ef3a4403b46fd962a0804379c1571bed1b6e2a386db131d1bc62a380ab09aa328236fcae311511b6e61f88b28daf132468246d388de135c69e8ea31dfd1aee22084f8884b109424046ad87de0fd452446ab9cde26f2343c2d71121182616b8af4838b071430446838fc6100c56f852d1f6519be076866c858b0b1434b402f84d600ba336cde920ed194626a8862805f0984017464d999e24f2322c1c71ef61d82303c6071de515c62b887968c5f38fc5aa8ca28c2f04ec6ff4609841a2112303ce1512e917ce1c0889c8bbb19843358a048baf19ac1cc45bf85ae245a028c13900a1) (ReplayFast.packedGroup 6 0xfe42598cde88ab05d41c0800106f60dd42f283d113562bfc095829787f2051c4ba8e2b0dcd075620b81d50d3a0754000845502560a5c31990a688ab05d41c083751f0e26320eac417030205d41c0800106f60dd42f283d108aa398c0fa8d4708d204ac89481a30e5a429c364863301d608a455b892d1a760752234cf87131d115657f89ab07f6145c69a417588aa0e04000837508d211541c0800106ea06047fb8e6d0ea603ac220863902e911a601c84690a2a00e42a385670eae1cd4234812b1d3e20b45254469974a255214bc5570ce60e04000837b06ea0a5a027c0791af6013a22ac4170aae19cc1c0800106f60dd422a82979a720e442348e3d052d11a62ab8079181d115631984418a26373c6fa443ba23a2fb220fc76717521e6427980071e4e1b52207c40f088200fc1b3440f818201542d4836687d31d9c27884f70daa04dc1f48d1287bf008427884f50ece010c6a682a907be0aaa203c9d911310f8e6848dee852f00840ec84f5233e35320bcc2971ad504be09781391cce214c1a58531084e07840bc83ca87bf124c68443cb95a631f21d8c2b9182d0d9e15482b104ba180a1a1cf131d09004e18083630686004c87443439c1e097412d83010d0a0d9c1a18345027604cc324887c86cf383c12d8e0d15a607840f181551b850cae01c8fcc864325246eb894a862f3bc4561430f8072253451a8ea114810c3641b8a3484c3151c8528566841b28d41f18a3283930c843f541bb8a8e3b2c0d38984836715648314189816e02c42d2906682eb39cc4c7416781da137c05141278a8e121c4a240f98efe252a06fc2930c41028e2c085870c2212e203bc0770efd01ae0e481c30689015639082b0807300748a8403789aa3572019c2d1216a30ba00ec01d00660e046714033806e106c00e80370066157c02a806300d500ce01b8417006e106c019801d029a06dc01c9051014616d45bb8c3301f231a42598c6c814700dc00e803906fa05d2035c06b006500de01b80330832425a029c3df187900de01c801d029a157c80181b71b76028c06f8053036610743c0812702fe00dc6864127806603bc01582ee81472af400e406b803a41440a68c8309aa0b643af8f670192304c35a82bf01463072019c01d029a2b1c00e90510072059c044806b029a157c0c48127037643ac20b8171029a157c80181b71b76014c00f8055006600dc20d867e837706ec20c8127003a414401c8167011201ac0a6855f200606dc6dd80530106371a0ddc127003a414401c81670112062406e814d0abe406c0d9820d0ece12245d041b38b36045c22a4127824e106c06f412781be105c00e803902ce0224786853320a2049c0c441759e1a14cc093c14d024e05d20c4c8e111ca375c47140df9e7a0072044c01d029a2b1c04480610039022600e80890312106c0c4841701bd06762898ec681bf0074828814d04c2059c06e80390abe3c340db87810a66037c309819d1d1e0bfc2da817319be33241368c9e833b14f429987d703421a420c4caab0039059e6ee801c826b04d448583c3120104d61e884b0824f032c2af87811d1e0bfa065cba916b101ae3dd87c31bae1efa01cc01d00720c6c18b4039803a053420181b7019214b480183771bd2382482885470ac21a7c33c806b081e016401c8dbd175a3bb420f87af076100e601c90511fbe2402035c561003a2e3434f4067829a04d41bb817680730ddc555401d8ac21a940cd801d00ce10040c68f83027e06ca00ec19b1c8e1d5c06e801d0aae298a00ec0670802063406e8673075a032c12d80390336391c3ac87770ebe1b0c569801d0cf21c7442d885710b213547be86b9100a0ec417286230192076403540cb80ce10040c680dd0ce60eb42af86de8073066c72387531bf2007401c871d0efe23fa033c01d01ba066c28a80391c8e1d543ab87351c62019c09584210e76243469186331c462ba45d0842d09a23c42033c0dd0a8e1c740cd8515003a00e403380ca823b059c071c1ef1df5032e47f83e3120100761ee84030072066c06580dd0a8e1c7409584211c8e1d5c071818906ea37a409382e502b218fc39a85571a462e0c5da86330b96018c12881db03b213d409e801d023a3b6c23483668313391c3ab8e3102563e4439a87550842151c2b084d51a462e0c5da86330b96018c7118f331ea62a0a093ce470eaa3744095819d0eae1cd421085470ac2348c5c184d5176a18cc2e580631c463ccc7a98aae81c71cd40ac84030abe15843e287c31a462e0c2438bb50c66172c472855700c60dd431f8e231d363ccc76d804f08761a44007801503120c3c2fd840681970f74071819b01ba1c74033ce470eb21ddc3aa8dd10ea637e433c84d50376019c41b885f10ba11da033c1bb09aa391c3ac87770ea637e433c812705b220dc7be885f10ba17342e7869307620f2c33486670196019c37941bb89aa391c3ac87770ebe1b0c3aa8dd10a8e31c416e81bb019203448348ad0858f121c0b94199890e29c2071c19b01ba391c3aa8dd10ea637e40ac840300721c742af85470f761ef424388e1000218fc195818d0ce639ac18683ab075a03241858c5b120e1a4c07185290c8a0b1c0cc80a70dbe0b942fd9170858f19cc1d681251e760b1c2c98d4287ab01a417083d488ef1a4c53683ca872f10d4223839682a72b4c0c681531ca6))) (q (q (ReplayFast.packedGroup 6 0x2c841be800f05d21a740068ad3072200942ab9145022e2d9c04a8fc10e36049409d819102da044408a80c9098207441e381ff104203620e8c9630a2e07420ffc3c7142e28742528a1e83a3258c08c8a20832314244e7411789ea0a8419883a6812b01ec05e8673228a0df472e800f05d200345698025012a0e9c150829f069205b408b41718a8e2ed20b6c41100e63a1208bc11105fe166c82181170685055e4018a48817b003c0128190801f106c03d869d001e01ec323841700f619cc05e800f004a0e341358157031a0eac1988eb282af0dbc18d8679081a3f046378c5907ae155c38a86eb03a2301c19d84f4817b003c05e813d8c8e01ea05ec41700f619cc00780bd031a02541d540bd80f619cc0068ad3001e0dbc72e8025228a101c04a8d47074e0a7c15083491d0a430c2258ba1017a43940b68f12817b02f409e80f308b212ec5e6413d8ac6116425d86131d3a055a05ec20108a603cc22c84ba812b0cc438d400f8836003a02bc9ad1a9e24ca023ca7312b2270c5bc8a14801f0254012807b0d16003c346867307fe003405e8057027a2ea4023413da23a0ac205ec095004a01ec3458d7904ba003c1ee84070d1a0ffc56983770ce6190c31e858f027a0d640ff8d470756360405e8436827b18f46bc825d15a6190c2c7864f0ce600340b883ab06da063c0aa8445027905c6185813d190a2ea41c7413d856202f409e8db8812b003c03d867307fe0ddc02dc557009d003e20d800e80af321402a400f804a0254007838720a214fc7e0805b00ae105c63686ef23020e5204ac499001e009420b8fc106660a8a007c025001e41441c3400f804a003c04a8b150a7e03a4872805b00ae157420b8387043614440b6ccbd05fd055e65d8912801f105c03d8673004a003c1d38e0b0c560f7a007c07b004a0e1c44c8673001e3de458b86ef107246046d886f50b86055c36a83ab031e086c10c816d1caa0ac20abc31502961442007c02500f619cc0078157075505b6339868b1d6605b40b8813720be0f2a0abc5370b49003e012800f070e01ec339800d0436055c3458eb3216205c42cd82fe82af155c1588691223a13ec6dc407b8d3e398c03d815700560fa20abc41b00f61a7c72681571ff21004569802507ba1bf482883870b5a3a9c8338e410e920784158843900fe0bfa1f4d0510d3e0f740128401070e0634775854f07d116b634f854f004a1a7c03d905108020f741c38eeb031a0fa62ad83e91bde396203dc69f1cc601ea0c8c061070d01ee012819106de0ddc03d841f09b2169c2d68a150f42288a2d6ca3114ea1e6c54d45a791c21e8447744d9916e26b47b189d0883f24cc45089451462259203dc19106de1a7c2d6841f00f601a42e785a7147e04ac1688f910d9e1b0430684c10cb21f6452d84d914b1169e2d6807b0d3e1e7c2d345cf830216e603480cd0a2e34da03dc41f0b5a06441b785b900f6233a2dcc36f03021e44485812b07fa219a20fc5ad03220dbc20f8b19137e16344d8441f917622d420f88c88b5b106c34f819107fe0dbc1bb85ad0ac217942dc82d10b9e0ff461945cf92920f444aa45b9914a0f4445945ad926e22744a189310ef20ff43d58bfb1df9080610088b68323105c0c845a5a18a1ad22c1c8c90a1e22f22b1c2ff1b1a1ad2229c0e91799103e00183668577020c22990ed00a9064620d819105760cc436a83a704b60cec34f8eeb08750cce58b8c6c85771a7c0c88eeb1b2a40ac1f48333081e096c1d342a39f82306461982bb17a5064620d869f004a0e1c58981910436153c21d419183220a8a29fc09501c914ee2ad87470a7d0a8e00a82a2840722dc47784f711c1080629d88bc801f080c100857f001e0c5229ec3fd11a114ee169870a8a5f23dc49c452b8292158c72d41eb83d627e2287ce7b07f238e43d38e508a1324cc4d68a6b138913de1e885e4883f145c7b943e986760cf419786d509e90a5e01a8414845f01fc0398155003e0c2c1b6400d8032003210dc41f07d100360068005002a0f2a10cce1104320bfc3cc83e8843305c46dc41758b2a086c10c8b7a82a7132426a88c4824f254c0938930804b009434e8025082e05d41c0837b06ea0a5c0fa83a71a8e20d4731854f05ca063424c860f1c9a3fe433a815702a608a466c81d9045e445472c42979cc6153c14b89fb136624e47b188bc852f0a5c17d893111d2250a14bc8b50e8a2272012c297031a100434f85570ce6009225cc5130cae1e3470c8b7f0acd0a5e14b817507020dec1ba84b913f2105c4de86730aae442c4a08d2309e718cc02744b98aae19cc0ba838106f612e427989b90a3218cc20b804e89e705d425c83751366144c6128633217a195a25cc17507020dd48c29152852f05d41c0800106ea0a5c49889b3137a26fc28a836587f23bf214bc4b90a260a5c0a18a6b06ca27ea25cc9f9128237c45084297927214244a141d5937e18e46ae8519098213244dc89bb088e39220bac2970d3a07540ba838100020dec1ba84b90802122400444b9852e0dec0ba80090aae19cc0ea838100020dd4244818d004b0eac1c0837b004912264a98a4908d3051c1fc84558efe1e9c39a8e392002348a14bc41703aa05d4172838100020dec1ba84550c1a17941e88e6308d204ac14b8e4d1ff204fc23bcfdd04510a5e14b8a4a88d325544c7870f0932) (ReplayFast.packedGroup 6 0xe428984d5196a2862023c8e511da238401c8fd9119500de05280db006e00041c08941127624e428984d507de3e843358e030c66150c71181b4806f036c4e389cf138a135428983ef1f4219ac70186330a86388c4e5402580da003c01b80dd004a0dec4768a87153232e489c8a92804b0374082804706ea000401287a115fd00960a3812b004a057428b807b0e5a1b2c6e88701025a02b408b82f90c0e0cb40a28b10822f009409d8b0880f724bc48e854d05a9011e06e8a73150e1b7454c4037801e01b4082803706f60dbc45b87fb13a2273c4e285172236151426a81470ea61d547dd84231e021c6431b86350b96173403191391e66272c21685f1084900de007806d022e0dd40008037008e168c4fd4047801e01b4082811706ea00dc000804705f2003c20b9003062205b403d8c4082db0be40a38dd51882255c8ba8543141d011e0238fd903a900de01b8a02824f23244638dd5117d0416082837b06fa03744b141058246049c06e8963135626044cb83750a9a0614082898c824f0374012838106ee2a1c54c8a73170e1b8453e41238246250c4a089371baa24ea091c381022f271c4e889c31baa273a06dc377171502962f988b680db029434e812301b60dbc1be80a5001e049c764806d0352045a036c16d00da2472093c36f06fa082c0e8821f024e263476687a50aae191c27884f5227210b409285491e222692093c0391d96049a10fc9970a8e189a0e8c8a9114e22c4335821e8247036c0078122833f3e9445e412386de0df40cf825d03a2145c09181a913f1097633589411272087e289857a83a334c445e419f940622fc49d89f10a2a2f94719917c81b7106c06d4191940606a445f40db814a1a740c880db001e067c01c800903a2084e1de8ec9130107464cb891d15aa1744034851702561b4432d419f8322036c007819f1d3a002412581c9077a07444c0419f9d3a265c5268b191239064606d80a5001e1a741bb820b082e06442af8039029a3c340048533033e0ef4565909d07de17447478cdc833f00e45768213123906460c8821f033e06a4125c009077a28f20cfc66b030a3b2c004819f077a2b2a10fc66b0ba207242898ecb1c020fbc46841c980120ef4484419182da06440d48a4c832317440ba86550cb6144c0048aed03922b520bac7850f1a3af470c867a82db2474486896d11a5036e052869d032205b406d8174839f3b244a040db84160e1c20182d301b506a628985d11d9e45f20bac19102da05d44de88c703a225020bac219035224c40ba806916e213542e88c3708b6073a10cc89d1cde22d20b6c20b03220e1c007893b140622fc0b6840302b206dc06483d48323003c1bb841705a6036c09e40a58836029205bc91511661c1448540a5814a1a7c00780b703220dbc10f8218845f0ef42f2421f86ee0dbc2b085e5043e0ef4764872e843f266456b8885110e01a409582e116322f9c5b88763149d08662b0890b123e08061de80088323003c05b820106fa085410c84170416064428b8123224e29a2091c1231d9906460c8898e8433082c4cc85170dfd085648a88b31a62247a100c00f0d3e029405b82010ac2105c2f28215077a0644566421595de084e1fc80d8840312c448541ff89ee25e20f0c1e1000a153c10a843a816f029434f8561001e02dc1b7837703fe0f0c00441ff8ac217941e8897903d719842e885171fc2196a05bc0a50d3e003c05b40d98416036205bc0b706fa07ac1e182d3186107ae20b813503d6261416985d100d2073c5b8845b0c1907ae09a820b03d607fc3c08ebe83d706040f58200826b22a4287890c816f158410584170bca04d41e183d11bb2127417080b68403347c3718e391d2d07fe4a688d31c6a29020f5c181175e0fdc2dc8984814b106c05241d18f1e050c84841899276281428789f0814b029434f800f031106461f782e11865062620b836f05a604f41f985d119ba183422b833e814b003c052417585c222d20b6c93b117e2c644da40bd87de3e9c27e8efc814b0b4c0528377082e02f45028ec9128502f61698155017a05541df8ec9126d055649d89e50a2e177431c8fe2814b105c09e80a5017b0fcc66940a5841602f4052413d841602f44f8413b932e0c8c56a41238e061e9a08ac3c30229045e86f8996806f00dc45f411587de322a01bca05006e279206dc3f31865036616881f1016d02f60f883f9016f329c58b8cde814b27ec4f883bf13c501fe16888bc80f7284450183bf13d901ce50889f90a1e250202dc0250011011e4de8a1113f2280c6f389ec804b009458483bd15c900961e883c315a9003e01280db06de0f7403d869d001e02f402d8633008e01cc220877b12c62a6c51040738972273a007c05b00f6003c05e80db07ba0dbc321863d07fe0ba433980250d1601cc878807f190901ce6bc825d15a60ac405b841500e6036408680a3014901ce0068ad3208636942de8b5f049601cc0aa82130a21036e05e8025070e04f402d40d98b2a05d45b6821f181102f6030800e80b7105c02d409583d626f203fc07f0222045426f8b4880b702541bb836f00f619cc02d407382ce01cc03f800d15a6055411783cb1b020d7409140a580e6062204ac00f05d22b4c03d8673072202f45908095031a0d7c8068ea7075a0eac05280db065e183c833868f0561025603d8673017a)) (q (ReplayFast.packedGroup 6 0x32444e541178a9e04a4306406d801e045c34f855b0c1a153c862841900da05fc094c59b08b6115c2d0817d0c9613c208bc41d0d3e02f6758860c806f26fc4de8545006d01b60bc812f043500de45a89bd0ba213542114025907e435c69e400f804a00dc731838100020dec1ba800f00da02f401c8009077a2bb42348996817b02f41008a4d132e145c85b914a817b02f421081171d96252a08bc4211fb20c8205ec0bd015901b60368025006e398c1c0800106ea003c0918941022e280a091c07b0a26048c54f8a6513e9048e2898e630c9a24f42a183e480f727c451d89fe80db00dc03d802505d202ec3008fad047a01b468e40bd9fee0c3a056c997025a253203dc02500e7398c34f406d806e0094174800f1f5a0ab411d844e808f186c62f4037804a398c039800f00f62a1c01b806d008e258c056836f14fa0fbc0a38ecd0f4e38e41a982fd06ae1e945a085cd1f4a164418d866b108e210c33c863b22721df46f5874b04ae17bc23585da808f05741be8e21008d01ee039802500da018403d80bd06de174425a866b131a0fbc7668e010f4e13f427040bd8426002203dc02500e601ec030800f132e174428b865b0f0a37e405e836f0efe2bb205ec2e9070e3514309846e80f701cc036800f017a01ec044836f0246292469889528247003c03d808906de42dc844918f1cde1e9c3c2898d020b38e46ba40898012092c1de90d080f729344cb85d10286145c32d878d02ea36ac1b7816302562b52039c02500da00dc0448073001e01ec73687531bf2048c08280ad06de3b2c7668a16824739b43ab8e3112ba04ec1b785f480f70ddc1be815d0a8e144c03d8ecb142a375c50b407b80f6069c50c40739d3a01b601282e9001e01b41bb811900e6073c50141198ffe1ff44e381151d76351456f80c907e6273425388f9139504564998e6f135901ce012803700da0ddc007819d1276145c2e8865b0f0a1e346fc8e19028227fc8918a0120121f52036c00f00e60df403689cf140627e4698894080db01cc1be800f00da27144f88ec9127101b6012803700e60df4007806d138e24cc76685171f4a1eac3198e190282272c30080bb09ca11c41c8406d804a01cc1be82e9001e01b4698825c80e702f41c3406d882e0b4c09e4037804a0ba4007803701ba01b45438a99030a0f0c039837d06de258c53e85b51d9a1e943d38e891c72175c77d82b3025101ce54c83c30bc901b6007803701ba01cc584806d06fa0dbc4d58d3115fd01b6007806c80e7003c01b80dd004a0ba4039837d06de04541e18ec9131a0fcc24881f1082e32da08ac9970a1e2bb2039c00f006e01b606e805a806f01b408a837d06de0fcc0398037128627444fd85f7109d01ce03989ce806f003c036811507e6151408c80370a2e404489c84cf139504660368665022a0dbc1f9837d0232355449c4119822a0dbc289806d06fa0fcc0f8825d1df63a1c3c28e94822f2a7c4fc411580da02f408a8a1113da16344a041158a26045476389d0822b144c6ea8ec7138502f6030802480db003c4e3806d06fa0dbc0c4406d801e280c0078a0513ca271c31c9135220d0096012869d004a01b41c0800106f60dd408a80bd0ac2003c11789850f422bba036c0250d3a045405e806d001e045c08c836f14fe0f0c2da8c8a823301b401280bd022a003c0918117951229dc03d836f0f4229c208ac0250d3a009408a8417070200041bd80bd0ac2003c10085610232051c0958117200611da08bc12b0a2e1e8408b8a4e823307fc4cc4115804a1a7408a411787f6046208ac0bd004a01b408b81230a9e034c1be811512c9048e2b0800907860ef453a4117869a02f4012856100da003c54481170a9e298c3d385b51ca1045e544895d06fa13dc53840bd804a02f408b869d07020dd449c8517001e27c40008ea913f5045e012869d004a02f420b838100020dec1ba800f03ea045c54f82f912860efc1f78ce8822f281449d851706c902f6012806d001e271c05e80db138a1a7428b836f13863aa44e840bd80da009400789c7017a24cc76686250f4d02f61be869d138602f44e840db81b62712023c11706ea0e044c6403782460dec1be8932804b003c01b804706ea0dec000802502da066c1008aec8337108401c8ff7148105b645e89f1185227e2012c04700020dec01b8025001e05b475082010256155c48e85170e761b2c0a386e70c6607042788b07085a34aa0b6c047000200dc007816d153e280a0b6c037008e145c01285570002003c54f88bf22fa298c3ab4047806e0094036800f008e0294056836f14fa145c73680390eae285c718915f1d6902b6007816d015a2a1a0b6c039027610841f6413b94e23fdc50c40a5916e271c61489ce808f00dc0ae802500da003c1a68047070e02945438ecd0f4e38c42c540a5a2be3a7a023c03700da003c45b89c7139e381468d403780da003c01b804706f60df41b788a112c625744ad819b0a2632244a24047801e01b401b804706ea00041c0813b007202944a5812d8a2606ea052c12d014904ee1008996825b1d7428980390d9a2532052c8b1115200e47ec889e808f003c0368037008e029408bc96306ee29f2052c07b007202941bb81059d962512052cecb142d01ee53b837712b9011e007806d006e01b4007804700f60294056c20114e502963ae807b950e) (ReplayFast.packedGroup 6 0x24c00882e5001e2c4c05a8055083a183404081d909ba153c0de883501222eec623919f1ca61b62048c54f0ab602446ca85850c5242640638e55055902062a78081000a10ea05ac09300220b940078ce3211901562b08055001205541f98c8a80ab030405a805481830efc1e88154816b0f0c18b8a3481271a7c00180858022075c17281e11dd602062a7855b1cb20f8c5f6405593c624dc08e801593c60fec4d8400380221a7c040800300aa07640ed800f05ca352420e8401080e3bac00a818f0742342411490a305590056775855b0c1a153c0fa8def09ba0e8c6a982ad1ec2030400a822880ab0044172800f21060944775808521520152001c0b502521a7c77580030d3e3bac00882e5001e10740498533074215bc1568457214640fa094c0b500220b9434f8eeb0baa103a05ac01105ca003c34f841d0802101c04080b50386076c0ec8d810386101c77585d31aa2153c0fa8128816b101c05a8800812700440ed81c3001e1a7c172841d0802101c77585d31aa2024c19b854f025314ec1d7409381261a7a05ac2331dd602142fe85d300aa0d9c6e685e32132030404b858918ee354a040c00f0d3e0044172855b20a2101c03a81291a9202040ed81d91b023bac82b808d172a184c2b685e11a39020600782e51a9201d42ad88010492420c04085c70b9205ac0bb814b003e096c15582a9016a42a2094c00f00220b94828840700ea04b409481c303b6076411f8d8102f6052c00f825b01263d847938d528253003c0948010825b075c6b6407580ea359a094c2e50252053c6b64129801e369a093c3f90a79047672887a70e6a38c471c811c822f0044172800f083904161f988be82031d5c7ba85f881cf300437140cb866a13d2036c0771319016e10c88be806f307c26a87711a9500460078037019600ac23d8011083a0f6420180e701ba107c036805b1fd61ba43d68a31109e2a22073c4d91265032e00780bd8ba231543a68c50815324744588e6f11b501fe1f98eae80d322fc764889c80a320dc4da40378022003c01b802b083a0f64028806900fe01b4007808f8056425a036c5a711de01b4472407f806e00ac007841d00a2100403f8a1714fe28c4471407fa12e35f4477406987b2003c4b2895b0a9a39443d287ab1ba23a246f18dd31dce2514200895d1bae0e644ac40518d3e003c01b802b083a0f64094403780fe0144007869f0022023c01b82d3015201a46178e75017a10645e882c3189502a648a890d07e61a643d28de319ea3bac4884037811e01fc028800f0d3e004401b8215026a15c42e883c30c6633bc049c60d08ae40fa047c07f00a21a7c0088077131e26141f986990f4a378c67a8eeb131101fe028800f0d3e0044049807f015201a40478499017b31245b990a1020200d45cd819517d1023e03482d3185e39d45b98419011e06fc62540a983d62452049c00f0d3e156c1aa407f80ee229c4c782e11d1a1ea43bb8d4b192213044c485510add01de0f8877f07f21ca2028c69f00a201dc45e807f13f627c41f986990f521ddc6488eeb13e901de00880510126003c169807707f207c409384190c5d024e49d893907de3b343d3873502090146007801100a2024c0f589fa8127014401b858280ef00dc45a852b1191014644e893900a203240668499126101461fc8076806f07c4054401b860e2792008c03700560044028800f083a0f64201801b0ac240ec02d81290302024c47786b31511024e0498a3111c9006e00780bd01ba006c54c88ed00b6061451540bd939e237c4e840378d3e003c08b90d480372c2448e8a311499004601b800f00a204bc2b08011005610741ec805b00363cf40a6855b157a18342a78eeb01960aea02dca19144626b42a683c30d2e1792008c0370ab6016c0a690eb017a0042049c3c302721792008c00f029a3c344fb8f511b7614cc008874701cd016e028812f006e016c205800f0126290452583c30ba23f3408b8cfe81270fe464b8b8080b700dc007805100b6024c4f8807f0ba20fcc7608eaa812705342ad90eb01260b4c0f8813a812727dc40790e707de174467b405b801e00dc097805100b61064846405b9366156c0078d8e806f04bc028800f006e024c02d80dd150e2a641e1854d0056003c09e83d9025904f6422884913ed016e4e789d1138e375455e89c2806f04bc028800f006e037402d8aff1492050c57640d9a1ce071202dc051006e0374097800f01b204f40ae805b14ba0f0c1688cc482bb236c497814387862af4004413d81ba293402dcabd00b5036606e80d9027a05343c08f0d200606dc299814d157a18541888cad10d104f606e86ad14ba0f0c67540d9910622044fb8a4c806f014401b89f113f227ec2a28651117900de0078051025e04f406c803707d607c420c81278f0232ca06cc13d024e03647df82d103e2366206cc3eb01b1049e45a8127157a22ea09ec8bf101e20444da82d103e2157c4fb813b88323662097c051001e068c097802b211904be34f800f00a2068c20585d1022e3f34635412d8d2e0022036c54d0d2d0146007805102a20f6c6de847b1eae00ac34f855b0a9e045c0658b2d02fd0146828800f025a01b451189ad0d3e01442b084f7142904b6828800f00da00ac7e0841d0d3e01442b08203025206042828a2b14e904a64e888b71ca20b643d487771dd6)))) (q (q (ReplayFast.packedGroup 6 0x19cc8a285ed00d6144c2a3807700c2000c1748c5700f2391c3a987570eb202a46fc8e310eee25d45228699090e133c1ec8a170c3a00343638c7a80f303e45378950802b0154009807700c2144c1308949146620944118258802701cc007801507fe03641808647205a004a00ac07300ee018402a85610006003c00a8647184a01e428f8543127a353c4dc40d980ee018405ec055136202ee8c2893680f301e44d9893101271dfc1fc88ea80f302f41fe80ff0a5e44ec2844015802a020a03bc003001e131a02ac07700c201cc02a8003001e024c2ab8547063602ec0958e47200a1d4c3aa875702e22e0c3198df91ba2018c2e586931e0a14a403c86131d72339205dc54700723f7c4a6407780060ba4007847b00ed024e62b805480ef015473687571c621d4c6fc80730ce601842ab854700720c6c00182e9001e315c22080f90c66309c27a84870d32285c1ec807680ab024c289800300e60ba40078055057a018405d8411230a26d43fb8ec7135a2a7406c89b88177144c00182e9001e0af4498893b231e1d4c0a0893d0176156430082ad0bd630b2049c09300ab01cc00182e9001e44ac1ec80550c02448c30985130d321e9c39a865b19a2186467e405580060154007912b08020184091405580c2039c289800305d2003c20e8ee107b203fc7168055137103fe2898561127a193408940e78a26018428485d10cb61e146fc9009090d03662a18050818f070c06c407380e6000a028c0c70a2a159c3a98df9017a0142063c93b1d8a24c2060c54716b502f68528dec816f299449e40b587ee039c73940a98a26209c24381011041024617b83030736419c87c408f8c2e1482041c9b10bb227b2030c061000501de62382970362105202bc057135a061c4e3406792623e2449d405b9282265c1008980806f144c8be87530352271c8c789ac80670804565402b83ae3b343d38e390cd60fbc7d08e010c66172c1a84025936a24c461488b48023145c74a40038056003c001840301221072001c0030d3a003c012805b0056004404785d100da145c32d878d1b5600cc2e8807714d22bb2019ce4d027e414a008c0030056016c007869d20a200cc2018de9083a004417285d10d5e019c2c085871106410c673403380560534001869d00b600940078033006e369c53e40378056000c007802500b61a74019814d1b4e000c828869d139e2a1c6eb8b8d14e500ce0a6905100ee21dc43a8aed07e63abc26684d31e7a2bec57b808322da111c16786ef230206e2015c0030d3a00dc02d80330126003c012826b137a293441d82d90496213c3d486c10eee02a4510802b03ae03fc5ff84d30062295c21a8c348153082c05e4093801e0ffc23d809180220b9405e403380061a7402d8025006e003c52483f90066023a040c51308461474700406782b2100c0db900300ce3822034c4d70cf9019e33780670a45016e01284d51f021d4c3ac8df90eee1a646a58092804b000c34e802500d202d401b805b001e000c3e7891d07e6072442787a70f521cd43bb8081080605647048d21002206dc16485d10c3e17b476a866d0c6619744584081804a01a448e83f3109e1e9c71c8735016a0724007803700b6244c6ba802b11da075c1bf88b116823bec2e58ed280d300dc012805b00060f7482884010d3a244c4588abb0021016e001869d11b5009601b805b004a020400e815908061ec43d98011036e14340344081916a151c040402580b600dc0078003004a007408288bd117e144c42788030f5622dc70c81411186338c44e8145033d016e01b805b07fe0f740088e9d1169016e01b800f0006009400e8401117a23dc00840258f6e1ed445a88d1024e144c2a382591f8a227c26084c9099e236446b8025093500de0548d73006e02a402d8003019a1a743a88a02806f024401b40a9800600dc02d8091016a068c34e891d01522e340e440b580061a7446340918006003c1ff847b0ce6004416483fd0ba21a643d387a90e6a1ddc30f85ed220e18cc6d6405b8122000c00780b50a26068c60f87531bea05047c080e100b6230c26081530a8218040128efe816b000c01b83ff002202d43198c251d3a35bc26788c2816b144c2e88653183e1e12049c3d9002100de001869d006d024660f84d508b900de01b802b0122003c84b40378122003c6b98093006e27e2049c3f900650246001869d012225b47c388c6812322f462b8912810b431c294896e81033f7c469407d87f20e1202ac543099e3f12008c00f0535000e34f801105ca000c0eb80808007000c02a801105ca003c0428093057a01f44c18ad71cde28fa03ec00f00220b940488093057a01f40018055016e02d452740b780fa458c03e8091010a000c02a8999016b0ef42b085e48127021403e800300aa0044172800f212e02dc48f408580fa000c04880550022003c7cb85610bca02145668ad71d9a1eac6e98ee719c628fa042c3bd15de3e1c6718a4e80fb0154007801105ca01f2001c01105ca0214001409180aa0044172800f01ba425c497407da12e232202ac01100aa075c17280810d3d0156007801105ca015415e869f0a9e156c00882e5012602d408b8091177611847758d0f1bde0ab403e8268812318346dc84dd012102d602a8f970021024e02a801105ca0216007847a80ab1a7c042805481033bac04040558d3e) (q (ReplayFast.packedGroup 6 0x841ba912c8043000c01880211f2a00aa010c03107fe037400187d7034234e4239802080630374018836f0602191c1a24031807600c41bb80dd07ba0ffc00181730ce6155c2798441135e24d42db8519024a36e44ed403b806203741ff8377083600ec3398003009e016e20d805b00db01b4140828f187501b65ff82891815013e34585e310e500c601880dd0ce60f741ff8003094205cc03b8a2513a62de44b3403b8aae0e9c7e98b2306161a2c6c484f4806312b400ac3ff002a0dbc70780030f123c5433b919108522b4c20e81df05dd005601d8003002a1bb4018401580da005405d83dd136100c6027806d007600541ee837507fe000c2b083270e22311c5dd84ef1e1e1a2c346803101ca0f846a18d61093e13ac6258c4f09aa0ff445a406d9f2e013e036801500060f7402788b9135e24d458c8172809f000c177806d00760ffc039403b802a31fc01d8c7f1192135400188cd05ba41444df8795019a0ff435f877101f6037c683403b928631fc1ee9185137d005601c83ff000601c400a88cd1cda1d4c044837500761bb4018c8cd0e221a2c018403b91e21e545124031919a19cc2ab804f04160c9c27784150076300c6298c4d173611fc018408980063b5a03bcc03064e1c4414b8b73043a083c628875b1829005603883ff0006037400a837505de01ce001807280eb2e645ce8281172501ce2ab86730826013c812868b09fd005606e83ff00e2000c20e80150072101c2ab867315a61584376804f0d1634945978d4304c63a4c79d825f0bce0e941b18de1045607e411683b71b0210dc2758462803f05441bb83ff0c7e37a40018075232e007a038c0dd0aae000c33983ff06ee37a46408151007210747ab8bad00da01d41158407003f36041b5801f075a141c12f826280db0ddc00ac3ff002a1072030c3f101850176164816080b711340b040338c8236a4591402b8f060d0200ac00305dd004e13b876902dd003e09b9108801b054438b836280070174001807305d2003c01982bd0056005434e800d1076016c001807305d2003c15e80130d3a00344188a4d10660614335806d109d016e02e800300e60ba40078033057a00ac34e800d1076005403080130302016c737866b106e1fb43f7806d8f4a3a240368647205901b60eb80710121017600680730d3a00ac00182e9001e00cc15e806100da031c02e406d92c62a1c7378a2080bb000c03982e9001e00cc15e802b0d3a003441d80610ba201744a981cd149901762e8801500e6191c2ab800305d2003c01982bd00561a74006883b00c20c14009805b1cde463c3f7877105a63abc30f84c10bda451429c86711ce2078c39e864f18862694398808f1351016e8b18996806700ac01980151cba01cc00182e9001e075c2ab8647205a0c642bf862d2106022c2788247100201742284033801a01cc34e8061005600540098003001e191c019851722560f6434c87a70e6a38c40088a8714fa051c5a0887f0b96049471181651526018c3988f05152900ae00182e9001e11ec030801500e6155c323800f09ea04cc035800d0d3a01dc339801300060ba420e802b0612075c816839d073e0aa45d980b120ce389436381fd048d00ae019851722c600aa019c06d12c500ae0ab8a20802b0184001807305d2003c00a82bd00261a7400680890056016c5268ad510762a6a015c00305d2003c23d80158056018400980730d3a0034001800f00b6002400a803315aa3b3469883ef16821e9c53980558b9638e40718cb08067051c001800f22560f6422a402b80260034039869d001201dc030802b091228f2015c061001a01cc34e80131f0e458c4c6401580662bb2009c0730d3a00340098a0300060ba4007801513f20af44de80611cde250200ac0730d3a00340098a03002a000c174800f00c2250428b8d310056273a00ac061002601cc34e800d00060ba400789ed1406250454f89f9057a1aaa009c00305d2003c23d800d00e61a74030894100ee26f4001800f13f20fec04a877f139e1e9c39a8e390f463bec2e58aa6801b005402a8e4b0152015403080150a8e000c174800f00260af40068a968153315c00a4055801e000c1748073001a004c15e801500c201540548e6d0ea637e41fe8547090e20dc007864700d639742ab800305d20af450c882900e2075c71b8e850162046a054c5471cda1d4c0548ab512f238ec51a40a99cda1d4c6fc83fd06190056054801500c2000c03982e9001e004c15e8513001a02b44da8931109e1e9c3d587351c3200440a08115227626e2056c0a9002a0184001807305d2003c00982bd0a260034716893b231e1d4c0a0893d227604542e88145191902a600182e9001e004c15e800d00f70ff41f989b4802b018400182e9001e004c15e80bc8027003c006801300c200541958547007215840708ab50eae02b46008eb714810056001800f00e60ba4006801300c244ac1ec85130d321e9c3d587351c32050400a84c91d5e01e403d80a9139501e63238e22802b144c00a801100f2272c4ff80a9805627d203cd13b2246273200ac0ff224624fa009c513001a015400a80390a8e004c106401580aa018400680730006144c4f289e31016201c49b8d311d9a270c3d58a9d1c3205044f440139d96361a006c00305d2003c23d8015002601cc3238c250aae003c27a8133024a) (ReplayFast.packedGroup 6 0x4c400e8021003e05cc2e887111b4a3142028c03b006e033c55080330672013e466803b006e00cc16b815b019e2a8451780090aae2ae48288596807700dc01982d702b600e4006803b144e289446685571bae28a433984410c661a441c48e230dda13d42c285e320f6382c20b83288077315c0194037819e00dc01982d702b600ec0278aa912e6014401b80cf009e2aa401d89730a2e015447d80571a7e05ca02bc2d702b60dec049405585ae056c1c9837b0a360fe4200877f15621e9c02a8b4080a328bc0c0831b016a1c1c372404f807600cc02780dd1cda1d5c01c85571cee298c4a3404f806600ec01c8e6d0ea637e401b89690d2a289a01dcb8d119900de067803b05ae056c00680371d7628ba01bc2d702b600341ed8973006e39bc558403b85ae056c006836f006e2ac401d804f145e100c838404f81921d4201dc2d702b600dc01d8403094500ee01b8d6304a600cc16b815b001a2ac40c2836f145e013c01d8abf07ea19ac4278e6f0f4a25cc744815107360bdc1b4850b156616cc25f403b85ae056c0068a2f156239bc01d8972809f358c5588ab30b660fd44278e6f0f5625cc6e9815100762afc2ae84bf0a16017c82e8d4111f500ee16b815b1e5212b447d403780660b5c0ad800d019e0b5c0ad8677145e458c3b58972806700cc01b84ab135d00de1fe8033806e00ec006851313aa01444d78149006605cc2e88e951c0202043c285290992133c07581ad13ba451c4ed403380760034027893500660bac1c08087119a14940378800809f00ec00689d50066013c4d7805181ae00ca027c1470a262d1c17a881b02be1e343848e950f46348c77d806302e6172c07b81ef05d6420201dd151006f033c4ef4033819e277c28988b90066276c26882b50ea637e401b815b001a1dfc4ea4037819e3c62019c8cd006615640cb86d28067277445c80d1019e277c2658a5f08b900c669781aa805f155c2ff4025838e3eaa010c15108922d4c0108151089214dc29a80250c9e15f42b9801d171a000c1bb9031001a0ffc1d6836b05323ddc2e2802e80430094327857f02a22e34010800306ee12b401890d306d207ec1774031895a000c1bc82ee805f2ca480f8b2a80570f341dd83c513f900960a880250a4a00ac224864f02a200bc1b4836b168600c40b985d3167100c658f8b3316620e746d0402f8c9e36cc0fd811f204a05ca015c37700410096001802182a22d4c224401d8aae05445d6401b8072002200ac3fd136d003e007828f051a2e8a007cb930526302a006c0dd001a0ddc1b7801500061584007801b0072151c41e80711fee1084514401b801a0ddc00780150006275c49a8e6f135e035c001800f001a0dd40b981a91171003e1a68015001a0dbc1bb8375001e158400d89c301b6271c05283bb00ba046200dc01b002a00341b7837706ea003c165819d001a0dd41bb80150ac2064401580c91d75006e00a800d06de0ddc1ba800f0062015c16d801b02c20eec05d401b936a26c41dd82db02c1003e20d85570006123403b805b02c23014345803b1c4629e47ed400d80360034175841d07b2037400d8021004a003408382eb003a00540018557001e019c01783c11c96022a017c6470aae2cd4618831f18461a241368271180a2e740ee916109ea3454230848a801f00dc0178c31009e00cc007404f885e081a017c3c10e4a3adc51a400f8d22197c8d080c1063e0f0451a400d81ba00942ab8021003a0054001800d009e014420c802f079a2cd40078557102a1c445dd80611e9a0bc2028c00300ce191c20c8e232015013e00a80dd00360084012801d0aae000c20e804f0c8e397403380510442032c1b140518696349413b80510d121aa43b44067a3421c32028cd2502de1a24354404f8aae00bc01bc6ed079a1c44019cb35001f1a2c160831e801b009406e8b8d0aae0544007801500360074010885100661074115800c8067000c2928b8d083200bc13c8032805f16ec0274025805e12b40128015003a00c2017c015003a00940188015003a00944da88bf003601ec2b58d65140227fc0468396804b008400e80dd002a3f7c28f86f7077600bc1f9884f0f5638642898025171a45f445d4025843200940428066805f0fcc42787ab1c323e0426080211fbe147c37b83bb0a86007400d80dd0ac2041c05180830c8e01ac54e8513137239bc05b40218006007401089af002a275c00d8e6f0ea224d406681071171008600d801d0a8e000c00a8f6f156a28a40708eb70ea625ac3ca810711e5007600d840302b2007400a8003036e03240288021005e275c49a8c29117100be1668037117e00bc5484037859a00da028cf97003500ae6a2801d002a0144015893f1276132403f4051938e00de1f9866b04aa0b12015cd45003a00540088785033a316c500401b81ba006c00a840302b20074001852d036e062c3578d2105de10cc06b8103172e1a2c01586ba80370054044801b095a144c02b85d100f601447e385430022194c0a2893c8037022400a801b006e144c45a90e1116d006e0448015136a006c49d807b1c59006e044801500362e3406e408b98ae2532044c5470006128416340778a8e0f341e081988077155c3448da1007501ce3fa826f0e2501c67c98946809f28d440e890080772c7c6ab4031936a461449d402185d60af200ac01507fe))) (q (q (ReplayFast.packedGroup 6 0x3b481f8e23085a248404985ed0086006c2df818d0ce63cec233806d07ba243a036c54b0efe1e9438c8481098215ba021c8c101da3a6c6ca85570272003402185bf00e60bec48740439b2a04e400681330126388c490854b0f8e40fc0218557030a13140698923121e020c26e830500da12f4344810300f5024e71189210a961f1c6ca903f0086155c69c8691122e14e40c2801b098a04cc49180831a75006e48183bd003501be33980ae80d703ac547406980d201ac13f8293198101ae5d8827d020101a66618bc304f633c202dc3bf07a227f202cc7531abd003602c8003001a22cc33084af1139003602d889f05ae22ac34e88b1001a45ca02fce230d1601a202dc89d05ae00e4455869d1161016616b88aa808b08e4176402980ba299a002c00305e5000600180011c7a031c02e80748003000400180a7202a031c02e80890b560014347868b2016017c022809306f600a439f4045808a0222014c003201602240498059011200a4001405988b2115c088824f00b2016a02fc003018e18c405480a7019602242d585df00bd016e035809d00de03e40c9400180ba000c80a805b0abe032c05480a7018e02242d580050002017c05b841d0d1e04140d782b6820b0b3460e827b1779031e00180c7007a40542d580cb016e005c033808b012e026c59e8f3a818f3ec4001901500ba2cc434786890d16031c27a4103907202da080ccf104fe2f0202ec41b00b9036672e80da811f3ff42418495012e345434480d8808316ac020808e802b0f9c00a40018002000a07fc43d000502267e9808881fb0b6407e407f95a601fa07dc0030d4900c61fe80310d31028605088c080eb03ec03a8287050503ee03a8c31051a2ffa07cc121068d03ae01c89c8805700ac07583c1076a279a07bcaf5007227ca076c92500722302036c55f00d903ae16b8ace81cf13ec5a740e58792193c6ac402984d600a2071c26b154903861358b3e805f09ac6c1401f805e007a005c00b003d000e001801e81bf09ac70e40dd84d6117a06dc26b098501fe03f801e80f701ec00f40d984d6372a06bd02d003d033e1358168819b09ac8b0401784d6005a065c26b1695031e1358cf8818b09ac18e40c384d61672060d123003d02fe1358e1e817b09ac8cd40bb84d6368a05bc26b1d3102d613585b0816309ac16f40af84d617a2056c26b1f9d02ae135842e815309ac6c540a784d6432a052c26b20c9028e13585b2813f09ac3c1406180c2007a04ac2a5003d024e13581ec8123075c00f408f84d607a2046c26b05dd022e13580c481130aa400f408784d61812042c2e7003d01b60ac84488097154c348402986821212000c235047a08ec111820b06f60dd4000826b0b620c4c20b806d18be322c5ba83b119aa3294014804b069e07dc393406d999633a415c8cae80030dec000826b07760f3c1e686ed1409001e5cc828917450016002868b000616bc76f806d003e31245cd829318a500160018783000a16ac0f4804109f1001603681c300063b540028edf0ae615d42bb80070832021c3398085170a0eb2043c003003e099c3b640078006007c0028edf0aea15cc2bb800704ce0152003c1c30006007c3398085170a0152002c0050076000c3c184f9008207a42ba820504ca027c41c86b4800b3b5400280030f06106427c83351fe2000c00f8b3b172d0016001801f03421b140028497172d001600181e5000e00140f385770aea068476a8673010e0c541ff9044810f19cc001902680db000c21f8783042213e202dc67300b500960368c61180a0a14618400b80160092042c00b0365020e00581828103002c0dc407f8016164a03dc00b1c4901de005838a80e7002c1d4407180162a72037c00b1dd901ae0058d8080cf002c76d406380161d0a030c00b0bf5017e005858e80bb000c250801e809f0c6c027405785ae2942007c00f064900d601a916880a30aac591801e803314c4807400b81da1574005855700321a740288819001a203402b87f90e9e3a9c40887b31d9a1eac70c8d1b105e1f4202bc0510032002c34e8819001a0172028c00b0aae109c02b84f10c6601442a38fbb09820b8a02bc0510072002c2138057024a13e4319805f13d61f4a02fc00b084e015c09284f90c8e0064028800d0a2641543ef8ff710b5015e02b80510072006400688271d3e1f4a02bc01900a200342898003003e002c07684271ebe415405380ab015e1f046c2887080a3002c0288b8d0821014600580190d3a000c00f886d009f0f3400440198016155c2138019009e0b5c415874f007221ec343902b111e04e4391801a809f013c208800a809f002c2ab80190ff21d3c4088813171a3b44405401983464564203400b82ce15e402885870c06002c2138019009e40ac687805705ae224c4458ddf102501460769115009f1a9c005c00b01ba000c00f85870af2182c564804f1136206444a83d30a05013e2138817009d002e00180ed084e002c2c380190af21554028805f017d01462c3857900a1017e3028cfa80a31554028405d92da203202dc40110c9015e16b87c880ab01cc18f40518c0a4622027c58700320994019403b84e60ab400f403780060b3400f4033855e0f8400fc8cd0076033c0278033003e3e1c554401f80660b5c0ad803b006e033c5508009157219cc42a855700a225cc1bb8dbd0a4a) (ReplayFast.packedGroup 6 0x1cd435b84fd09b6020c00780870032002c16c873700be025200cc2d7001e021c32d85cb17f9003e26480d500c9001e003855300c1001e22c856f00c1000e0148003000e006404c8021001e037a00cc0190007000c05585570ce6006c2d58e5d004a1c7c23c8774804b033c001c029000600ea00dc0290112000e7d8800f0036016c72e8002804300ac010800f004a03cc7fe4025804200a4012402b806600860158029004200ea015c0210052001c0108029017a03aa010c00f1cba000c007800b05ba008401487f48043003c14e401b9ffa003e014802d00aa00b401b800f00520082007c02d006e00a4059800f004a006c037833d011a30ba00dc02d003300a402a400f806e00a405c802d0166003c017806e801f00dc01680290aae014400d80b50d2234e400c802b021a003a017c0ad004900b601b802f0d1200dc2ab803d03860a9c038802c807b00a459340378052001c01485571cba036c01d4033805201d2017c099019d00b601e8e5d019900a603580288047133426982d7014100865c28024803f35c4005401385ae01da007c01301da003c0108897003d0086076800f18c60d6c010831f0b3e008a010c013001e03b400fc0e108c9003e01f8021001e004c01684651cba139400f9014805b008400780cf0156178c05f80bb0d1e038c59a871e80432e740108276804702dc02d802e801f003c010c023002603b40108bc5007e00b42328239016201045c88bc116d60cbc5e580a5009e014c5df847d0cf21662016c4c101da0b240e580230bda008414a86f90ee61882010c0ed0046008401b801301da11942d580290212139405b8bdc80432dd401185ab0096004c078800b004200b423284e5016e305c15f8cc6805b008c01b80ec8043008c456868f0041008e5ba804b002600cc0768c6108ca008c01484df0c26340a011c02901de042426f8443005a1cac35e804717b62f5c10b8022808f00b439586bd0092082c023404f8a4e13a46c84033806603b2025c0ed0442011a019c239008d004e01f80ed0026043c00bc60d00c1004e030804f0026019c076804b0ce6005c04f823909d2379464d40178066028c00b406780a6004c6308e41018d013e009800f0026318402780c701da027c11c8067011601a464d408b81ba01a6273805280cf027c076801300d1013e02786470169013e009800e802f31841488bc88027005c02780130b5210d407680b7013e08d4679404f8b5203b421a9034807f00a40764017807e124c2d480170116025c04d90150196019c02740f39f62016a076c2cd1861031e16b80c681131a3c044406f8ab201bc3484069806608d403440eb822203cc005408d98a60a24624408981122c7c06d400b85ae002a042c2d70119013616b8084800300040264037800200da005c0010015039e000824481cb000407b402b800200aa02bc00100ad038600080e0802b000400a40d980021822069c00104110346000810a818f000423640438002010a062c0010481030e0008d9c815f00041c140a980022232053c0010fd102860008b0a813b000456c409580022bc2049c0011411023e000899c811b0004529408780022bca042c0011335020e000898681030004580407f800227ca03dc001140d01de0008a4280e70004204406d80020b5c58140658302151c03281a509fa140479f8564806b111c26e8d3b097a36d423a86110b82020401a838e80d700048ac403186fe003200ec0d50061003616b8001003a01ac50d800d18ae272200ec0010d4232fc00082d71cc6239c54684cd003a2a2c271800105e60b643098ce0803b11f4000806d05ae2a34731801d11ce0bcc16c861301a22ef42768bd880db000416b89c880bb0004350405b80021a9402e805b09261a2c81f406180021a9202dcd2500b50176009805b9dd603ea010c5ab01b20082029c0010d4d013e72e8f3a800b0234002404387720ecc021404d85ae459a023c05d05d9011604282508087016c0268a0a806f011404a40218bc6021a001c03d0b56023a000c05d006e0084000809901fe179c61e40018042017400180550002123c0218c31164a301461182a718ba10ac1138046808701740018055004209d4331804304de3082021c05d0006015401082a700860894609804f01862f3a027c05d057e3072021c00300ba008402a8663054e010c11384b700a5010e12784311879008602e8003004200ee01d8043050e09ec60e4043a09230c201dd01717310086001805d163a001c03a88ad0006007e34780da800f001c6308c3b050e2e8a003c01f0526001a00fcc3105162e7200ecbd511cd006e062803a801b0b5c547400b8d4a002c00d800d11aa458c460400b8d42154c77586790ab6158446087c722f6240c004804f077a245c339801f1caa010c3f3801d004201840058d39006600ec3cc8237046a3d5a021c6a1121e01cc036401b80fe2304021801b122d010e03d890f118200e407687c7120600241e889270ce61dfc02187a70c661cd4691800d00ee01ca03fc0ed0a9e230401c81590106245c0c68e6b080a01ec4818009009e0f4449380430c7a19cc00f80e500fd020e460801b803601ee3508647008501ce2a7856f1242243c2a788c109ba248c358892722f6240c05085bf0ce63e1c46a818d029a14ec073838280db23040218f8711a9010e2ab88c10abe)) (q (ReplayFast.packedGroup 4 0xb5c0048013011e0004030800507e6213c57187a70e6a0174008800d06e20244323903f01ae001c0ac860d08ae0934022836103f203d2009c001000a0dcc00182d7001202a4031800b0026008c41b87a90eee352c0184013800201e402e40098e720182000c039000600141ee801300020022009c061000a0f7401c8009197e010a001c06100060172007c4e90015000e2a980031ab6007a001ceeb0006007402b400385ae01742a98005001e074c04083f3109e1e9c3d487350d821bec3bb8003009a15bc260837f1d5e0032001c0050aa6000c008800d06e2024407e8d5b0015003e2b0800505ae002404e83bd07ba0202002c00f000a018403982d707f201742a987471ab6184c07480d317bd00160358061001e017400c8013171a003c030806b00ba002c00c8013029a156c06182310aa615bc259800305b202bc61e8c55183600140628235048607c40f98b7d181a009c63940198aa60bea009c77f0f521ddc36087410aa6002c16c82d7014e004c00c808f1dd6013401a84d31581006616c8bb909520132009c2d709c61374026807d011d003e16b801901b203940078013012a307c02c401980ba154c6ad8eeb00160b5c02e80951ae232fc043400f85ae03640728013001e021c02e8003018234f400580c909aa0b5c2a385690eae) (ReplayFast.packedGroup 2 0x2e018400784dd09c60b5c0028009000201f4253800700060f7400540018002039a005c00101a100260008092800f000403f4005800201ea001c015000301840008e631ae6002a000c05d0002000c65f80848003000c002800900020f7403640018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26208 : (runProg 6 (evenMask 217) (s26208,get4 s26208 0) p26208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h87 h94 h100 h106 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u36 := (R u100 Z1837 100)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u107 (R u106 (R u100 Z2270 100) 106) 107)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s26208 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4130 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),(R Z5141 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1601,(R (R Z7296 u16 16) u80 80),Z1601,Z1601⟩,Z2780⟩,⟨⟨Z181,Z4534,Z181,Z181⟩,⟨Z1106,Z5363,Z1106,Z1106⟩,⟨Z1964,(R Z7414 u94 94),Z1964,Z1964⟩,(R Z3181 u64 64)⟩,⟨⟨Z380,Z4827,Z380,Z380⟩,⟨Z1281,Z5709,Z1281,Z1281⟩,⟨(R u43 Z2223 43),(R (R Z7773 u55 55) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3564⟩,⟨⟨(R u45 Z622 45),Z4986,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1456,Z6781,Z1456,Z1456⟩,(R u113 Z2513 113),Z3847⟩⟩,⟨⟨⟨Z35,Z4192,Z35,Z35⟩,⟨Z1016,Z5203,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z233 65),Z4735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z5438,Z1131,Z1131⟩,⟨Z1995,Z7493,Z1995,Z1995⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z449 65),Z4860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1314,Z6052,Z1314,Z1314⟩,(R u45 Z2306 45),Z3618⟩,⟨⟨(R Z697 u16 16),Z5019,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1506,(R (R Z6926 u16 16) u80 80),Z1506,Z1506⟩,(R u113 Z2550 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4286,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5247,Z1032,Z1032⟩,⟨(R u106 Z1777 106),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u106 Z1777 106),(R u106 Z1777 106)⟩,(R u106 Z2982 106)⟩,⟨⟨(R Z295 u78 78),(R Z4758 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1162 23),Z5492,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2049,(R (R Z7588 u28 28) u94 94),Z2049,Z2049⟩,Z3395⟩,⟨⟨(R u43 Z516 43),(R Z4916 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1353,Z6304,Z1353,Z1353⟩,Z2329,Z3684⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5073 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1527,(R (R Z6992 u28 28) u94 94),Z1527,Z1527⟩,(R u113 Z2612 113),Z4004⟩⟩,⟨⟨⟨Z139,Z4430,Z139,Z139⟩,⟨(R Z1089 u87 87),Z5315,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R (R u100 Z1887 100) u108 108),(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R u100 Z1887 100) u108 108),(R (R u100 Z1887 100) u108 108)⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z341,Z4786,Z341,Z341⟩,⟨(R u56 Z1220 56),Z5627,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2084,(R Z7675 u55 55),Z2084,Z2084⟩,Z3462⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4945,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1397,(R Z6569 u94 94),Z1397,Z1397⟩,Z2435,Z3765⟩,⟨⟨Z926,(R Z5100 u78 78),Z926,Z926⟩,⟨Z1578,(R (R Z7173 u16 16) u80 80),Z1578,Z1578⟩,(R u113 Z2713 113),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4139 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z988 u87 87),(R Z5150 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z7302 u16 16) u80 80),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u100 Z185 100),Z4558,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1110,Z5371,Z1110,Z1110⟩,⟨Z1975,Z7429,Z1975,Z1975⟩,(R u128 Z3186 128)⟩,⟨⟨Z389,Z4833,Z389,Z389⟩,⟨Z1287,Z5745,Z1287,Z1287⟩,⟨(R u107 Z2237 107),(R (R Z7791 u55 55) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3578⟩,⟨⟨(R u109 Z657 109),Z4994,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1464 u124 124),Z6804,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2517 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1020,Z5211,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7328 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2924 113)⟩,⟨⟨Z249,Z4740,Z249,Z249⟩,⟨(R Z1142 u94 94),Z5449,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R Z2020 u47 47) u55 55),Z7507,(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,Z3317⟩,⟨⟨Z470,Z4878,Z470,Z470⟩,⟨Z1325,(R Z6092 u55 55),Z1325,Z1325⟩,(R u45 Z2311 45),Z3637⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5037,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1514 u94 94),Z6934,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2554 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4296,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1037,Z5253,Z1037,Z1037⟩,⟨(R u107 (R u100 Z1818 100) 107),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,(R u106 Z2992 106)⟩,⟨⟨Z300,(R Z4766 u78 78),Z300,Z300⟩,⟨Z1201,Z5591,Z1201,Z1201⟩,⟨(R u56 Z2057 56),(R Z7609 u55 55),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3432⟩,⟨⟨(R u43 Z531 43),Z4924,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1358 u94 94),(R Z6340 u55 55),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2337 45),Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5078 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1532,(R (R Z7006 u55 55) u94 94),Z1532,Z1532⟩,(R u113 Z2617 113),Z4012⟩⟩,⟨⟨⟨Z158,Z4450,Z158,Z158⟩,⟨(R Z1094 u87 87),Z5320,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z7371 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R Z350 u87 87),Z4791,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1241,Z5655,Z1241,Z1241⟩,⟨(R u100 Z2093 100),(R Z7697 u94 94),(R u100 Z2093 100),(R u100 Z2093 100)⟩,Z3467⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4954,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1410,(R (R Z6715 u16 16) u80 80),Z1410,Z1410⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3803⟩,⟨⟨Z932,(R Z5119 u78 78),Z932,Z932⟩,⟨(R u63 Z1582 63),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u113 Z2725 113),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4148 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z5185 u78 78),Z993,Z993⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7307 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨Z194,Z4572,Z194,Z194⟩,⟨Z1114,Z5390,Z1114,Z1114⟩,⟨Z1986,(R Z7445 u28 28),Z1986,Z1986⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z400 u80 80),Z4841,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1301,Z5830,Z1301,Z1301⟩,(R (R u107 (R Z2241 u105 105) 107) u108 108),Z3596⟩,⟨⟨(R u109 Z664 109),Z5002,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1468,(R Z6908 u94 94),Z1468,Z1468⟩,(R u49 Z2524 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4234,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,Z5220,Z1024,Z1024⟩,⟨(R (R Z1755 u36 36) u42 42),(R (R (R Z7334 u16 16) u80 80) u94 94),(R (R Z1755 u36 36) u42 42),(R (R Z1755 u36 36) u42 42)⟩,(R Z2942 u105 105)⟩,⟨⟨Z276,Z4746,Z276,Z276⟩,⟨(R Z1147 u94 94),Z5459,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2026,Z7514,Z2026,Z2026⟩,Z3327⟩,⟨⟨(R u106 Z489 106),(R Z4904 u78 78),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1336,(R (R Z6244 u16 16) u80 80),Z1336,Z1336⟩,(R u109 Z2316 109),Z3651⟩,⟨⟨(R Z772 u80 80),(R Z5060 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1518,(R Z6961 u28 28),Z1518,Z1518⟩,(R u113 Z2558 113),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4338,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1041,Z5269,Z1041,Z1041⟩,⟨(R u100 Z1866 100),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u23 Z310 23),Z4772,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1207 23),Z5600,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2064,(R (R Z7649 u28 28) u55 55),Z2064,Z2064⟩,Z3437⟩,⟨⟨(R u107 Z548 107),Z4929,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1382 u28 28) u59 59),(R Z6416 u94 94),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,(R u109 Z2357 109),Z3756⟩,⟨⟨Z905,(R Z5086 u78 78),Z905,Z905⟩,⟨Z1538,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1538,Z1538⟩,(R u60 (R u56 Z2646 56) 60),(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z173,Z4484,Z173,Z173⟩,⟨Z1098,Z5341,Z1098,Z1098⟩,⟨(R u109 Z1924 109),(R (R Z7384 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z354,Z4800,Z354,Z354⟩,⟨(R (R Z1251 u87 87) u120 120),Z5664,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R Z7737 u28 28) u94 94),(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R u106 (R Z2202 u105 105) 106) u108 108)⟩,Z3496⟩,⟨⟨Z605,Z4959,Z605,Z605⟩,⟨Z1441,(R (R Z6767 u16 16) u80 80),Z1441,Z1441⟩,(R u49 Z2505 49),Z3826⟩,⟨⟨(R u23 Z941 23),(R Z5127 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1586 23),(R Z7193 u94 94),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u56 Z2748 56),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4172 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,Z5197,Z1001,Z1001⟩,⟨(R u128 Z1660 128),(R (R Z7312 u16 16) u80 80),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u56 Z2853 56)⟩,⟨⟨(R u65 Z226 65),Z4668,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,Z5410,Z1124,Z1124⟩,⟨Z1991,(R Z7453 u94 94),Z1991,Z1991⟩,(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4851,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,Z5984,Z1306,Z1306⟩,(R u45 Z2298 45),Z3613⟩,⟨⟨(R Z693 u16 16),Z5010,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1490,(R (R Z6920 u16 16) u80 80),Z1490,Z1490⟩,(R u49 Z2530 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4262,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,Z5239,Z1028,Z1028⟩,⟨(R u106 (R u100 Z1771 100) 106),(R (R Z7338 u16 16) u80 80),(R u106 (R u100 Z1771 100) 106),(R u106 (R u100 Z1771 100) 106)⟩,(R u60 Z2959 60)⟩,⟨⟨Z286,(R Z4753 u78 78),Z286,Z286⟩,⟨(R u23 Z1153 23),Z5471,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2043,(R Z7537 u94 94),Z2043,Z2043⟩,Z3352⟩,⟨⟨(R u106 Z501 106),(R Z4909 u78 78),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1343,(R (R Z6264 u16 16) u80 80),Z1343,Z1343⟩,(R u109 Z2325 109),Z3677⟩,⟨⟨Z776,(R Z5065 u78 78),Z776,Z776⟩,⟨Z1523,Z6976,Z1523,Z1523⟩,(R u113 Z2602 113),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4423,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1067,Z5290,Z1067,Z1067⟩,⟨(R u100 Z1876 100),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u100 Z1876 100),(R u100 Z1876 100)⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨Z330,Z4777,Z330,Z330⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5609,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2077,(R Z7656 u94 94),Z2077,Z2077⟩,Z3455⟩,⟨⟨(R u107 Z557 107),Z4939,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1388,Z6480,Z1388,Z1388⟩,(R u109 Z2363 109),Z3761⟩,⟨⟨Z921,(R Z5092 u78 78),Z921,Z921⟩,⟨Z1572,(R Z7115 u55 55),Z1572,Z1572⟩,(R u49 Z2688 49),Z4072⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4514,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1102,Z5355,Z1102,Z1102⟩,⟨(R u109 Z1936 109),(R Z7401 u28 28),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z3158⟩,⟨⟨Z372,Z4806,Z372,Z372⟩,⟨Z1255,Z5685,Z1255,Z1255⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R Z7745 u28 28) u55 55),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,Z3528⟩,⟨⟨(R Z615 u108 108),Z4980,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,(R (R Z6773 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2509 113),Z3830⟩,⟨⟨Z970,(R Z5133 u78 78),Z970,Z970⟩,⟨(R u63 (R u23 Z1590 23) 63),(R Z7261 u94 94),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,Z2768,(R Z4124 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),(R Z5143 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1604,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1604,Z1604⟩,(R Z2781 u120 120)⟩,⟨⟨(R u100 Z182 100),Z4536,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1107,Z5365,Z1107,Z1107⟩,⟨Z1965,Z7419,Z1965,Z1965⟩,(R Z3182 u64 64)⟩,⟨⟨Z382,Z4828,Z382,Z382⟩,⟨Z1283,Z5710,Z1283,Z1283⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R Z7779 u55 55) u94 94),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,Z3572⟩,⟨⟨(R u45 Z627 45),Z4989,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1461 u124 124),Z6788,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2514 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4201,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,Z5206,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z237 65),Z4736,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1133,Z5443,Z1133,Z1133⟩,⟨Z1996,(R Z7502 u28 28),Z1996,Z1996⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R Z455 u105 105),Z4861,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1316,Z6056,Z1316,Z1316⟩,(R u45 Z2307 45),Z3619⟩,⟨⟨Z724,Z5029,Z724,Z724⟩,⟨Z1507,(R (R Z6928 u16 16) u80 80),Z1507,Z1507⟩,(R u113 Z2551 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4293,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1033,Z5248,Z1033,Z1033⟩,⟨Z1784,(R (R Z7345 u16 16) u80 80),Z1784,Z1784⟩,(R u106 Z2989 106)⟩,⟨⟨(R Z297 u78 78),(R Z4760 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1165 23),Z5587,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2051,(R Z7593 u28 28),Z2051,Z2051⟩,Z3399⟩,⟨⟨(R u43 Z519 43),(R Z4919 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1354 u94 94),(R Z6312 u28 28),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 Z2331 45),Z3686⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5075 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1529,(R Z6997 u28 28),Z1529,Z1529⟩,(R u113 Z2613 113),Z4006⟩⟩,⟨⟨⟨Z141,Z4432,Z141,Z141⟩,⟨(R Z1090 u87 87),Z5316,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R u100 Z1888 100) u108 108),(R (R (R (R Z7367 u16 16) u55 55) u80 80) u94 94),(R (R u100 Z1888 100) u108 108),(R (R u100 Z1888 100) u108 108)⟩,(R u45 Z3113 45)⟩,⟨⟨Z344,Z4787,Z344,Z344⟩,⟨(R u56 Z1221 56),Z5633,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u100 Z2086 100),(R (R Z7688 u28 28) u94 94),(R u100 Z2086 100),(R u100 Z2086 100)⟩,Z3463⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4947,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1407,(R Z6588 u94 94),Z1407,Z1407⟩,(R (R Z2456 u47 47) u64 64),Z3771⟩,⟨⟨Z927,(R Z5115 u78 78),Z927,Z927⟩,⟨(R u63 Z1579 63),(R (R Z7174 u16 16) u80 80),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u113 Z2714 113),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R Z5155 u78 78),Z989,Z989⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z7303 u16 16) u80 80),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,Z2785⟩,⟨⟨(R u100 Z186 100),Z4560,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1111,Z5374,Z1111,Z1111⟩,⟨Z1979,Z7430,Z1979,Z1979⟩,(R u128 Z3195 128)⟩,⟨⟨Z391,Z4836,Z391,Z391⟩,⟨Z1292,Z5761,Z1292,Z1292⟩,⟨(R u107 Z2238 107),(R Z7805 u55 55),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3579⟩,⟨⟨(R u109 Z659 109),Z4995,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1465 u124 124),Z6824,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2518 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,Z5212,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7329 u16 16) u55 55) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2928 113)⟩,⟨⟨Z261,Z4741,Z261,Z261⟩,⟨(R Z1143 u94 94),Z5452,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z2021 u47 47) u55 55),Z7510,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,Z3322⟩,⟨⟨Z471,Z4881,Z471,Z471⟩,⟨Z1326,(R Z6132 u28 28),Z1326,Z1326⟩,(R (R u45 Z2312 45) u47 47),Z3641⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5049,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1515 u94 94),(R Z6937 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2555 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z5256,Z1038,Z1038⟩,⟨(R u107 (R u100 Z1819 100) 107),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u23 Z303 23),Z4768,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1202 23),Z5593,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2058,(R Z7634 u94 94),Z2058,Z2058⟩,Z3433⟩,⟨⟨(R u107 Z542 107),Z4925,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1359 u94 94),Z6356,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2338 45),Z3722⟩,⟨⟨Z883,(R Z5080 u78 78),Z883,Z883⟩,⟨Z1535,(R Z7007 u94 94),Z1535,Z1535⟩,Z2628,Z4024⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4451,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1095,Z5322,Z1095,Z1095⟩,⟨(R u45 Z1898 45),(R (R Z7372 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z351 u87 87),Z4792,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1244,Z5656,Z1244,Z1244⟩,⟨(R Z2099 u120 120),(R (R Z7733 u28 28) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3491⟩,⟨⟨Z593,Z4955,Z593,Z593⟩,⟨Z1411,(R (R Z6732 u16 16) u80 80),Z1411,Z1411⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3810⟩,⟨⟨Z933,(R Z5120 u78 78),Z933,Z933⟩,⟨(R u23 Z1583 23),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2726 113),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4152 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z5193,Z995,Z995⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7308 u16 16) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨(R u1 Z200 1),Z4584,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1115,Z5392,Z1115,Z1115⟩,⟨Z1988,(R Z7448 u28 28),Z1988,Z1988⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4844,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1302,Z5845,Z1302,Z1302⟩,(R u60 (R u43 Z2248 43) 60),Z3598⟩,⟨⟨(R Z665 u78 78),Z5004,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1471,(R (R Z6917 u16 16) u80 80),Z1471,Z1471⟩,(R u49 Z2525 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4236,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5235,Z1025,Z1025⟩,⟨(R Z1756 u42 42),(R (R Z7335 u16 16) u80 80),(R Z1756 u42 42),(R Z1756 u42 42)⟩,Z2946⟩,⟨⟨Z277,Z4749,Z277,Z277⟩,⟨(R u23 Z1149 23),Z5465,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2032,(R Z7523 u28 28),Z2032,Z2032⟩,Z3328⟩,⟨⟨(R u106 Z495 106),(R Z4905 u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1337,(R (R Z6248 u16 16) u80 80),Z1337,Z1337⟩,(R u109 Z2317 109),Z3671⟩,⟨⟨(R Z773 u80 80),(R Z5061 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1520,(R Z6962 u94 94),Z1520,Z1520⟩,(R u49 Z2578 49),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4340,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z5270,Z1042,Z1042⟩,⟨(R u100 Z1870 100),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z315,Z4773,Z315,Z315⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5601,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2065 56),(R Z7652 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3451⟩,⟨⟨(R u107 Z551 107),Z4932,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z6440 u55 55),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,(R u109 Z2358 109),Z3758⟩,⟨⟨Z906,(R Z5089 u78 78),Z906,Z906⟩,⟨Z1539,(R (R Z7060 u16 16) u80 80),Z1539,Z1539⟩,(R u100 Z2664 100),Z4056⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4488,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1099,Z5347,Z1099,Z1099⟩,⟨(R u109 Z1925 109),(R (R (R Z7389 u16 16) u55 55) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z356,Z4802,Z356,Z356⟩,⟨(R (R Z1252 u87 87) u120 120),Z5665,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R (R Z7738 u28 28) u55 55) u94 94),(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R u106 (R Z2203 u105 105) 106) u108 108)⟩,Z3498⟩,⟨⟨(R Z612 u80 80),Z4961,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1442,Z1442⟩,(R u113 Z2506 113),Z3827⟩,⟨⟨(R u23 Z953 23),(R Z5128 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u63 (R u23 Z1587 23) 63),(R Z7229 u94 94),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,(R u56 Z2749 56),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4184 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z5198,Z1002,Z1002⟩,⟨(R u128 Z1669 128),(R (R (R Z7317 u16 16) u55 55) u80 80),(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u56 Z2859 56)⟩,⟨⟨(R u65 Z227 65),Z4704,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1125,Z5432,Z1125,Z1125⟩,⟨Z1992,(R Z7457 u94 94),Z1992,Z1992⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63)⟩,⟨⟨(R u65 Z437 65),Z4852,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,(R Z5992 u28 28),Z1307,Z1307⟩,(R u45 Z2299 45),Z3614⟩,⟨⟨(R Z694 u16 16),Z5013,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1492,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1492,Z1492⟩,(R u49 Z2531 49),Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4268,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,Z5240,Z1029,Z1029⟩,⟨(R u106 (R u100 Z1772 100) 106),(R (R Z7339 u16 16) u80 80),(R u106 (R u100 Z1772 100) 106),(R u106 (R u100 Z1772 100) 106)⟩,(R Z2971 u42 42)⟩,⟨⟨Z289,(R Z4755 u78 78),Z289,Z289⟩,⟨(R u23 Z1154 23),Z5481,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2044,(R Z7543 u55 55),Z2044,Z2044⟩,Z3357⟩,⟨⟨(R u106 Z505 106),(R Z4910 u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1347,(R (R Z6280 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2326 109),Z3680⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1524,Z6978,Z1524,Z1524⟩,(R u113 Z2603 113),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4424,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨(R u100 Z1882 100),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u100 Z1882 100),(R u100 Z1882 100)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z331,Z4779,Z331,Z331⟩,⟨(R u56 Z1214 56),Z5610,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2079,(R (R Z7657 u55 55) u94 94),Z2079,Z2079⟩,Z3456⟩,⟨⟨(R u107 Z558 107),Z4940,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1389,(R Z6484 u55 55),Z1389,Z1389⟩,(R u109 (R u107 Z2409 107) 109),Z3762⟩,⟨⟨Z922,(R Z5094 u78 78),Z922,Z922⟩,⟨(R u23 Z1574 23),(R Z7140 u94 94),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R Z2705 u55 55),Z4073⟩⟩,⟨⟨⟨Z178,Z4516,Z178,Z178⟩,⟨Z1103,Z5356,Z1103,Z1103⟩,⟨Z1939,Z7406,Z1939,Z1939⟩,Z3176⟩,⟨⟨(R Z377 u16 16),Z4808,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1266,Z5688,Z1266,Z1266⟩,⟨(R u43 Z2212 43),(R (R Z7756 u28 28) u55 55),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3540⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4981,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1450,(R (R Z6774 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2510 113),Z3831⟩,⟨⟨Z971,(R Z5136 u78 78),Z971,Z971⟩,⟨(R u63 Z1591 63),(R (R Z7293 u16 16) u80 80),(R u63 Z1591 63),(R u63 Z1591 63)⟩,Z2769,(R Z4125 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4137 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),(R Z5146 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1610,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1610,Z1610⟩,(R Z2782 u120 120)⟩,⟨⟨(R u100 Z183 100),Z4546,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1108,Z5366,Z1108,Z1108⟩,⟨Z1967,(R Z7424 u28 28),Z1967,Z1967⟩,(R Z3184 u64 64)⟩,⟨⟨Z383,Z4830,Z383,Z383⟩,⟨Z1284,Z5715,Z1284,Z1284⟩,⟨(R u107 Z2235 107),(R (R Z7784 u55 55) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3574⟩,⟨⟨(R u45 Z628 45),Z4991,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1462 u124 124),Z6794,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2515 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4203,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z5209,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7324 u16 16) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2893⟩,⟨⟨(R u65 Z239 65),Z4738,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,Z5444,Z1134,Z1134⟩,⟨(R (R Z2017 u47 47) u55 55),(R Z7503 u94 94),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z459,Z4863,Z459,Z459⟩,⟨Z1317,(R Z6068 u94 94),Z1317,Z1317⟩,(R u45 Z2309 45),Z3620⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5031,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1509,(R (R (R Z6929 u16 16) u55 55) u80 80),Z1509,Z1509⟩,(R u113 Z2552 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4294,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1035,Z5250,Z1035,Z1035⟩,⟨(R Z1807 u36 36),(R (R (R Z7350 u16 16) u55 55) u80 80),(R Z1807 u36 36),(R Z1807 u36 36)⟩,Z2990⟩,⟨⟨(R Z298 u78 78),(R Z4761 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u23 Z1172 23) u55 55),Z5588,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨(R u56 Z2052 56),(R Z7601 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3412⟩,⟨⟨(R u43 Z521 43),Z4921,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1355 u94 94),(R Z6316 u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 Z2332 45),Z3688⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5076 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1530,(R Z7002 u94 94),Z1530,Z1530⟩,(R u113 Z2614 113),Z4008⟩⟩,⟨⟨⟨Z146,Z4444,Z146,Z146⟩,⟨(R Z1091 u87 87),Z5317,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R u100 Z1889 100) u108 108),(R (R (R Z7368 u16 16) u80 80) u94 94),(R (R u100 Z1889 100) u108 108),(R (R u100 Z1889 100) u108 108)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z347 u87 87),Z4788,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1238,Z5645,Z1238,Z1238⟩,⟨(R u100 Z2088 100),(R (R Z7694 u28 28) u55 55),(R u100 Z2088 100),(R u100 Z2088 100)⟩,Z3464⟩,⟨⟨(R Z589 u28 28),Z4950,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1408,(R (R Z6592 u55 55) u94 94),Z1408,Z1408⟩,(R (R Z2457 u16 16) u47 47),Z3773⟩,⟨⟨Z930,(R Z5116 u78 78),Z930,Z930⟩,⟨(R u23 Z1580 23),(R (R Z7175 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2718 113),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4144 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R Z5167 u78 78),Z990,Z990⟩,⟨Z1625,(R (R (R Z7304 u16 16) u55 55) u80 80),Z1625,Z1625⟩,(R Z2786 u120 120)⟩,⟨⟨(R u100 Z187 100),Z4562,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1112,Z5375,Z1112,Z1112⟩,⟨Z1982,(R Z7434 u28 28),Z1982,Z1982⟩,(R u128 Z3196 128)⟩,⟨⟨Z392,Z4838,Z392,Z392⟩,⟨Z1293,Z5766,Z1293,Z1293⟩,⟨(R u107 Z2239 107),(R Z7809 u55 55),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3589⟩,⟨⟨(R u109 Z660 109),Z4997,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,(R Z6840 u28 28),Z1466,Z1466⟩,(R u113 Z2519 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1022,Z5214,Z1022,Z1022⟩,⟨Z1731,(R (R Z7330 u16 16) u80 80),Z1731,Z1731⟩,(R u113 Z2934 113)⟩,⟨⟨Z262,Z4743,Z262,Z262⟩,⟨(R Z1145 u94 94),Z5454,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R Z2022 u47 47) u55 55),(R Z7512 u28 28),(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,Z3324⟩,⟨⟨(R Z484 u42 42),Z4887,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1330 u28 28),(R Z6160 u55 55),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u109 Z2313 109),Z3642⟩,⟨⟨(R Z750 u47 47),(R Z5057 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1516 u94 94),Z6942,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2556 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4330,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1039,Z5263,Z1039,Z1039⟩,⟨(R u107 Z1827 107),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u23 Z308 23),Z4769,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5596,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u56 Z2059 56),(R (R Z7643 u28 28) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3434⟩,⟨⟨(R u107 Z545 107),Z4926,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,(R Z6364 u28 28),Z1360,Z1360⟩,(R u45 Z2339 45),Z3733⟩,⟨⟨Z894,(R Z5081 u78 78),Z894,Z894⟩,⟨Z1536,(R (R Z7055 u16 16) u80 80),Z1536,Z1536⟩,(R u60 (R u56 Z2633 56) 60),Z4030⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4452,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1096,Z5325,Z1096,Z1096⟩,⟨(R u45 Z1905 45),(R (R (R Z7374 u16 16) u55 55) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z352 u87 87),Z4794,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5658,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7735 u28 28) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3493⟩,⟨⟨Z594,Z4956,Z594,Z594⟩,⟨Z1412,(R (R Z6764 u16 16) u80 80),Z1412,Z1412⟩,(R u128 Z2475 128),Z3813⟩,⟨⟨Z934,(R Z5122 u78 78),Z934,Z934⟩,⟨Z1584,(R (R Z7184 u16 16) u80 80),Z1584,Z1584⟩,Z2734,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4160 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,Z5195,Z996,Z996⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z7310 u16 16) u28 28) u80 80),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨(R u65 Z221 65),Z4632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,Z5398,Z1121,Z1121⟩,⟨Z1989,(R (R Z7450 u28 28) u55 55),Z1989,Z1989⟩,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4847,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1304,Z5972,Z1304,Z1304⟩,(R u43 Z2249 43),Z3601⟩,⟨⟨Z688,Z5005,Z688,Z688⟩,⟨Z1477,(R (R Z6918 u16 16) u80 80),Z1477,Z1477⟩,(R u49 Z2526 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1026,Z5236,Z1026,Z1026⟩,⟨(R u106 (R u100 Z1768 100) 106),(R (R Z7336 u16 16) u80 80),(R u106 (R u100 Z1768 100) 106),(R u106 (R u100 Z1768 100) 106)⟩,(R u60 Z2947 60)⟩,⟨⟨Z283,(R Z4751 u78 78),Z283,Z283⟩,⟨(R u23 Z1150 23),Z5466,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2035,(R Z7526 u28 28),Z2035,Z2035⟩,Z3337⟩,⟨⟨Z499,(R Z4906 u78 78),Z499,Z499⟩,⟨Z1341,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1341,Z1341⟩,(R u109 Z2320 109),Z3672⟩,⟨⟨(R Z774 u80 80),(R Z5062 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1521,Z6967,Z1521,Z1521⟩,(R u49 Z2579 49),Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4352,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1044 23),Z5275,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u100 Z1873 100),(R (R (R (R Z7359 u16 16) u28 28) u55 55) u80 80),(R u100 Z1873 100),(R u100 Z1873 100)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u23 Z320 23),Z4774,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1209 23),Z5603,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2069 56),(R Z7653 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3452⟩,⟨⟨(R u107 Z554 107),Z4935,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z6456 u28 28),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,(R u109 (R u106 Z2360 106) 109),Z3759⟩,⟨⟨Z907,(R Z5090 u78 78),Z907,Z907⟩,⟨Z1540,(R (R (R Z7065 u16 16) u55 55) u80 80),Z1540,Z1540⟩,(R u100 Z2670 100),Z4062⟩⟩,⟨⟨⟨Z175,Z4494,Z175,Z175⟩,⟨Z1100,Z5350,Z1100,Z1100⟩,⟨(R u109 Z1930 109),(R (R (R Z7392 u16 16) u55 55) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z359,Z4803,Z359,Z359⟩,⟨(R Z1253 u120 120),Z5667,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R Z7739 u28 28) u94 94),(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R u106 (R Z2204 u105 105) 106) u108 108)⟩,Z3501⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4964,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1444,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1444,Z1444⟩,(R u113 Z2507 113),Z3828⟩,⟨⟨(R u23 Z954 23),(R Z5130 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u63 Z1588 63),(R (R Z7248 u28 28) u94 94),(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u56 Z2750 56),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4189,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,Z5200,Z1005,Z1005⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z7320 u16 16) u80 80),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z231 65),(R Z4733 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,Z5433,Z1127,Z1127⟩,⟨Z1993,(R (R Z7458 u55 55) u94 94),Z1993,Z1993⟩,(R u128 Z3306 128)⟩,⟨⟨(R u65 Z440 65),Z4854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1312,(R (R Z6040 u16 16) u80 80),Z1312,Z1312⟩,(R u45 Z2300 45),Z3615⟩,⟨⟨(R Z695 u16 16),Z5014,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1503,(R (R (R Z6923 u16 16) u80 80) u94 94),Z1503,Z1503⟩,(R u49 Z2532 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,Z5242,Z1030,Z1030⟩,⟨(R u106 Z1774 106),(R (R (R Z7340 u16 16) u55 55) u80 80),(R u106 Z1774 106),(R u106 Z1774 106)⟩,(R u106 Z2978 106)⟩,⟨⟨Z292,(R Z4756 u78 78),Z292,Z292⟩,⟨(R u23 Z1159 23),Z5486,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2047,(R Z7569 u94 94),Z2047,Z2047⟩,Z3359⟩,⟨⟨(R Z506 u78 78),(R Z4913 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1348,(R (R (R Z6284 u16 16) u55 55) u80 80),Z1348,Z1348⟩,(R u109 Z2327 109),Z3682⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1525,(R Z6979 u55 55),Z1525,Z1525⟩,(R u113 Z2604 113),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4425,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨(R (R u100 Z1884 100) u108 108),(R (R (R Z7364 u16 16) u80 80) u94 94),(R (R u100 Z1884 100) u108 108),(R (R u100 Z1884 100) u108 108)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z333,Z4782,Z333,Z333⟩,⟨(R u56 Z1217 56),Z5612,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u100 Z2080 100),Z7662,(R u100 Z2080 100),(R u100 Z2080 100)⟩,Z3458⟩,⟨⟨Z565,Z4941,Z565,Z565⟩,⟨Z1390,(R (R Z6536 u28 28) u94 94),Z1390,Z1390⟩,(R u109 (R u107 Z2419 107) 109),Z3763⟩,⟨⟨Z923,(R Z5095 u78 78),Z923,Z923⟩,⟨Z1575,(R (R Z7142 u55 55) u94 94),Z1575,Z1575⟩,(R u113 Z2708 113),Z4075⟩⟩,⟨⟨⟨Z179,Z4524,Z179,Z179⟩,⟨Z1104,Z5358,Z1104,Z1104⟩,⟨Z1943,Z7409,Z1943,Z1943⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z378 u16 16),Z4811,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1267,Z5691,Z1267,Z1267⟩,⟨(R u43 Z2214 43),(R (R Z7763 u28 28) u55 55),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3553⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4983,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1451,(R (R (R Z6776 u16 16) u55 55) u80 80),Z1451,Z1451⟩,(R u113 Z2511 113),Z3842⟩,⟨⟨Z972,(R Z5138 u78 78),Z972,Z972⟩,⟨(R u63 (R u23 Z1592 23) 63),(R (R Z7294 u16 16) u80 80),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,Z2777,(R Z4126 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R Z5149 u78 78),Z986,Z986⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z7299 u16 16) u80 80),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R Z2783 u120 120)⟩,⟨⟨Z184,Z4548,Z184,Z184⟩,⟨Z1109,Z5368,Z1109,Z1109⟩,⟨Z1969,(R Z7425 u94 94),Z1969,Z1969⟩,(R u128 Z3185 128)⟩,⟨⟨Z386,Z4831,Z386,Z386⟩,⟨Z1286,Z5727,Z1286,Z1286⟩,⟨(R u107 Z2236 107),(R (R Z7788 u55 55) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3575⟩,⟨⟨(R u45 Z634 45),Z4992,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1463 u124 124),Z6801,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2516 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4208,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z5210,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7325 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2902 49)⟩,⟨⟨Z247,Z4739,Z247,Z247⟩,⟨Z1140,Z5446,Z1140,Z1140⟩,⟨(R Z2018 u47 47),Z7504,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z460,Z4866,Z460,Z460⟩,⟨Z1324,(R Z6089 u55 55),Z1324,Z1324⟩,(R u45 Z2310 45),Z3632⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5034,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1513 u94 94),Z6933,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2553 113),Z3883⟩⟩,⟨⟨⟨Z87,Z4295,Z87,Z87⟩,⟨Z1036,Z5251,Z1036,Z1036⟩,⟨(R u107 (R u100 Z1815 100) 107),(R (R Z7351 u16 16) u80 80),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,(R u106 Z2991 106)⟩,⟨⟨(R Z299 u78 78),(R Z4763 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u23 Z1173 23) u55 55),Z5590,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z2053,(R (R Z7602 u55 55) u94 94),Z2053,Z2053⟩,Z3417⟩,⟨⟨(R u43 Z522 43),Z4922,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1356 u94 94),Z6336,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2333 45),Z3716⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5077 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1531,(R Z7005 u94 94),Z1531,Z1531⟩,(R u113 Z2616 113),Z4010⟩⟩,⟨⟨⟨Z152,Z4449,Z152,Z152⟩,⟨Z1093,Z5319,Z1093,Z1093⟩,⟨Z1890,(R (R Z7370 u16 16) u80 80),Z1890,Z1890⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R Z349 u87 87),Z4789,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1239,Z5653,Z1239,Z1239⟩,⟨Z2090,(R Z7695 u28 28),Z2090,Z2090⟩,Z3465⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4953,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1409,(R Z6620 u55 55),Z1409,Z1409⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3774⟩,⟨⟨Z931,(R Z5117 u78 78),Z931,Z931⟩,⟨(R u63 (R u23 Z1581 23) 63),(R (R Z7176 u16 16) u80 80),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,(R u113 Z2720 113),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4146 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R Z5170 u78 78),Z992,Z992⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z7305 u16 16) u80 80),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨Z188,Z4564,Z188,Z188⟩,⟨Z1113,Z5377,Z1113,Z1113⟩,⟨Z1985,(R (R Z7444 u28 28) u94 94),Z1985,Z1985⟩,(R u128 Z3198 128)⟩,⟨⟨Z395,Z4839,Z395,Z395⟩,⟨Z1296,Z5781,Z1296,Z1296⟩,(R u107 Z2240 107),Z3591⟩,⟨⟨(R u109 Z663 109),Z5000,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1467,(R (R Z6885 u16 16) u80 80),Z1467,Z1467⟩,(R u113 Z2521 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4228,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5217,Z1023,Z1023⟩,⟨(R (R Z1753 u36 36) u42 42),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R Z1753 u36 36) u42 42),(R (R Z1753 u36 36) u42 42)⟩,(R u113 Z2937 113)⟩,⟨⟨Z267,Z4744,Z267,Z267⟩,⟨(R Z1146 u94 94),Z5456,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2025,(R Z7513 u94 94),Z2025,Z2025⟩,Z3325⟩,⟨⟨Z488,Z4896,Z488,Z488⟩,⟨Z1335,(R (R Z6236 u16 16) u80 80),Z1335,Z1335⟩,(R u109 Z2315 109),Z3649⟩,⟨⟨Z764,(R Z5058 u78 78),Z764,Z764⟩,⟨(R Z1517 u94 94),Z6959,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2557 113),Z3922⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4332,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1040,Z5266,Z1040,Z1040⟩,⟨(R u107 Z1828 107),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z309,Z4771,Z309,Z309⟩,⟨(R u23 Z1206 23),Z5598,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u56 Z2063 56),(R Z7647 u28 28),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3436⟩,⟨⟨(R u107 Z547 107),Z4927,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,Z6404,Z1371,Z1371⟩,(R u109 (R u106 Z2356 106) 109),Z3735⟩,⟨⟨Z904,(R Z5083 u78 78),Z904,Z904⟩,⟨Z1537,(R (R Z7056 u16 16) u80 80),Z1537,Z1537⟩,(R u60 (R u56 Z2639 56) 60),Z4032⟩⟩,⟨⟨⟨Z172,Z4474,Z172,Z172⟩,⟨Z1097,Z5340,Z1097,Z1097⟩,⟨(R u109 Z1918 109),(R (R Z7375 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z353,Z4797,Z353,Z353⟩,⟨(R (R Z1250 u87 87) u120 120),Z5661,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u106 Z2201 106),(R (R Z7736 u28 28) u94 94),(R u106 Z2201 106),(R u106 Z2201 106)⟩,Z3495⟩,⟨⟨Z599,Z4958,Z599,Z599⟩,⟨Z1440,(R (R Z6766 u16 16) u80 80),Z1440,Z1440⟩,(R (R Z2483 u80 80) u108 108),Z3823⟩,⟨⟨Z936,(R Z5125 u78 78),Z936,Z936⟩,⟨(R u63 Z1585 63),(R (R (R Z7185 u16 16) u55 55) u80 80),(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u56 Z2737 56),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4164 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z5196,Z999,Z999⟩,⟨(R u128 Z1658 128),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u56 Z2852 56)⟩,⟨⟨(R u65 Z225 65),Z4656,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,Z5401,Z1122,Z1122⟩,⟨Z1990,(R Z7451 u28 28),Z1990,Z1990⟩,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4849,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1305,Z5976,Z1305,Z1305⟩,(R u60 (R u43 Z2252 43) 60),Z3602⟩,⟨⟨(R Z692 u16 16),Z5007,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1489,(R (R Z6919 u16 16) u80 80),Z1489,Z1489⟩,(R u49 Z2528 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4254,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z5237,Z1027,Z1027⟩,⟨(R u100 Z1770 100),(R (R Z7337 u16 16) u80 80),(R u100 Z1770 100),(R u100 Z1770 100)⟩,(R u60 Z2957 60)⟩,⟨⟨Z285,(R Z4752 u78 78),Z285,Z285⟩,⟨(R u23 Z1151 23),Z5468,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2038,(R Z7531 u94 94),Z2038,Z2038⟩,Z3351⟩,⟨⟨(R u106 Z500 106),(R Z4908 u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1342,(R (R Z6261 u16 16) u80 80),Z1342,Z1342⟩,(R u109 Z2321 109),Z3675⟩,⟨⟨(R Z775 u80 80),(R Z5063 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1522,(R Z6973 u94 94),Z1522,Z1522⟩,(R u49 Z2591 49),Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4421,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1057 23),Z5287,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u100 Z1875 100),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u100 Z1875 100),(R u100 Z1875 100)⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z328,Z4776,Z328,Z328⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5606,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u100 Z2076 100),(R Z7655 u94 94),(R u100 Z2076 100),(R u100 Z2076 100)⟩,Z3454⟩,⟨⟨(R u107 Z556 107),Z4937,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1385 u28 28) u59 59),(R Z6460 u94 94),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,(R u109 (R u106 Z2361 106) 109),Z3760⟩,⟨⟨Z920,(R Z5091 u78 78),Z920,Z920⟩,⟨Z1541,(R Z7086 u94 94),Z1541,Z1541⟩,(R (R Z2676 u120 120) u124 124),Z4070⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4496,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1101,Z5352,Z1101,Z1101⟩,⟨(R u109 Z1931 109),Z7399,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z365,Z4805,Z365,Z365⟩,⟨Z1254,Z5682,Z1254,Z1254⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R Z7743 u28 28),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,Z3517⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4979,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1445,(R (R Z6771 u16 16) u80 80),Z1445,Z1445⟩,(R u113 Z2508 113),Z3829⟩,⟨⟨Z960,(R Z5131 u78 78),Z960,Z960⟩,⟨(R u23 Z1589 23),(R Z7259 u94 94),(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z2759,(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4191,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1008,Z5201,Z1008,Z1008⟩,⟨Z1678,(R (R Z7321 u16 16) u80 80),Z1678,Z1678⟩,(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z232 65),Z4734,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z5435,Z1128,Z1128⟩,⟨Z1994,(R Z7465 u55 55),Z1994,Z1994⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z446 65),Z4857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1313,Z6044,Z1313,Z1313⟩,(R u45 Z2301 45),Z3616⟩,⟨⟨Z696,Z5016,Z696,Z696⟩,⟨Z1504,(R (R Z6924 u16 16) u80 80),Z1504,Z1504⟩,(R u113 Z2549 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4282,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,Z5245,Z1031,Z1031⟩,⟨(R u106 Z1775 106),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u106 Z1775 106),(R u106 Z1775 106)⟩,Z2979⟩,⟨⟨(R Z294 u78 78),(R Z4757 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1160 23),Z5489,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2048,Z7574,Z2048,Z2048⟩,Z3392⟩,⟨⟨Z512,(R Z4914 u78 78),Z512,Z512⟩,⟨Z1349,Z6296,Z1349,Z1349⟩,(R u109 (R Z2328 u105 105) 109),Z3683⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1526,(R Z6983 u94 94),Z1526,Z1526⟩,(R u113 Z2605 113),Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4427,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1088,Z5314,Z1088,Z1088⟩,⟨(R (R u100 Z1885 100) u108 108),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R u100 Z1885 100) u108 108),(R (R u100 Z1885 100) u108 108)⟩,Z3105⟩,⟨⟨Z335,Z4784,Z335,Z335⟩,⟨(R u56 Z1219 56),Z5615,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u100 Z2082 100),(R Z7664 u55 55),(R u100 Z2082 100),(R u100 Z2082 100)⟩,Z3460⟩,⟨⟨Z567,Z4944,Z567,Z567⟩,⟨Z1393,(R Z6552 u28 28),Z1393,Z1393⟩,(R u109 (R u107 Z2421 107) 109),Z3764⟩,⟨⟨Z924,(R Z5097 u78 78),Z924,Z924⟩,⟨(R u63 Z1576 63),(R Z7149 u55 55),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u113 Z2712 113),Z4076⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4528,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1105,Z5361,Z1105,Z1105⟩,⟨Z1962,Z7411,Z1962,Z1962⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z379 u16 16),Z4826,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1279,Z5700,Z1279,Z1279⟩,⟨(R u43 Z2216 43),(R Z7771 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3559⟩,⟨⟨Z618,Z4984,Z618,Z618⟩,⟨Z1453,Z6779,Z1453,Z1453⟩,(R u113 Z2512 113),Z3843⟩,⟨⟨Z982,(R Z5140 u78 78),Z982,Z982⟩,⟨Z1599,(R (R Z7295 u16 16) u80 80),Z1599,Z1599⟩,Z2778,(R Z4128 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26208 ok26208)
